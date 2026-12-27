"""Exercise local release record edits on disposable catalog and citation files."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import publish_aixiv as aixiv
from scripts import publish_palomar as palomar
from scripts import publish_zenodo as zenodo


class PublicationRecords(unittest.TestCase):
    def test_first_release_and_new_version(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            slug = "002-example"
            catalog = root / "README.md"
            other = "| [001](papers/001-original/) | A | B | C | D | original |"
            catalog.write_text(other + "\n| [002](papers/002-example/) | A | B | C | D | Pending |\n")
            citation = root / "papers" / slug / "CITATION.cff"
            citation.parent.mkdir(parents=True)
            citation.write_text('version: "1.0.0"\nrepository-code: "https://example.org/repo"\n')

            registry_id = "PALOMAR-2026-01-01-000001"
            for version in (1, 2):
                doi = f"10.5281/zenodo.10000{version}"
                preprint = f"aixiv.202601.10000{version}"
                zenodo.update_citation_cff(citation, doi, f"{version}.0.0")
                self.assertTrue(zenodo.update_root_readme(catalog, slug, doi))
                aixiv.update_citation_cff_aixiv(citation, preprint)
                self.assertTrue(aixiv.update_root_readme_aixiv(catalog, slug, preprint))
                with patch.object(palomar, "ROOT_DIR", root):
                    palomar.record_palomar_id(slug, registry_id, version)

                old_row, new_row = catalog.read_text().splitlines()
                self.assertEqual(old_row, other)
                self.assertNotIn("Pending", new_row)
                url = f"https://palomar-registry.org/entry.html?id={registry_id}&version={version}"
                for value in (doi, preprint, url):
                    self.assertIn(value, new_row)
                    self.assertIn(value, citation.read_text())
                self.assertIn(f"({registry_id} v{version})", citation.read_text())
                self.assertEqual(citation.read_text().count("identifiers:"), 1)
                self.assertEqual(new_row.count("[![Palomar]"), 1)
