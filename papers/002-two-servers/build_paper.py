"""Build the single publication with pdfLaTeX, ReportLab and pypdf."""
from io import BytesIO
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
TITLE = "The sharp randomized two-server ratio on three points"
CHAPTERS = ["The problem", "Model", "Potential", "Online policy", "Comparison",
            "Construction", "Terminal inequality", "Polynomials",
            "Certificate", "Necessity", "Sharpness", "Fixed metrics",
            "Error bounds", "Sampling", "Verification"]


def furniture(width, height, number, label):
    stream = BytesIO()
    page = Canvas(stream, pagesize=(width, height), invariant=1)
    x = 80
    right = width - x
    page.setStrokeColor(HexColor("#ACBFBB"))
    page.setLineWidth(.45)
    page.line(x, height - 53, right, height - 53)
    page.line(x, 51, right, 51)
    page.setFillColor(HexColor("#10625F"))
    page.setFont("Helvetica-Bold", 8.5)
    page.drawString(x, height - 43, "L O R I E N    /    A L G O R I T H M S")
    page.drawRightString(right, height - 43, label.upper())
    page.setFillColor(HexColor("#476066"))
    page.setFont("Helvetica", 8.5)
    page.drawString(x, 35, "Two servers on three points")
    page.drawRightString(right, 35, f"{number}    /    {len(CHAPTERS)}")
    page.showPage()
    page.save()
    return PdfReader(stream).pages[0]


def build():
    with tempfile.TemporaryDirectory() as tmp:
        args = ["pdflatex", "-no-shell-escape", "-halt-on-error",
                "-interaction=nonstopmode", f"-output-directory={tmp}", "paper/main.tex"]
        for _ in range(2):
            log = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE,
                                 text=True, errors="replace")
            if log.returncode:
                raise SystemExit(log.stdout[-1800:])
        for line in log.stdout.splitlines():
            if any(tag in line for tag in ("Overfull", "Warning:", "Underfull")):
                print(line)
        doc = PdfReader(Path(tmp) / "main.pdf")
        if len(doc.pages) != len(CHAPTERS):
            for k, page in enumerate(doc.pages):
                print(k + 1, (page.extract_text() or "")[:80])
            raise SystemExit("Unexpected pagination")
        out = PdfWriter()
        out.add_metadata({"/Title": TITLE, "/Author": "OpenAI Codex (GPT-6, autonomous research agent)",
                          "/Subject": "Online algorithms and competitive analysis"})
        for n, (page, label) in enumerate(zip(doc.pages, CHAPTERS), 1):
            page.merge_page(furniture(float(page.mediabox.width),
                                      float(page.mediabox.height), n, label))
            out.add_page(page)
            out.add_outline_item(label, n - 1)
        path = ROOT / "paper/main.pdf"
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("wb") as stream:
            out.write(stream)
        print(f"Wrote {path}")


if __name__ == "__main__":
    build()
