"""Check the publication in a fresh directory. Run with Python 3.11+."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def local_mathlib(cache, rev):
    # mathlib's cache embeds its source revision in the archive comment.
    # Use only a trusted, already populated cache for this alternative.
    tag = b"git=mathlib4@" + rev.encode()
    files = []
    for p in cache.glob("*.ltar"):
        with p.open("rb") as f:
            if tag in f.read(1024):
                files.append(str(p.resolve()))
    if not files:
        raise SystemExit(f"No local cache files for mathlib {rev}")
    print(f"Using {len(files)} local mathlib archives at {rev}", flush=True)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lib = Path(".lake/build/lib/lean")
    lib.mkdir(parents=True)
    run(prefix / "bin/leantar", "-x", "-", text=True, input="\n".join(files) + "\n")
    for package in Path(".lake/packages").glob("*"):
        for item in (package / ".lake/build/lib/lean").glob("*"):
            (lib / item.name).symlink_to(item.resolve())


def verify(cache):
    for file in ["lean-toolchain", "Proofs.lean", "Audit.lean", "CheckAxioms.lean"]:
        shutil.copy(ROOT / file, file)
    shutil.copytree(ROOT / "Proofs", "Proofs")
    if cache is None:
        for file in ["lakefile.toml", "lake-manifest.json"]:
            shutil.copy(ROOT / file, file)
        run("lake", "exe", "cache", "get")
    else:
        conf = (ROOT / "lakefile.toml").read_text()
        rev = tomllib.loads(conf)["require"][0]["rev"]
        # Use the same local library settings with the mathlib modules
        # supplied by leantar instead of a checkout.
        Path("lakefile.toml").write_text(conf.split("[[require]]")[0])
        local_mathlib(cache, rev)
    # Keep memory bounded while reducing the polynomial certificates.
    for part in ["0", "1", "20", "21", "22", "30", "31", "32"]:
        run("lake", "build", "Proofs.Cells" + part)
    run("lake", "build", "Proofs")
    run("lake", "build")
    run("lake", "env", "lean", "CheckAxioms.lean")
    run("lake", "env", "leanchecker", "-v", "Proofs")
    print("Clean build, axiom audit and kernel replay passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", type=Path, metavar="CACHE",
                        help="Use an existing trusted mathlib .ltar directory")
    arg = parser.parse_args()
    cache = arg.offline.resolve() if arg.offline else None
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ.pop("LEAN_PATH", None)
    with tempfile.TemporaryDirectory(prefix="lorien-lean-") as tmp:
        os.chdir(tmp)
        try:
            verify(cache)
        finally:
            os.chdir(ROOT)
