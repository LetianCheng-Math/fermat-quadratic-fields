"""Build QuadraticFermat.pdf from fermat.tex with the running heads in the source."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory


def build():
    root = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="fermat-build-") as work:
        copyfile(root / "fermat.tex", Path(work, "fermat.tex"))
        for _ in range(2):
            run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                 "-jobname=QuadraticFermat", "fermat.tex"], cwd=work, check=True)
        log = Path(work, "QuadraticFermat.log").read_text(errors="replace")
        if "undefined references" in log or "undefined citations" in log:
            raise RuntimeError("Unresolved cross-references")
        copyfile(Path(work, "QuadraticFermat.pdf"), root / "QuadraticFermat.pdf")


if __name__ == "__main__":
    build()
