#!/usr/bin/env python3
"""Typeset the two aligned flag axes directly from the manuscript's TikZ artwork.

Paper section: Figure 1, `fig:aligned-starts`, in C.1 (`rs:order-example`).
"""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PAPER_DIR = Path(__file__).resolve().parents[1]
PAPER = PAPER_DIR / "shields-2026-skew-restoration-bash.tex"
OUTPUT = PAPER_DIR / "shields-2026-skew-restoration-bash-figures.pdf"


def main():
    floats = re.findall(r"\\begin\{figure\}(.*?)\\end\{figure\}", PAPER.read_text(encoding="utf-8"), re.S)
    (chart,) = (f for f in floats if r"\label{fig:aligned-starts}" in f)
    (picture,) = re.findall(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", chart, re.S)
    document = "\n".join((r"\documentclass[11pt,a4paper]{amsart}", r"\usepackage[margin=1in]{geometry}",
                          r"\usepackage{tikz}", r"\pagestyle{empty}", r"\begin{document}",
                          r"\vspace*{\fill}\begin{center}", picture, r"\end{center}\vspace*{\fill}",
                          r"\end{document}"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "figure.tex").write_text(document, encoding="utf-8")
        subprocess.run(["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "figure.tex"], cwd=work, check=True)
        info = subprocess.check_output(["pdfinfo", "figure.pdf"], cwd=work, text=True)
        if not re.search(r"^Pages:\s+1\s*$", info, re.M):
            raise ValueError("The two aligned axes must occupy a single artwork page")
        shutil.copyfile(work / "figure.pdf", OUTPUT)
    print(OUTPUT)


if __name__ == "__main__":
    main()
