# Paper

`main.tex` + `references.bib` build the note *A Lean 4 Formalization of Quadratic Lower Bounds for Envy-Free Cake Cutting, with an Improved Constant*. `main.pdf` is the compiled version.

Build (TeX Live with bibtex):

```sh
pdflatex main
bibtex main
pdflatex main
pdflatex main
```

Overleaf: New Project -> Upload Project (zip of this folder), or import the GitHub repository if your Overleaf account is linked to GitHub.
