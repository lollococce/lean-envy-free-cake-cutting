# Paper

`main.tex` + `references.bib` build the paper *Three Agents Need Six Queries: A Machine-Checked Lower Bound for Envy-Free Cake Cutting*. `main.pdf` is the compiled version.

Build (TeX Live with bibtex):

```sh
pdflatex main
bibtex main
pdflatex main
pdflatex main
```

Overleaf: New Project -> Upload Project (zip of this folder), or import the GitHub repository if your Overleaf account is linked to GitHub.

arXiv: arxiv/main.tex is a self-contained version with the bibliography included, producing the same PDF.
