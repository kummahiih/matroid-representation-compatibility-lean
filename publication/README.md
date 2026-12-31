# Publication files · edition 1

**When can matroid representations be combined freely?**  
Pauli Rikula · 31 December 2026

| File | Use |
| --- | --- |
| [matroid-compatibility.pdf](matroid-compatibility.pdf) | Dated 25-page article |
| [matroid-compatibility.tex](matroid-compatibility.tex) | Corresponding manuscript source |
| [matroid-compatibility.bib](matroid-compatibility.bib) | All 18 cited records, including the edition-specific certXiv bibliography entry |
| [certxiv-v1-claims.json](certxiv-v1-claims.json) | Whole JSON array for the edition 1 claim import |
| [matroid-compatibility-verification.zip](matroid-compatibility-verification.zip) | Zenodo deposit with the Lean project, manuscript, mappings and internal integrity manifest |
| [SHA256SUMS](SHA256SUMS) | Checksums of the five deposit files |

Use the [repository root](https://github.com/kummahiih/matroid-representation-compatibility-lean) as the proof URL. In the claims importer paste the entire array, then choose **Fill in the claims**. Compare the quotations with Section 17. The optional mappings are separate from the Lake build. Check the bibliography field before importing as the form appends entries.

## Rebuild the paper

Use pdfLaTeX with the standard LaTeX packages named in the preamble, Palatino and Helvetica support, and BibTeX. From the directory containing the TeX and BibTeX files run

```bash
pdflatex -no-shell-escape -halt-on-error matroid-compatibility.tex
bibtex matroid-compatibility
pdflatex -no-shell-escape -halt-on-error matroid-compatibility.tex
pdflatex -no-shell-escape -halt-on-error matroid-compatibility.tex
```

The distributed PDF was compiled with TeX Live 2025. Fonts, build dates and tool versions can affect the byte representation. The title, date, claims and bibliography are in the source files.

## Check the archive

In this directory run `sha256sum -c SHA256SUMS`. Extract the ZIP into a new directory. Inside its project directory run `sha256sum -c SHA256SUMS`, then follow the root README for the Lean checks. The ZIP contains the edition files under `publication/` and an identical copy of the import array as `claims.json` at its root. The outer archive, its checksum file and this deposit guide are excluded from the ZIP.

See the [local replay record](../checks/RESULTS.md) for the actual checks and [CLAIMS.md](../CLAIMS.md) for the mathematical assumptions and exclusions.
