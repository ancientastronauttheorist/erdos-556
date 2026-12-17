.PHONY: all pdf arxiv clean

all: pdf

pdf:
	tectonic -X compile main.tex

# Flatten into a single-directory arXiv upload tarball
arxiv:
	tar -czf erdos556_arxiv.tar.gz main.tex references.bib sections/

clean:
	rm -f main.pdf main.aux main.bbl main.blg main.log main.out main.toc erdos556_arxiv.tar.gz
