file=q1
# TEXINPUTS=./scheme-listings/:

all:
	latexmk -pdf ${file}

fig:
	latexmk -pdf pairing

clean:
	\rm -rf ${file}.aux ${file}.fdb_latexmk ${file}.fls ${file}.log ${file}.pdf
