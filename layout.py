"""Add printable running heads to the bare-pages build. Run beside typeset.pdf."""
from io import BytesIO
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm
from pypdf import PdfReader, PdfWriter

titles = ["QUADRATIC FIELDS", "THE CONJUGATE LINE", "TWO REAL EMBEDDINGS", "SPECTRAL COMPARISON",
          "ODD PRIMES", "THE DYADIC PLACES", "THE HEIGHT BOUND", "FINITE VERIFICATION",
          "HISTORY AND SOURCES"]
doc = PdfReader("typeset.pdf")
assert len(doc.pages) == len(titles)
W,H = map(float, (doc.pages[0].mediabox.width, doc.pages[0].mediabox.height))
result = PdfWriter(clone_from=doc)
buffer = BytesIO()
overlay = canvas.Canvas(buffer, pagesize=(W,H), pageCompression=1)
L = 26*mm
R = W-L
for j, label in enumerate(titles, 1):
    overlay.setStrokeColor(HexColor('#91B6B3'))
    overlay.setLineWidth(.45)
    overlay.line(L,H-52,R,H-52)
    overlay.line(L,50,R,50)
    overlay.setFillColor(HexColor('#00635B'))
    overlay.setFont('Helvetica-Bold',8)
    overlay.drawString(L,H-42,"FERMAT'S EQUATION")
    overlay.setFont('Helvetica',8)
    overlay.drawRightString(R,H-42,label)
    overlay.setFillColor(HexColor('#465869'))
    overlay.setFont('Helvetica',8.2)
    overlay.drawString(L,35,"Letian Cheng     /     Conditional research draft     /     16 December 2026")
    overlay.setFillColor(HexColor('#172D45'))
    overlay.setFont('Helvetica-Bold',8.2)
    overlay.drawRightString(R,35,"%02d    /    %02d" % (j,len(titles)))
    overlay.showPage()
overlay.save()
heads = PdfReader(BytesIO(buffer.getvalue()))
for j, page in enumerate(result.pages):
    page.merge_page(heads.pages[j])
result.add_metadata({"/Title":"Fermat's equation over quadratic fields",
                    "/Author":"Letian Cheng",
                    "/Subject":"A conditional classification for all exponents at least four"})
result.write("QuadraticFermat.pdf")
