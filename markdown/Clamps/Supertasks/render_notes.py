"""Build the review copies with Tectonic, ReportLab, pypdf and Poppler.

Run from any directory. Each .tex is also a standalone article.
"""
from io import BytesIO
from pathlib import Path
import subprocess
import sys

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TEMP = ROOT / "tmp" / "pdfs" / "supertasks"
OUT = ROOT / "output" / "pdf"
NOTES = {
    "UpperPorosity": ("UPPER POROSITY", "Hereditary families", "01"),
    "Velleman": ("SERIES REARRANGEMENTS", "A singleton sum range", "03"),
    "CommonLimits": ("SIMULTANEOUS LIMITS", "Interval counts and cardinal thresholds", "04"),
    "DensityEndpoints": ("LOWER DENSITY", "Cardinal characteristics", "02"),
}


def furniture(name, page, total, width, height):
    tag, field, index = NOTES[name]
    buffer = BytesIO()
    c = canvas.Canvas(buffer, pagesize=(width, height), invariant=1)
    left = 19 * 72 / 25.4
    right = width - left
    c.setStrokeColor(HexColor("#BACFCD"))
    c.setLineWidth(0.55)
    c.line(left, height - 45, right, height - 45)
    c.line(left, 40, right, 40)
    c.setFillColor(HexColor("#006D68"))
    c.rect(left, height - 45, 24, 1.9, fill=1, stroke=0)
    c.setFont("Helvetica-Bold", 8.5)
    c.drawString(left, height - 34, f"{index}   /   {tag}")
    c.setFillColor(HexColor("#475D70"))
    c.setFont("Helvetica", 8.5)
    c.drawRightString(right, height - 34, field)
    c.drawString(left, 25, "YesMetaZFC    /    Research draft")
    c.drawRightString(right, 25, f"{page}    /    {total}")
    c.showPage()
    c.save()
    return PdfReader(BytesIO(buffer.getvalue())).pages[0]


def build(name):
    TEMP.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    source = (HERE / f"{name}.tex").read_text(encoding="utf8")
    base = f"{name}-body"
    local = TEMP / f"{base}.tex"
    local.write_text("\\def\\withfolio{1}\n" + source, encoding="utf8")
    subprocess.run(["tectonic", "--keep-logs", local.name], cwd=TEMP, check=True)
    reader = PdfReader(TEMP / f"{base}.pdf")
    writer = PdfWriter(clone_from=reader)
    for i, page in enumerate(writer.pages, 1):
        layer = furniture(name, i, len(writer.pages),
                          float(page.mediabox.width), float(page.mediabox.height))
        page.merge_page(layer)
    pdf = OUT / f"{name}.pdf"
    writer.write(pdf)
    fresh = PdfReader(pdf)
    print(name, len(fresh.pages), "pages", len(fresh.outline), "outline entries")
    for i, page in enumerate(fresh.pages, 1):
        text = page.extract_text()
        print(i, len(text), "characters", text[:46].replace("\n", " "))
    subprocess.run(["pdftoppm", "-png", "-r", "96", str(pdf), str(TEMP / name)], check=True)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    for key in sys.argv[1:] or NOTES:
        build(key)
