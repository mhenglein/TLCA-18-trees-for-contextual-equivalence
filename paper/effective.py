"""Build the effective criterion note with the fonts listed in paper/README.md."""
import sys
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

fonts = Path(sys.argv[1] if len(sys.argv) > 1 else "/System/Library/Fonts/Supplemental")
for key, name in [("Body", "Georgia"), ("Sans", "Arial"), ("Bold", "Arial Bold"), ("Math", "Times New Roman")]:
    pdfmetrics.registerFont(TTFont(key, str(fonts / (name + ".ttf"))))
out = Path(__file__).resolve().parents[1] / "output/pdf/effective.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("Deciding parameters by closed lambda programs")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/fa6b41ba4ad9a6d72ffa47867d64d36eac84fde8/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "Effective"
tests = "Representation"


def line(y):
    pdf.setStrokeColor(HexColor("#abc9c6"))
    pdf.line(left, y, W-left, y)


def text(s, font="Body", size=11.55, leading=16.5, color=ink, gap=8):
    global y
    for raw, sub in [("ᵤ", "u"), ("₊", "+"), ("₀", "0"), ("₃", "3"), ("₁", "1"), ("ⱼ", "j"), ("₂", "2"), ("ₖ", "k"), ("ᵢ", "i"), ("ₙ", "n"), ("ₓ", "X")]:
        s = s.replace(raw, f'<sub rise="2.5" size="8.2">{sub}</sub>')
    s = s.replace("→*", '<font name="Math">→</font><super>*</super>')
    p = Paragraph(s, ParagraphStyle("p", fontName=font, fontSize=size, textColor=HexColor(color),
                                    leading=leading, splitLongWords=False))
    _, height = p.wrap(width, H)
    y -= height
    p.drawOn(pdf, left, y)
    y -= gap


def start(num, label, title):
    global y
    pdf.setFillColor(HexColor(accent))
    pdf.setFont("Bold", 10)
    pdf.drawString(left, H-44, "TLCA 18    /    " + label.upper())
    pdf.drawRightString(W-left, H-44, "13 DECEMBER 2026")
    line(H-54)
    line(47)
    pdf.setFont("Sans", 9)
    pdf.drawString(left, 30, "Relative strong activity    /    AI-assisted research and Lean verification")
    pdf.drawRightString(W-left, 30, f"{num}  /  2")
    y = H - 72
    text(title, "Bold", 23, 27, ink, 12)


def head(s):
    text(s, "Bold", 14, 18, accent, 5)


def link(url, label):
    return f'<link href="{url}" color="{accent}"><u>{label}</u></link>'


def lean(name, n, source=main):
    return link(f"{proof}{source}.lean#L{n}", name)


def end(*rows):
    print("body ends at", round(y))
    y_bottom = 58 + 13 * len(rows)
    if y < y_bottom:
        raise ValueError("Body too long")
    text("<br/>".join("   /   ".join(row) for row in rows), "Sans", 9.4, 13, gray, 0)
    if y < 54:
        raise ValueError("Too many references")
    pdf.showPage()


earlier = repo + "/blob/521f3f661e2fccb5e33e152f28fd43fef88535cd/output/pdf/representation.pdf"
start(1,"A formal decision criterion","Closed programs for both directions")
text("Take terms of the form (0 A) B, with free variable 0. Accept when A and B are literally identical. Reaching an accepted term is the same as having a common reduct of A and B. The fixed head 0 cannot disappear. For this simple membership test, a program can inspect two applications and compare subtrees. What about arbitrary tests supplied by other programs?")
head("Theorem")
text("Consider the fourth observation in " + link("https://tlca.di.unito.it/opltlca/problem18.pdf","TLCA 18") + " on finite pure terms, including open terms. A term succeeds when it β-reduces to a root-active term applied to a finite list of members of X. A term is root-active if every reduct can reach a root redex. Contexts may capture free names.")
text("Let E be an equivalence containing β-conversion, preserved by application on either side and by abstracting any chosen free name. The following two conditions are equivalent.")
text("1. Some X decided by a closed lambda program makes E precisely agreement on success in every one-hole context.")
text("2. There is a subset Y of E-classes satisfying the algebraic and program tests below.")
text("Algebraic tests. Let P(t) hold if t has a finite permanent argument list in the sense of " + link(upstream+"Observation.lean#L159","Peng") + " and all its entries lie in Y. Root-active terms have the empty list. If t takes weak head steps to p q and p has list l, prepend q to l. These are all the rules. P must be constant on E-classes. No strictly larger congruence may preserve P.")
text("Program tests. On codes of open terms, membership in Y is witnessed by a true bit at some natural stage. A second test decides Y(t) given t and any finite list containing t and all immediate β-reducts of every member. Each test must have a closed program. On a valid list code outside the promise the second program must still produce a bit, which may be either value.")
head("Meaning of a program")
text("Use the " + lean("representation relation",18,"Realizer") + " for functions, numbers, lists and syntax trees. Inputs are closed codes, including for open syntax. Data act by folds. A function must work on every closed representation of its arguments. A Boolean selects its specified branch by weak head steps for all closed alternatives. This condition requires a witness in the pure lambda calculus.")
end([lean("ByProgram",106),lean("ByData",109),lean("criterion",112),link(earlier,"Algebraic criterion and graph construction")])

start(2,"Program transformations","Why both translations have programs")
text("Use the " + link(earlier,"earlier criterion") + " with its exact functions present and accept. It proves the algebraic argument and both logical translations. We show that these functions take represented inputs to represented outputs. The closure rules used here are proved in " + lean("Realizer",53,"Realizer") + ". They cover application, combining functions pointwise, pairs, abstraction and folds.")
head("From a decider to two tests")
text("For a decider x for X, let Y be the terms reaching X. The earlier criterion makes Y constant on E-classes via the context Ω applied to the hole, where Ω = (λx.x x)(λx.x x). At stage i, search the finite pool of terms of rank at most i for a path within that pool from t to a term accepted by x. Every finite path eventually fits. For the other test use the supplied graph instead. No reduct can leave it.")
text("Rank a variable j by j+1, a lambda by one plus its body rank and an application by one plus the maximum child rank. Compute rank by a syntax fold and generate the finite pool by iteration. To compute a maximum, add to the first input the truncated difference of the second and first. Iterate predecessor for subtraction.")
text("Generate all sublists by a fold, keeping each old choice and also a copy prefixed by the new element. For finite reachability require the start to belong to the pool. Test that every sublist containing the start and closed under steps inside the pool contains the target. The reachable set is itself such a sublist. The test uses the verified list of one-step reducts, membership, finite conjunctions and Boolean implication. It terminates even on a cycle.")
head("From two tests to a decider")
text("On input t of rank n, accept if a term in the rank-n pool is witnessed by stage n and reaches t within the pool. Also accept if the graph test accepts t on some closed sublist containing t. Both conditions use only the finite operations above and the supplied programs. The earlier proof shows that the terms reaching this X are exactly Y. Its algebraic conditions then give E.")
text("For the opening example the comparison has a closed program. The " + lean("one-comparison theorem",111,"Recognition") + " gives β-conversion, so both sides are inhabited. If E identifies Ω with λx.Ω x, no X can work. The former always succeeds and the latter never does. The equivalence therefore also rules out the data.")
end([lean("subsets",52),lean("reach",67),lean("enumerate",82),lean("finiteGraph",87),lean("build",102)],
    [lean("extract",116,tests),lean("realize",121,tests),lean("positive",142),lean("forbidden",146)])
pdf.save()
