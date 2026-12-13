"""Build the simulation note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/unification.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("One simulation for two guarded proofs")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/b4b089da0b9cafaf4c3ced50224fda428f28d083/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "Simulation"
tests = "ConsequencesX"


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


finite = "Finite"
classification = "Classification"
earlier = repo + "/blob/cd4c5465158c932a8edd44c50577d4c4e47e7077/"
start(1,"A consequence of persistence","A lower bound for every reduct")
text("Take Ω = (λx.x x)(λx.x x) and I = λx.x. The term Ω (Ω (λy.I)) has 23 syntax nodes, counting variables, applications and lambdas once each. Its only two redexes are the copies of Ω. Contract either and the entire term is unchanged.")
head("Theorem")
text("If X recovers β-conversion, then for every n some x in X has this property. Every reduct of x has more than n nodes and still contains a redex. The witness x is fixed before choosing the reduction, which may have length zero.")
text("We use finite pure terms including open ones. In the fourth observation of " + link("https://tlca.di.unito.it/opltlca/problem18.pdf","TLCA 18") + ", a term succeeds if it β-reduces to a root-active term applied to a finite list of members of X. The list can be empty. Root activity means every reduct can reach a root redex. Recovery means that agreement on success in every one-hole context, allowing capture, coincides with β-conversion.")
head("Short proof")
text("By the " + link(earlier+"research/claims/C008.md","persistence theorem") + ", each closed A has a witness x in X such that every reduct of x contains a reduct of A as literal syntax. Put n unused binders over I to form Nₙ. Take A = Ω (Ω Nₙ). Exactly as in the example, A reduces only to itself. It has n+22 nodes. A subterm cannot exceed the size of the enclosing term. Every reduct of x therefore has the required size and contains Ω.")
text("Taking n = 0 gives a member with no normal form. Taking x itself as reduct rules out any bound on the sizes of nonnormal members.")
head("Where persistence comes from")
text("Here is the argument from the " + link(earlier+"research/claims/C007.md","classification") + ". Form P = λz.z A I and Q = λz.z A K, with K = λa.λb.a. The terms Ω P and Ω Q have no common reduct because their outer syntax persists and I and K are distinct normal forms. Recovery gives an edit of some x in X replacing disjoint reducts of one term by the other, in some direction, with a result y unable to reach X.")
text("Page 2 matches each reduct p of x with a reduct q of y. If p = q, return from p lets y reach X, contradicting escape. Thus some mark remains, with a reduct of A in its first pair component, in either direction.")
head("Why the earlier proof still matters")
text("A separate uniform statement fixes n first. The pair Ω (Ω Nₙ) and Ω (Ω Nₙ₊₁) defeats every X whose nonnormal members have at most n nodes, simultaneously. The two terms are closed and have no common reduct. They also agree on all four other observations by " + link(peng,"Xuyang Peng’s first-visit tree results") + ". Page 2 unifies both proofs.")
end([lean("Recovers.persistent",104,tests),lean("Inside.size",117,tests),lean("Recovers.large",121,tests),
     lean("boundedFailure",131,tests),lean("nonnormalizing",136,tests)],
    [lean("obstruction",142,finite),link(earlier+"output/pdf/classification.pdf","Classification and persistence"),link(earlier+"output/pdf/two-tests.pdf","Uniform pair")])

start(2,"Shared argument","One simulation for two proofs")
text("Link identical variables. Link corresponding abstractions and applications of linked children. One additional rule, called a mark, links Ω u with Ω v for u in P and v in Q. Each allowed set consists of closed terms and is stable under one parallel β-step (Par). Either side may also impose a fixed condition before allowing marks. Exchanging the two sets and their conditions reverses every link.")
head("Reduction and binding")
text("A mark is closed, so renaming leaves it unchanged. All other cases follow by structural induction. Two substitutions with pointwise linked values preserve links. The mark stays fixed, variables use the premise and applications use induction twice. Under a binder, lift both substitutions. Keep index zero fixed and raise the other values by one, using renaming. Filling any context preserves links since its hole applies a common renaming and the binder case uses the entered environment.")
text("Match a parallel β-step on the left. At a mark the head Ω remains Ω. The reduct of u remains in P, so leave the right term unchanged. A variable, lambda or application with steps only in its children uses the corresponding constructors. At a root contraction the two functions must both be lambdas, since a mark cannot be a lambda. Match the reductions of the bodies and arguments and use the substitution result to contract on both sides. Iterate for finite reductions.")
text("For root activity take any right reduct, match backwards to a left reduct, reach a root redex there, then match forwards. The last link preserves a root redex since no mark is a lambda or a root redex. This proves transfer in both directions.")
head("Two uses")
text("For the uniform pair, put P = Q = {Ω Nᵢ | i at least n}. A mark is Ω (Ω Nᵢ). Each occurrence may use different indices. Both its payload Ω Nᵢ and any term containing the mark have more than n nodes and contain a redex. Neither can belong to X. When matching a successful form, transfer the root-active base and keep each argument identical. A mark on the entire application would require Ω Nᵢ in X, also impossible. This proves the simultaneous statement.")
text("For persistence take P and Q to be the independent reducts of two fixed closed terms, including zero steps. Both sets are closed under Par by concatenation. A mark now links possibly different reducts behind Ω. The " + link(earlier+"research/claims/C008.md","earlier proof") + " uses this case to keep a surviving occurrence through every reduction of one witness. Both instances now share the same induction, including the substitution and root-redex cases.")
end([lean("Link",34),lean("Link.sub",64),lean("Link.fill",80),lean("Link.step",88),lean("Link.red",121),lean("Link.root",130)],
    [lean("Mark",62,finite),lean("Mark.active",112,finite),lean("Trace",127,classification),
     lean("Trace.edit",163,classification),lean("persistentOfEscape",92,tests)])
pdf.save()
