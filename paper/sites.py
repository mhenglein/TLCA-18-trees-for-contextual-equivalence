"""Build the replacement note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/sites.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("How many replacements are needed?")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/12a82d5c82b1f0351e38d2c89c02a40480c4060b/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "Branches"
tests = "Hierarchy"


def line(y):
    pdf.setStrokeColor(HexColor("#abc9c6"))
    pdf.line(left, y, W-left, y)


def text(s, font="Body", size=11.55, leading=16.5, color=ink, gap=8):
    global y
    for raw, sub in [("ᵤ", "u"), ("₀", "0"), ("₃", "3"), ("₁", "1"), ("ⱼ", "j"), ("₂", "2"), ("ₖ", "k"), ("ᵢ", "i"), ("ₙ", "n"), ("ₓ", "X")]:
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
    pdf.drawRightString(W-left, 30, f"{num}  /  3")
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


marks = "https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72"
olp = "https://builds.openlogicproject.org/content/lambda-calculus/lambda-calculus.pdf#page=8"
criterion = repo + "/blob/cd4c5465158c932a8edd44c50577d4c4e47e7077/output/pdf/classification.pdf"
proofnote = repo + "/blob/12a82d5c82b1f0351e38d2c89c02a40480c4060b/research/claims/C011.md"
start(1, "Replacements", "When is one replacement enough?")
text("Suppose a term has two good copies. Change one and the other can grow two new copies. Change both at once and the term can fail forever. This simple behavior occurs in pure lambda calculus and determines a strict hierarchy of tests.")
head("Setting")
text("For a set X write R(X) for terms reaching X in zero or more β-steps anywhere. X recovers when contextual agreement on relative strong activity with parameter X is exactly β-conversion. Use finite pure terms, including open ones. A one-hole context may capture free names. Relative success means reaching a root-active base applied to zero or more arguments in X. Every reduct of the base must be able to reach a root redex. The original tree result is due to " + link(peng, "Xuyang Peng") + ".")
text("Our earlier " + link(criterion, "classification") + " says X recovers exactly when it satisfies return and separation. Return requires that every reduct of a member can reach X. For separation take any two closed terms A,B with no common reduct. In some member replace disjoint occurrences of reducts of A by B, or use the opposite orientation. Some such edit must give a term outside R(X). Choose a single orientation throughout. The cost counts all selected sites. The member itself may be open, including below binders. Sites cannot overlap, but their chosen reducts may differ.")
head("Theorem")
text("1. Recovery is equivalent to return and one-site separation in R(X).")
text("2. For every positive k there is a decidable recovering set for which k sites suffice in literal members and k minus one do not.")
text("3. There is a single decidable recovering set for which no finite bound works in literal members.")
head("Proof of the first assertion")
text("Factor a simultaneous edit into one-site edits, changing left subtrees before right ones. Disjointness keeps each remaining cut intact. A separating sequence starts in X and ends outside R(X). Just before it first leaves R(X), one replacement therefore suffices. The intermediate starting term may lie outside X.")
text("Conversely suppose return holds for X. By confluence, return holds for R(X) as well. Join any two reducts, one of which is in X, then use return from the join. Now apply the classification to R(X). Its direct-observation version characterizes agreement on reaching R(X) in all contexts. Since R(R(X)) = R(X), the same version gives recovery for X.")
text("This leaves the original one-hole contexts unchanged. We count sites inside an accepted term, after any evaluation or duplication.")
end([lean("sequence",40,"Sites"),lean("one",49,"Sites"),lean("closure",86,"Sites"),lean("classify",293,"Classification")])

start(2, "Finite thresholds", "A leaf that makes two leaves")
text("Use I = λx.x and Ω = (λx.x x)(λx.x x). For closed U,V write pair(U,V) = λa.a U V. Let T accept only pair(U,U). Since the variable head persists, reaching T from a pair means its two closed arguments have a common reduct. In particular T satisfies return.")
head("The syntax")
text("F(l,r,y) = λa.a l r y<br/>D(z) = λx.λa.a (x x) (x x) z<br/>leaf(y,z) = D(y) D(z)", "Bold", 12, 19, ink, 10)
text("Read these patterns with raw de Bruijn indices. Index zero means the nearest binder, and one the next outer binder. In D each x has index one. In F only the first two arguments are children. A good leaf has closed z in T. Count good leaves recursively at these child positions, counting every other shape as zero. Let Xₖ require at least k, for k positive. The shapes are disjoint. The finite count agrees with selecting k such leaves. At a branch select as many as needed or available on the left, then the remainder on the right.")
head("Why one survivor suffices")
text("A root step of leaf(y,z) gives F(leaf(z,z), leaf(z,z), w). The final argument w is ignored. Only z needs to be closed. It cannot be captured. Reductions may still occur inside z. Inside D only the payload can reduce, and in F only the three arguments can reduce. Consequently, a leaf whose closed z can reach T retains at least one such descendant after every step. Use return for T if z changes. Reduce the surviving payload to T, then unfold its leaf repeatedly until k leaves are good. This proves return for Xₖ. For example, if k = 2 and one leaf is lost, one unfolding of the restored survivor recreates two good leaves.")
head("Upper and lower bounds")
text("Take any closed A,B without a common reduct. Make a tree of exactly k leaves, each leaf(I,pair(A,A)), with I in each ignored field. Change the last A to B in every leaf. Every right payload now fails to reach T. By the same two reduction cases, every reduct remains a tree of failing leaves, so cannot reach Xₖ.")
text("For necessity use Ω I and Ω K, with K = λx.λy.x. They have no common reduct since Ω only repeats itself and I,K are distinct normal forms. No cut can cover a branch or its variable-headed prefixes. Thus a cut can hit at most one of the disjoint selected leaves as they stand in the literal member. Count sites before restoration. Fewer than k cuts leave a survivor. At each branch the child costs sum to at most the parent cost, so descend through a child with more selected leaves than cuts. Restore from the survivor. The argument applies in both directions to every member.")
end([lean("stepCell",53),lean("restore",137),lean("survive",191),lean("emptyRow",235),lean("strict",252),lean("finiteTest",247,tests)])

start(3, "Unbounded costs", "One set for every proposed bound")
text("We use the following theorem from the " + link(proofnote,"complexity proof") + ". Each Lᵢ is an equivalence on terms, contains β-conversion and respects application and abstraction. Positive instances are uniformly enumerable. Two properties matter.")
text("1. Any two terms without a common reduct are distinguished by some Lᵢ.")
text("2. For any n some closed A,B have no common reduct, yet Ω A and Ω B are related by every Lᵢ with i below n.")
text("Briefly, protect each equation e by a separate finite-proof system. Add Ω Z = Ω b(F) for each finite list F containing e, where Z is Church zero. Allow every conclusion after proving e. A self-coded search makes b(F) reduce to Z exactly when some listed equation is proved in its own system. Then if e is proved all its added generators are β-valid, so e was already a β-equality. Intersect systems over increasing finite pools. Each genuine inequation is excluded in its own system. Listing just the genuine inequations in a pool gives a common nontrivial generator for its prefix. The linked proof gives the search and its external lambda-definability step.")
head("A decidable parameter")
text("Let C₀ = W W for W = λs.λz.s s. Each β-step adds one vacuous binder. Write Cₖ for the clock after k steps. At level i accept a right payload pair(Cₖ,pair(P,Q)) for closed P,Q if Lᵢ(P,Q) has been witnessed by stage k. Such a payload reaches acceptance exactly when Lᵢ(P,Q) holds. Advance the clock for sufficiency. For necessity use β compatibility. Hence the payload test has return.")
text("Put the term vᵢ t in X if the variable index i heads an application to a tree t with at least i+1 good leaves at level i. Accept no other terms. Return follows by page 2. To prove recovery take arbitrary closed P,Q without a common reduct. Use property 1 to choose i with Lᵢ(P,Q) false. Use i+1 leaves with a clock witnessing Lᵢ(P,P). Change the second P to Q in every right payload. The tag persists and every leaf fails forever. This proves separation.")
head("Why no finite bound works")
text("Now fix a proposed bound n. Use property 2 to choose G = Ω A and H = Ω B. G and H have no common reduct, since Ω only repeats itself and A and B have none. In any literal member replace up to n disjoint reducts Ω a of G by H, where A reduces to a. At tags i ≥ n at least one good leaf survives n cuts. For i below n, no guarded cut can affect the tag, constructors, fixed x x expressions or clock. A cut may affect an ignored field without changing its role. Closed slots stay closed. Each cut in a payload relates Ω a to G by β and G to H by Lᵢ. Compatibility up the syntax and transitivity preserve the relation between both payloads. Advance the clock and restore. Symmetry handles H to G. No member yields a separating edit within the proposed bound.")
end([lean("reach",92,tests),lean("preserve",160,tests),lean("recovers",203,tests),lean("safe",216,tests),lean("effective",240,tests)])
pdf.save()
