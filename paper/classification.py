"""Build the classification note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/classification.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("Which sets recover beta conversion?")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "Classification"
tests = "ConsequencesX"


def line(y):
    pdf.setStrokeColor(HexColor("#abc9c6"))
    pdf.line(left, y, W-left, y)


def text(s, font="Body", size=11.55, leading=16.5, color=ink, gap=8):
    global y
    for raw, sub in [("₁", "1"), ("₂", "2"), ("ₖ", "k"), ("ᵢ", "i"), ("ₙ", "n"), ("ₓ", "X")]:
        s = s.replace(raw, f"<sub>{sub}</sub>")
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
    pdf.drawRightString(W-left, 30, f"{num}  /  4")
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


start(1, "Classification", "Which sets recover beta conversion?")
text("This note classifies one parameter in Peng’s solution to TLCA 18. Let I = λx.x. The set of all terms is too permissive. The set of all normal forms is too restrictive. Yet the set of pairs of identical closed terms works. What makes the difference?")
head("Theorem")
text("Fix any set X of finite pure lambda terms. Write R(X) for all terms that can reduce to a member of X. Agreement in every context on relative strong activity with parameter X is exactly beta conversion if and only if X has both properties below.")
text("1    Return", "Bold", 12, 15, accent, 3)
text("Every reduct of a member of X belongs to R(X). It may take further steps to get back to X.")
text("2    Separation by replacement", "Bold", 12, 15, accent, 3)
text("For each pair of closed terms A, B with no common reduct, there must exist an order (U,V) = (A,B) or (B,A), a member x of X and a finite selection of pairwise disjoint positions in x with the following property. At each selected position the subterm is a reduct of U. Simultaneously replacing these subterms by copies of V gives a term that cannot reach X.")
text("The member x may be open. The selected reducts may differ. A selection can include the root, but no chosen position may contain another. Leaving everything intact cannot work.")
head("Scope and meaning")
text("Use finite terms up to bound renaming. Inputs and fixed parts of a one-hole context can be open. Plugging can capture free names. Write →* for zero or more beta contractions anywhere, with capture-avoiding substitution. Beta conversion is the existence of a common reduct by Church–Rosser.")
text("A term is root-active if every reduct can reduce to a root redex. Relative success means reaching R A₁ … Aₖ where R is root-active and every Aᵢ is in X. Allow k = 0. Direct success just means membership in R(X).")
text("The same criterion characterizes recovery by direct success. This compares global properties of X. Take X empty. Direct success is then impossible. Relative success still distinguishes the root-active Ω from the identity I, even in the empty context. Peng’s first-visit theorem also gives the result for literal equality of the relative trees. The proof uses only finite reductions.")
end(["Lean", lean("Definitions", 12), lean("classify", 293), lean("classifyTrees", 296),
     lean("direct_iff", 303), lean("Ordinary beta steps", 70, "TLCA18")],
    ["Background", link("https://tlca.di.unito.it/opltlca/problem18.pdf", "TLCA Problem 18"),
     link(peng, "Xuyang Peng, First-Visit Trees (2026), Thm 1.1, Prop 2.2 and Cor 2.3")])

start(2, "Sufficiency", "Turning replacements into a test")
head("Return preserves success")
text("Suppose p →* q and p →* x with x in X. Confluence gives a common reduct of q and x. By return it can reach X. Thus q can reach X. The reverse implication prefixes the steps from p to q. So direct success is invariant under beta conversion.")
text("Peng’s saturation criterion gives the same for relative success. To see why, join a successful form R A₁ … Aₖ with a competing reduct. No reduct of R is a lambda, since a lambda cannot reach a root redex. Inductively each step stays within R or one argument. The new head is still root-active, and each new argument can return to X. Reduce them separately. This works also when k = 0. Both observations therefore respect conversion.")
text("Plugging preserves a common reduct. Induct on the context. Applications lift steps on either side. Under a binder, apply the same capture of free names on both sides. Each body step still contracts the same redex, after renaming inner bound variables to avoid clashes in the substitution. In indices this is preservation of reduction by renaming and abstraction.")
head("An edit separates open inputs")
text("Let M and N have no common reduct. Close both by the same list of binders over the union of their free names. Write A and B for the results. For x and y, for example, use λx.λy.x and λx.λy.y. Closing each separately would give two identities.")
text("A common reduct of A and B would still have the prefix. Open it at the original names, first renaming inner binders away from them. Every contraction under the prefix projects to the same body contraction. This would give a common reduct of M and N.")
text("Take a separating replacement, exchanging M and N if needed. At every selected site put a hole under the closing prefix. With M in all holes, each closed copy can reduce independently to the selected subterm, yielding x in X. With N in all holes the result cannot reach X. Change one filling at a time. Some change flips direct success. Fixing all other copies gives a one-hole context. The closing prefix shields its contents from outer binders. Lean uses Peng’s Below.many and named_order to implement this argument.")
head("The channel")
text("Put Ω = (λx.x x)(λx.x x). Its only contraction returns Ω. Every reduct of Ω U is Ω V with U →* V. Such an application never reaches a root redex, so a successful form must have V in X. Conversely Ω itself is root-active. Thus Ω U succeeds relatively exactly when U reaches X. Prefix the separating context by Ω. This proves sufficiency for both observations.")
end(["Lean", lean("Returns.forward", 37), lean("Edit.program", 64), lean("criterion_direct", 89), lean("Direct.recovers", 109)],
    ["Peng", link(upstream+"Probes.lean#L30", "channel"), link(upstream+"Probes.lean#L107", "saturation"),
     link(upstream+"Programs.lean#L62", "Below.many"), link(upstream+"Capture.lean#L179", "named_order")])

start(3, "Necessity", "Finding the edit inside X")
text("Direct recovery forces return by the empty context. It implies relative recovery by invariance and the channel. Relative recovery forces return by Ω [ ]. We now deduce separation.")
head("Suppose no replacement escapes in either direction")
text("For some closed A, B without a common reduct assume every allowed edit of every x in X reaches X, in both orders, for all selections and reducts. We prove Ω A and Ω B agree in every context. This contradicts recovery, since a common reduct would require a common last argument.")
text("Trace pairs of terms by four rules. Match equal variables, matching lambda bodies, corresponding children of applications, or a marked pair")
text("Ω a    and    Ω b,     where A →* a and B →* b.", "Body", 13, 19, accent)
text("The hole gives a mark. A binder cannot change its closed contents. At either application match the fixed child with itself. Swapping A and B reverses traces. Common renaming preserves them by induction. So does substitution by related terms. Variables use the hypothesis and applications use both children. Under a binder keep the new variable and shift the substitutions by renaming. Closed marks stay fixed.")
head("Matching reductions")
text("Match a step in a mark by doing nothing. Ω stays fixed and a reduct of a is still a reduct of A. At an ordinary redex the matching term has the same application and lambda constructors, since a mark is neither a lambda nor a root redex. Contract both, using the substitution property for duplication and erasure. For steps in a child use induction.")
text("Iterate in either direction. Root activity transfers. Match an arbitrary reduct back to the root-active side. Continue there to a root redex and match forward. The root redex still matches a root redex.")
head("Transferring the observation")
text("If a traced argument is in X, replace all marked payloads a in it by B. The sites are disjoint and by hypothesis the result reaches X. Reducing the B copies to their respective b gives the other argument. By return and confluence it too reaches X.")
text("Match the reduction to a successful form and induct on k. At zero transfer root activity. If k is positive and the application matches componentwise, use induction on its left child and the argument result on its right. Otherwise the whole application is a mark Ω a. The last-argument premise gives a in X. Start the edit at x = a itself and replace its root, giving B. Thus B reaches X, so b does too by return. The channel gives success of Ω b. Symmetry finishes the proof.")
end(["Lean", lean("Trace", 127), lean("step", 180), lean("root", 222), lean("edit", 232), lean("active", 250),
     lean("collision", 270), lean("Recovers.separates", 285)])

start(4, "Consequences", "What the criterion rules out")
head("Worked example and independent conditions")
text("For closed U, V put pair(U,V) = λz.z U V. Its variable head forces every reduct to be a pair of independent reducts. Let X consist of pair(U,U) for closed U. Return holds because the two reducts of U can meet by confluence. Replace just the second A in pair(A,A) by B. Reaching X would give a common reduct of A and B. This proves separation.")
text("All terms together satisfy return but no edit escapes. Conversely, pair(code(U),U) with an injective normal syntax code separates by editing U alone. Yet reducing I I to I with its code unchanged prevents return, where I = λx.x. See the earlier note for the code.")
head("Every closed term must persist somewhere")
text("If X recovers conversion, then for every closed A some x in X has the following property. Every reduct of x contains a reduct of A as a literal syntactic subterm. To prove this, take K = λx.λy.x. Separate Ω pair(A,I) from Ω pair(A,K). They have no common reduct since I and K are distinct normal forms.")
text("An escaping edit x to y traces the two terms by page 3, marking the selected occurrences with the two pairs as parameters. Match any reduction of x by one of y. Equal results would let y reach X by return. Thus a mark survives, since all unmarked rules preserve equality. Its pair contains a reduct of A. The position may vary. Taking A = Ω shows some member of X has no normal form. Taking arbitrarily large closed normal forms for A rules out every finite X, since each such A must occur literally.")
head("Finite membership queries cannot decide recovery")
text("Let Nᵢ be I under i vacuous lambdas. Accept all Nᵢ, and also pair(Nᵢ,pair(A,A)) for every closed A at each enabled index i. Return always holds. One enabled index suffices for separation by the same edit as above. A pair cannot reduce to a numeral, since its lambda body is an application. With none enabled, every member is normal and recovery fails.")
text("On the all-disabled set, take any finite list of terms queried. Enable just one index larger than all their sizes. Every added member is larger than any query. Even an adaptive deterministic procedure would see the same answers. Both sets have decidable membership. Count the binders and check the tag, then compare the two copies literally. This limitation concerns queries to X alone. Conversely, retaining only queried members always gives a failing match by the finite-set bound.")
end(["Lean", lean("Controls", 18, tests), lean("Persistence", 114, tests), lean("Labels", 103, "Labels"),
     lean("Finite queries", 153, "Labels"), lean("noFiniteDecision", 169, "Labels")],
    ["Earlier work", link(repo+"/blob/main/output/pdf/two-tests.pdf", "Two fixed tests"),
     link("https://doi.org/10.1016/0022-0000%2892%2990040-P", "Scott’s pair argument in Honsell and Ronchi Della Rocca (1992), Thm 8")])
pdf.save()
