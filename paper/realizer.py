"""Build the closed search note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/realizer.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("A closed term for the diagonal search")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/ccc3fa46b018024f8377a0791d09834d46e65d97/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "UnboundedSearch"
tests = "SearchProgram"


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


base = "Realizer"
data = "DataFolds"
trees = "TermFolds"
earlier = repo + "/blob/521f3f661e2fccb5e33e152f28fd43fef88535cd/"
start(1,"An explicit representation proof","A closed term for the diagonal search")
text("As a warm-up, use the stage test x = k. Start at k = 0 and try successive stages. For x = 2 the first two tests fail and the third returns true. With a different program using constant false, every stage fails. A proof about the chosen strategy alone would leave open the possibility that some other reduction reaches a result.")
head("Theorem")
text("Fix the " + lean("finite stage test",79,"Coding") + " B(x,k) on page 4. There is a closed pure lambda term U such that, for every natural x, U C(x) reduces to Z exactly if some natural k has B(x,k) true. Here C(x) is the canonical Church numeral λf.λz.f iterated x times on z, and Z = C(0). When no stage succeeds it cannot even reduce to an abstraction. We use finite β-reduction at any position, including below a lambda.")
text("One U discharges the same premise in the " + link(earlier+"output/pdf/boundaries.pdf","complexity lower bound") + " and in the " + link(earlier+"output/pdf/sites.pdf","unbounded replacement example") + ". The original proofs use the standard representation of partial recursive functions. Here we build a representative of just this search in Lean.")
head("The loop")
text("Let F be a closed term implementing B. Given closed representations x and k, F x k must select its true or false branch by deterministic weak head steps. Let S implement successor. Pages 2–4 construct these programs. A weak head step contracts the root or steps in the function position.")
text("W = λw.λx.λk. F x k Z (w w x (S k))<br/>U = λx. W W x Z", "Bold", 12, 18, accent, 9)
text("U C(x) enters round 0 in one step. Write d(0) = Z and d(k+1) = S d(k). By induction d(k) represents k. Round k is W W C(x) d(k). Three head contractions give F C(x) d(k) Z (W W C(x) d(k+1)). This takes head steps to Z if B(x,k) holds, and to exactly round k+1 otherwise. If any stage succeeds, induction on its distance from the current stage gives a finite path to Z. Earlier success only shortens it.")
head("Why a failed search never produces a lambda")
text("Call a term live if some finite weak head path takes it to a round of the failing run. A live term can take a head step to another live term. Use the first step of the path, or start the next round if the path is empty. Since a weak head step is unique, every finite head reduct stays live. An abstraction has no such step. Yet " + link(upstream+"Core.lean#L104","Peng’s factorization lemma") + " says that any full reduction to an abstraction entails a weak head path to an abstraction. The abstraction reached may have a different body. Either way it cannot be live.")
end([lean("unfoldCycle",42),lean("forever",53),lean("roundStep",88),lean("find",96),lean("delayed",128),lean("empty",132)],
    [lean("searchTerm",140),lean("both applications",144),link(upstream+"CoreRed.lean#L96","H.det"),link(peng,"X. Peng, First-Visit Trees (2026)")])

start(2,"Finite programs","How to verify a representation")
text("For each type A, write R(a,p) when term p represents a value a of A. Require R(a,p) whenever p reaches q by weak head steps and R(a,q). Write Real(a) if R(a,p) for some closed p. For a function f from A to B, R(f,t) means R(f(a),t p) for every a of A and every closed p with R(a,p). At Boolean type R(b,t) means that for all closed u and v, t u v takes weak head steps to u if b is true, and to v otherwise.")
head("Composition, pairing and binding")
text("Application of two closed representatives implements application of the values. λx.x implements identity, λx.λy.x implements constants, and λf.λg.λx.f x (g x) combines two functions pointwise. A pair of values is represented by a term taking weak head steps to λk.k u v for closed representatives u and v. Select either component by applying the corresponding Boolean. To turn a function h on pairs into one on two arguments use λx.λy.h (λk.k x y). Closedness makes substitution under these binders literal.")
text("These rules suffice for the finite expressions below. Replace a pair of inputs by a single argument with two projections, then combine applications pointwise. A proof tactic selects the rules by syntax. Each application of a rule is checked by Lean. This constructs an existence proof without assuming that every mathematical function is a program.")
head("Folds")
text("At natural number type R(n,p) requires R(f iterated n times on a, p s z) for every represented type D, function f from D to D and start a of D with closed representatives s and z. Church numerals meet this condition by induction. Successor adds one application. Iterating on pairs (index, value) gives primitive recursion, hence addition, multiplication and equality.")
text("For every D, represented combiner c from A and D to D and start z in D, a list program applied to their closed representatives must represent the right fold. The empty list is λc.λz.z. Given closed codes u and v of head and tail, the cons code λc.λz.c u (v c z) works by the function rule twice. The identity program exposes the fold. A map is this fold with the empty output and the combiner that prefixes each transformed element. For filtering, use the predicate to select the prefixed or unchanged list.")
text("For primitive recursion, start at (0,z) and send (i,a) to (i+1,f i a). Induction gives the stage and the desired value. For equality, a zero first input tests the other for zero. A successor rejects zero and otherwise compares the two predecessors.")
text("All these specifications are preserved by head expansion. A head path in the function lifts through any number of arguments, and the output relation is preserved by expansion. For a Boolean or pair simply concatenate head paths.")
end([lean("Model",10,base),lean("Real",18,base),lean("Real.combine",53,base),lean("Real.curry",86,base),lean("numeral",199,base)],
    [lean("Real.natRec",54,data),lean("Real.foldL",86,data),lean("Real.tree",22,trees),lean("Real.below",120,trees)])

start(3,"Open syntax as data","Substitution and one-step reduction")
text("An open term is finite syntax. The program representing that syntax is closed. For example, the variable with index 7 can be stored using the numeral C(7). No evaluation of that free variable occurs.")
head("Syntax fold")
text("For any represented type D, supply three handlers. The variable handler takes a number to D, the lambda handler takes D to D, and the application handler takes two values of D to D. For every choice of closed programs v,l,a for them, a code p for a term must make p v l a represent its fold in D.")
text("For a variable i use λv.λl.λa.v C(i). For a lambda with body code p use λv.λl.λa.l (p v l a). For an application with codes p and q use λv.λl.λa.a (p v l a) (q v l a). Three head contractions followed by the function rule verify each code. Thus every finite term has a closed code by structural induction. Folding into pairs of syntax and a result makes both the original child terms and their computed values available.")
head("Environments beneath binders")
text("Use de Bruijn indices with zero for the nearest binder. To rename by r, fold into functions of r. A variable i becomes variable r(i). Rename both children of an application. At a lambda rename its body by the lift taking zero to zero and i+1 to r(i)+1, then restore the lambda. Write raise for renaming each free index by successor.")
text("Substitution by σ, a function from numbers to terms, returns σ(i) at variable i. It acts on both children of an application. Under a lambda, use the substitution sending zero to variable zero and i+1 to raise(σ(i)). Both lifted environments are programs by primitive recursion. Instantiation at the redex (λ.b) u is one special case of this substitution. In b, send zero to u and i+1 to variable i. This removes one binder. The definitions keep new bound occurrences fixed and prevent capture of the substituted free indices.")
head("Enumerating all one-step reducts")
text("A variable has none. Under a lambda wrap each body step in a lambda. At an application, include all steps of either child, keeping the other fixed. Add the root contraction just described when the function is a lambda. These three cases exhaust the ordinary β-rules. Inductively every listed step is valid and each valid step is listed. This is a syntax fold with rebuilt children, finite lists and the substitution programs above.")
end([lean("Real.varCode",33,trees),lean("Real.lamCode",42,trees),lean("Real.appCode",51,trees),lean("Real.below",120,trees)],
    [lean("Real.rename",93,trees),lean("Real.subst",107,trees),lean("Real.next",142,trees),lean("Upper.step",19,"Upper")])

start(4,"The exact test","Finite derivations as data")
head("Pools and codes")
text("Start with no terms and just the empty list of equations. For stage n+1 retain all entries from stage n. Add variable n and all lambdas and applications built from old terms. Prefix each old list by each pair of old terms. If the old pools have u terms and v lists, the new lengths are 1+2u+u² and v(1+u²), counting repeats. Structural induction covers all terms and lists, taking the maximum of the child stages.")
text("Pair a and b by (a+b)²+a. At fixed sum s the codes lie between s² and s²+s, strictly below (s+1)², and determine a. Code a variable, lambda or application by three times the index, child code or paired child codes, plus tag 0, 1 or 2 respectively. An equation is a pair of term codes. An empty list has code 0 and a cons code is one plus the pair of head and tail codes. Write code(t,L) for the pair of the term and list codes. These folds are injective by induction. No decoding is needed.")
head("One finite round of inference")
text("Fix syntax t and a designated equation e. Start with no conclusions. At stage n+1 retain the old conclusions and make just the following additions, all from stage n.")
text("• For each term in the old pool add its equation with itself and with each one-step reduct. Add the reverse and the lambda wrapping of each old conclusion. For every two old conclusions add componentwise application and, if the middle terms match, their transitive composite.")
text("• For each old list G containing e add Ω Z = Ω (t C(code(t,G))), with Ω = (λx.x x)(λx.x x). This constructs syntax without running t. If e is an old conclusion, also add every pair of terms from the old pool. New conclusions can leave the pool. With c old conclusions and r steps listed from the old terms, the new list has at most 3c+2c²+u+r+v+u² entries.")
head("Selecting the result")
text("B(x,k) tests all terms t and lists L from pool k with code(t,L) = x. It accepts exactly if some e in L occurs by stage k in its own system for t. A missing code gives false. Any finite witness fits at the maximum of its input and proof stages. Folds implement each finite round, primitive recursion runs k rounds, and finite disjunction tests the candidates. Hence a closed F on any representations of x and k selects exactly the branch for B(x,k), as required on page 1.")
text("At revision ccc3fa4 run python3 scripts/check_formal.py for the exact axiom audit and both kernel checks. The numerical classification of program indices is a separate mathematical argument.", "Sans", 10.4, 14, gray)
end([lean("Real.rules",90,tests),lean("Real.facts",95,tests),lean("Real.search",111,tests),lean("Represents",99,"Coding"),lean("searchCode",83,"Coding")],
    [link(earlier+"research/claims/C011.md","The diagonal construction"),link(proof+"axioms.json","Axiom manifest")])
pdf.save()
