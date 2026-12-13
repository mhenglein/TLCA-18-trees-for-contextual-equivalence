"""Build the representation note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/representation.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("Which lambda theories are representable?")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/dc132e1190ee608ce5e6642739c9b4b0286efa4a/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "Basis"
tests = "Representation"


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


criterion = repo + "/blob/cd4c5465158c932a8edd44c50577d4c4e47e7077/output/pdf/classification.pdf"
obs = "Obstructions"
cerda = "https://rcerda.pages.math.cnrs.fr/fichiers/papiers/these.pdf#page=88"
algebra = "https://moraschini.github.io/files/2021/poset-all-logics-1.pdf#page=4"
start(1,"Other theories","Which lambda theories are representable?")
text("Every parameter accepts Ω = (λx.x x)(λx.x x) for relative strong activity. No parameter accepts its η-expansion λx.Ω x. This single distinction already rules out βη-conversion. Another distinction rules out both Böhm and Lévy–Longo tree equality. We give an exact criterion for any proposed theory, including when the parameter can be decidable.")
head("The observation")
text("This follow-up treats only the fourth observation in " + link("https://tlca.di.unito.it/opltlca/problem18.pdf","TLCA 18") + ". Use finite pure terms, possibly open, up to bound renaming. A one-hole context may capture free names. All reductions are finite β-reductions in any position. For a set X, relative success means reaching R A₁ … Aₙ, where each Aᵢ belongs to X and every reduct of R can reach a root redex. We call such R root-active. The empty list is allowed. A theory is represented when equality is precisely agreement on this success in every context.")
text("Ω is itself root-active. An abstraction remains an abstraction under reduction, so cannot succeed. Already the empty context distinguishes the terms in the opening example.")
head("Two terms with the same bottom tree")
text("Put I = λx.x, G = λx.x x I and T = G G. Then T takes one head step to T I. Its reducts consist exactly of T followed by finitely many copies of I. Indeed G and I are normal. The only contraction adds another I. No such reduct is an abstraction or has a variable head. Neither T nor Ω has a weak head normal form. Neither has a head normal form either, since that would itself be a weak head normal form.")
text("Thus both terms give bottom under each of the " + link(cerda,"two ordinary tree definitions") + ". This uses only their bottom clauses. A head normal form here means a variable head with arguments under a finite prefix of lambdas. Head activity in TLCA 18 is a different observation.")
text("Yet T fails for every X. Use the finite permanent argument list of " + link(peng,"Xuyang Peng") + ". His results cover finite open de Bruijn terms. A " + link(upstream+"Basic.lean#L50","weak head step") + " contracts the root or steps in the function position, never under a binder. Root-active terms have the empty list. If a term takes weak head steps to P Q and P has list l, prepend Q to l. Such a list is unique when it exists. A term succeeds precisely when it has a list and every entry reaches X. Given a list l for T, use T as P in the rule above. With Q = I and the step from T to T I, the rule gives T a second list, one longer. This contradicts uniqueness.")
text("The result excludes any relation identifying all terms without a weak head normal form. It also excludes every extension of the three proposed equalities.")
end([lean("noEta",21,obs),lean("noFloor",37,obs),lean("noWeak",74,obs),lean("noWeakBottom",95,obs),lean("noHeadBottom",114,obs)],
    [link(upstream+"Observation.lean#L159","Peng, Floor.push"),link(upstream+"Observation.lean#L212","uniqueness"),link(upstream+"Observation.lean#L230","floor_iff"),link(cerda,"Cerda, Definitions 2.30 and 2.31")],
    [link(peng,"X. Peng, First-Visit Trees for Contextual Equivalence in the Lambda Calculus (2026), §2")],
    [link(cerda,"R. Cerda, Taylor Approximation and Infinitary Lambda-Calculi (2024), p. 78")])

start(2,"Characterization","A test on the quotient")
text("Let E be any congruence containing β-conversion. A congruence is an equivalence preserved by application on either side and by abstracting any specified free name. A subset of E-classes can be read as a predicate on terms constant on each class.")
head("Theorem")
text("E is represented by some decidable X exactly when there is a subset Y of its classes with the following properties. Let P(t) mean that the finite permanent argument list of t exists and all its entries belong to Y.")
text("1. P is constant on E-classes.")
text("2. No strictly larger congruence preserves P.")
text("3. Y is computably enumerable on terms. A total Boolean program also decides Y(t) given t and any finite list containing t and closed under all single β-steps. Its answer on invalid data is immaterial.")
text("These are algebraic and program conditions, with no quantification over observing contexts. This is an existence criterion. It does not give a decision procedure for arbitrary E.")
head("Proof of the algebraic part")
text("For any predicate P, agreement in all contexts is the largest congruence preserving it. This is the familiar " + link(algebra, "Leibniz congruence") + " argument. The empty context gives preservation. Composing contexts gives compatibility with both application positions and abstraction. Conversely, induction over a context shows any congruence preserving P implies agreement there. Page 4 gives the induction with capture.")
text("Suppose X represents E. Set Y = R(X), the terms reaching X. Relative success on Ω t is exactly Y(t), by the one-entry list. This context makes Y constant on E-classes. Now P is precisely relative success, giving 1 and 2. Condition 3 follows on page 3.")
text("Conversely, page 3 builds a decidable X with R(X) = Y. Here Y is β-invariant since E contains β. Thus P is relative success. By 1, agreement in all contexts contains E. By 2 it equals E.")
head("Positive example")
text("Let X consist of λz.z U U for closed U. A reduct of such a pair can return to X. Its two components reduce independently and confluence joins them. Thus R(X) is β-invariant by confluence. Peng’s stability criterion then gives contextual agreement on β-convertible terms. For open M and N, close both using the same prefix of binders, yielding A and B. Apply Ω to a pair with fixed first component A and the prefixed hole second. The test succeeds for M. Success for N forces A and B to have a common reduct, hence M and N too after removing the prefix. See the " + link(proof+"Universal.lean#L182","full theorem") + ".")
end([lean("plug",50,tests),lean("nested",65,tests),lean("criterion",93,tests),lean("extract",116,tests),lean("realize",121,tests)])

start(3,"Effective bases","How to build the membership test")
text("For every β-invariant Y, condition 3 is necessary and sufficient for Y = R(X) with X decidable. A finite closed graph means a finite list of terms containing all immediate reducts of all its vertices. It may include open terms and cycles. For example, Ω alone gives such a graph.")
head("Necessity")
text("Given a decider for X, enumerate paths to X by finite stages. Within a supplied closed graph all possible reducts remain inside it. Search just this graph. This decides Y on the promised inputs. Closure is itself testable by listing the finitely many one-step reducts of each vertex.")
head("Sufficiency")
text("Rank a de Bruijn variable i by i+1. Give a lambda one plus its body rank and an application one plus the maximum child rank. The pool Uₙ of terms of rank at most n is finite and computable. For input t of rank n, accept if either of these finite tests succeeds.")
text("1. A term p in Uₙ has appeared in Y by stage n and reaches t along a path in Uₙ.")
text("2. A sublist of Uₙ containing t is a closed graph on which the supplied program accepts t.")
text("Finite reachability can be checked by testing every subset containing the start and closed under the permitted edges. If all contain t, the reachable subset does too. The exhaustive version makes no claim of efficiency.")
text("Every accepted t belongs to Y by β-invariance or correctness on closed graphs. This gives R(X) contained in Y. Now take p enumerated at stage s. If a reduction from p attains rank at least s, stop at the first such point t. Its rank bounds the whole prefix and the enumeration time. Test 1 accepts t, even if the prefix is empty.")
text("Otherwise every reduct has rank below s. Choose a reduct t of maximum rank. All reducts of p form a finite closed graph within the pool at that rank. Since t belongs to Y, test 2 accepts. The maximum is used only in the proof.")
head("Why both conditions matter")
text("For each i put i unused binders over I to form a distinct normal numeral. Mark the β-classes of numerals with indices in an enumerable undecidable set. This union is enumerable and β-invariant. Each numeral is normal, so any basis must answer its membership directly. That would decide the index set. The " + link(criterion,"earlier test") + " on page 2 recovers β. Rebuilding X from its two programs preserves Y = R(X).")
text("Lean checks the two transformations for Boolean functions. Actual computable inputs give computable outputs because each program uses only bounded finite operations and calls to its inputs.", "Sans", 10.4, 14, gray)
end([lean("presentOk",114),lean("crossing",158),lean("recoverBasis",206),lean("mustDecide",219),lean("rebuilt",147,tests)])
start(4,"Proof details","Capturing contexts and finite tests")
head("Insertion and composition")
text("Contexts are a hole, C A, A C or λx.C. The side term A is arbitrary. Number free names by natural numbers. Bound variables use the distance to their binder, starting at zero. Entering a binder named x changes a free-name environment ρ to e(x,ρ), sending x to 0 and any other i to ρ(i)+1.")
text("Write C[p,ρ] for insertion, using ρ to rename the free indices of p in the hole and of each side term, and entering each binder as above. For any function σ from natural numbers to natural numbers put τ(i) = σ(ρ(i)). Renaming C[p,ρ] by σ gives C[p,τ]. At a hole use composition of term renamings. This law holds on variables by definition, on applications child by child and under a lambda because lifting preserves composition. In either application case it follows from the induction hypothesis and the same law on the other child. At a binder, the lifted σ fixes 0 and maps i+1 to σ(i)+1. Composing this lift with e(x,ρ) gives e(x,τ), by separating i = x from the other names.")
text("In particular C[p,id] renamed by σ is C[p,σ]. If p E q, induction gives C[p,id] E C[q,id]. At a hole use the premise. Applications use left or right compatibility. Under λx apply compatibility for abstraction at x to the induction hypothesis, then use (λx.C)[p,id] = λ.(C[p,id] renamed by e(x,id)), and likewise for q.")
text("Write C[D] for replacing the hole of C by D. Then C[D[p,id],ρ] = C[D][p,ρ]. At a hole this is the identity just proved. Each application retains its side term. Each binder uses induction with the entered environment. So agreement in all contexts persists under every constructor, by taking D to be that constructor with a hole.")
head("What the programs receive")
text("Use finite constructor codes for terms and ordinary lists of such codes, with the edges given by one-step β-reduction. Both tests are total. The first takes (p,i) and returns a bit, with Y(p) true exactly if some stage i returns true. Test 1 on page 3 tries all i from 0 to n. The second takes (p,L). Its bit must equal Y(p) whenever p is in L and L contains all immediate reducts of each member.")
text("To obtain the first program from X at stage i, search within Uᵢ for a path from p to a member of X, failing if p is absent. Every finite witness eventually fits. Generate the pool of rank at most n+1 from indices through n and all lambdas and binary applications with children in Uₙ, starting with the empty pool. Enumerate all sublists by keeping or deleting each entry. These operations terminate even when β-reduction itself cycles.")
end([lean("renameEnv",34,tests),lean("ordinary",47,tests),lean("compatible",75,tests),lean("via",64),lean("present",110),lean("accept",139)])
pdf.save()
