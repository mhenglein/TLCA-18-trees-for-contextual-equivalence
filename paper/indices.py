"""Build the index complexity note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/indices.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("The index complexity of recovering beta conversion")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/5ce355df1fa7d36d8e62038c9a9207e12e1e082a/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
main = "IndexTheorem"
prior = repo + "/blob/5ce355df1fa7d36d8e62038c9a9207e12e1e082a/"


def line(y):
    pdf.setStrokeColor(HexColor("#abc9c6"))
    pdf.line(left, y, W-left, y)


def text(s, font="Body", size=11.7, leading=16.95, color=ink, gap=8):
    global y
    for raw, sub in [("ₑ", "e"), ("ᵤ", "u"), ("₊", "+"), ("₀", "0"), ("₃", "3"), ("₁", "1"), ("ⱼ", "j"), ("₂", "2"), ("ₖ", "k"), ("ᵢ", "i"), ("ₙ", "n"), ("ₓ", "X")]:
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
    pdf.drawRightString(W-left, 30, f"{num}  /  5")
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


start(1, "Computability", "Which programs recover β-conversion?")
text("Given a program deciding membership in X for the fourth observation of " + link("https://tlca.di.unito.it/opltlca/problem18.pdf","TLCA 18") + ", how hard is it to tell if contextual equivalence is β-conversion? The full difficulty persists for primitive recursive programs.")
head("Theorem")
text("On page 2 each total scheme Eₑ gives a possibly partial program Pₑ by search. Let Xₑ contain the finite terms on whose codes Pₑ returns 1. Take the set of indices e satisfying both conditions below.")
text("1. On every natural input, Pₑ returns a bit.<br/>2. For all terms M and N, agreement in every context on relative strong activity for Xₑ holds exactly when M and N have a common β-reduct.", "Sans", 12.1, 16.8, ink, 9)
text("This set is Π₃-complete under computable many-one reductions. Hardness holds by primitive recursive maps whose outputs always decide membership by a primitive recursive function and satisfy return. Dropping condition 1 gives another Π₃-complete set. So does taking just primitive recursive syntax codes, with output 1 as acceptance. Replacing condition 2 by return alone gives a Π₂-complete set.")
head("Terms and observations")
text("Use finite pure λ-terms, possibly open. A context has one hole, can bind free names on plugging and need not close its input. Success means reaching R A₁ … Aₖ by zero or more β-steps anywhere, with each Aᵢ in Xₑ. Allow k = 0. Every reduct of R must be able to reach a root redex. Use ordinary capture-avoiding β-substitution.")
text("By the " + link(prior+"output/pdf/classification.pdf","classification theorem") + ", condition 2 is equivalent to return plus separation. Return means that every reduct of a member can reach a member. Page 3 gives an equivalent separation test using one application. We use Xuyang Peng’s " + link(peng,"finite setting") + " and his Lean development. The index question is a follow-up.")
head("Example")
text("Accept exactly the terms (v A) A for one fixed free variable v of index zero. From (v A) B we can reach acceptance precisely when A and B have a common reduct. The head stays fixed while the two arguments reduce independently. Confluence gives return. For closed A and B in different β-classes, the test λx.v A x succeeds on A and fails on B. Here v stays free under the binder.")
text("The totality clause matters. A program that diverges everywhere accepts the same terms as one that always returns zero. Only the second returns a bit on every input. In the version without condition 1, acceptance describes a computably enumerable set.")
end([lean("classical_index_complete",106,"TLCA18"),lean("promised",38),lean("enumerable_complete",31),lean("primitive_complete",198,"Certificates")],
    [lean("return_complete",29),lean("classify",224,"Classification"),lean("oneComparison",111,"Recognition")])

start(2, "The numerical model", "One search suffices")
text("Write [a,b] = (a+b)(a+b+1)/2 + a. Its projections follow the diagonals from (0,0), moving from (a,0) to (0,a+1) and otherwise to (a+1,b−1). Thus both projections are bounded by the input. Use unary primitive recursive (PR) functions generated by identity, constants, successor, projections, pairing, composition and recursion with a parameter.")
head("An independent definition of computability")
text("Call a graph G enumerable if G(x,y) holds exactly when some s has r([x,[y,s]]) = 1 for a PR function r. A total function is computable if its graph is enumerable. A set S is Π₃ if there is a total computable Boolean matrix F such that n belongs to S exactly when for every i some j passes F(n,i,j,k) for every k. Omit the last universal for Π₂. Completeness means membership and a computable map from each set at that level preserving both answers.")
head("Numbering the programs")
text("Decode e = [tag,u]. For tag 0, payloads 0 through 3 denote identity, successor and the two projections, in that order. Larger u gives the constant u−4. Otherwise split u into two smaller codes for f and g. Tags 1 and 2 pair their outputs or compose f after g. All larger tags iterate from f(a) for b steps on [a,b], taking v to g([a,[i,v]]) at step i starting at 0. Induction in both directions gives exactly the PR functions Eₑ.")
text("Universal evaluation is not PR. Otherwise e mapped to Eₑ(e)+1 would have a code contradicting its value there. Instead, check proposed equations Eₑ(x) = y from right to left. Each row includes two hints. Keep it only if the basic rule holds or the required subcomputations are already certified and the rule gives y. For recursion at b+1 require the row at b and the step equation. This finite check is PR. Induction on the list gives soundness. Induction on e, then on b for recursion, extends any verified table with the desired computation by adjoining its premises first.")
head("Allow partial functions")
text("Run Pₑ on x by testing Eₑ([x,k]) for successive k from zero. The first nonzero value y+1 gives y. A certificate lists k, y and a table proving all earlier zeros and this value. Extend the table successively for each test, obtaining one table for the prefix. A stage number codes a proposed certificate. Checking it only uses PR operations on a finite list. No bound on the search is being assumed. Thus runs have enumerable single-valued graphs. Conversely scan k = [y,s] and emit y+1 if r([x,k]) = 1, else zero. A witness gives a least success and uniqueness forces its output. Without a witness the program diverges. This proves the converse for every single-valued enumerable graph.")
end([lean("PR",61,"Numeric"),lean("normal forms",15,"NormalForms"),lean("primitive",33,"Schemes"),lean("expresses",68,"Schemes"),lean("derives",112,"Certificates")],
    [lean("verified",85,"Certificates"),lean("exactRun",53,"SingleSearch"),lean("universal",101,"SingleSearch"),lean("computes_iff",138,"SingleSearch")])

start(3, "Upper bounds", "One application tests separation")
text("Say p hits X if p reaches a member. Under return, hitting is invariant under β-reduction. Indeed, join the reduct with the member and use return on that member. The converse follows by concatenation. We claim that under return, recovery is equivalent to this test.")
text("For each closed A,B, either they have a common reduct or some term t makes exactly one of t A and t B hit X. The tester t may be open.", "Sans", 12.4, 17.2, accent, 9)
head("Proof of the test")
text("By classification, recovery gives, in one order, a member p that stops hitting after disjoint occurrences of reducts of A are replaced by B. Call the result q. Build a body u whose instantiation at A reduces to p and whose instantiation at B equals q. Use index zero for every cut, raise other variables by one and combine application bodies. Under a λ, swap free indices zero and one in the recursively built body before abstracting. This exchanges the test slot and the local binder. Closedness keeps A and B unchanged. Take t = λu and use invariance at q.")
text("Conversely, by the classification theorem it suffices to recover β-conversion using direct hitting in place of relative strong activity. If two terms agree on hitting in every context, close them by a common prefix of binders capturing their free indices. Use C[−] = t (λx₁. … λxₙ.[−]) in the capturing order. The tester t stays outside. By invariance, Peng’s named-context translation preserves this comparison. The closed terms must therefore join. Each reduction below that prefix preserves all outer binders, so stripping them gives a join of the original terms. Conversely a join persists inside every context and invariance gives agreement.")
head("A finite matrix for the quantifiers")
text("Code a variable i, abstraction b and application p q by [0,i], [1,b] and [p+2,q], using codes for children. This is a bijection. Compute by a table of previous values, indexed by [term,depth]. Every child has smaller code. Under λ, for body code b, parent code p and depth d, [b,d+1] is smaller than [p,d]. The sum cannot increase and the first component breaks a tie. Every recursive call therefore uses an earlier entry. Thus shifts and substitution are PR. At the target index insert the shifted argument, lower greater indices and keep smaller ones. This gives the finite list of all β-successors.")
text("Starting with p, repeatedly retain the list and append all successors. A hit has two witnesses, an iteration and a positive program certificate for some listed term. A join uses two iterations. For return, challenge a positive certificate and a reduct with its iteration. Require a hit there whenever valid. This and total bit output are Π₂. For a closed pair choose a join or a direction, a tester and a hit. In the latter case every proposed opposite hit must fail. Ignore open challenges. Pair the answers, giving Π₃.")
end([lean("applications",79,"ApplicationTest"),lean("binder",110,"TermCodes"),lean("substitution",60,"BetaCodes"),lean("nextP",82,"BetaCodes")],
    [lean("hit_iff",75,"Waves"),lean("returnsBound",67,"Bounds"),lean("compare_iff",98,"Bounds"),lean("numerical_upper",7,"Completeness")])

start(4, "Hardness", "Compile the input into a program")
text("Let r verify the graph of the total Boolean matrix. For Π₃ replace k by [k,s] and test r([[n,[i,[j,k]]],[0,s]]) ≠ 1. A false entry has a certificate refuting this test. A true one has none. For Π₂ replace j by [j,s] and test r([[n,[i,j]],[1,s]]) = 1. These tests are PR jointly in all arguments. Conversely every PR matrix has a PR graph test.")
head("From a matrix to a language")
text("Use the " + link(prior+"research/claims/C011.md","diagonal lemma") + " and the " + link(prior+"output/pdf/realizer.pdf","closed search term") + " U. For every three-place Boolean matrix F the lemma gives an explicit test B(U,F,p) with return. It recovers exactly if every row i has a j passing every k. To recall the mechanism, a term carries a level, a proposed bound on the row witnesses, a clock and two payloads. It passes if the clock allows a proof that the payloads are related at that level or a refutation of the bound.")
text("Each level intersects finitely many proof systems on all terms, one per equation. If a system proves its own equation, every generator there becomes a β-equality since U then returns zero on its defining list. A first false equality cannot come from explosion, which requires the equation at an earlier stage. Failed search takes infinitely many deterministic head steps. A β-path to Church zero would force head reduction to reach a λ, a contradiction.")
text("On a true instance, good bounds exist at all levels and the intersection is β-conversion. A failed row leaves only a finite prefix of possible good levels. The lemma supplies a closed inequation hidden throughout that prefix and proves that no separating edit exists. The noncomputable choice of a list witnessing this failure is used only in the proof.")
head("Why the map is effective")
text("Let F be the transformed matrix at n. The test B is PR jointly in n and the code of p. Reading the frame, counting clock binders and checking candidate syntax use the table on page 3. At each stage, generate finite lists of terms, equations and blocks. Extend the previous facts by finite loops over premises, including pairs for transitivity. Lists use zero for empty and one plus a pair for cons. A generator builds syntax containing U and a numeral. The test never evaluates U. Primitive recursion on the clock bounds the stages and all matrix queries are PR.")
text("For any such predicate H(n,x), take a fixed scheme on [n,[x,k]] computing H(n,x)+1. Compose with the pair of a literal n and identity. This gives a PR map from n to code. Search succeeds at zero and returns the bit, on both yes and no inputs. For pure PR codes specialize H directly. This proves all three lower bounds. For Π₂ use the " + link(prior+"research/claims/C011.md#lower-bound","clock lemma") + " instead. Its finite test is PR, always separates and satisfies return exactly when every row has a witness. The same compilation finishes the proof.")
end([lean("normal₃",69,"NormalForms"),lean("searchTerm",140,"UnboundedSearch"),lean("reductionFor",102,"Coding"),lean("membershipP",82,"FrameCodes")],
    [lean("clockTestP",70,"ClockCodes"),lean("specialize",70,"SingleSearch"),lean("hard₃",90,"IndexSets"),lean("hard₂",103,"IndexSets"),lean("protect",208,"Diagonal"),lean("find",96,"UnboundedSearch")])

start(5, "Appendix", "From certificates to partial recursion")
text("The graph convention on page 2 agrees with the classical closure rules for partial recursive functions. We prove this and spell out the two substitutions used in the paper.")
head("A second definition, with no program codes")
text("Start with PR maps. Close graphs under pairing outputs, composition, primitive recursion with a parameter and minimization. A composition needs an actual intermediate value. Recursion needs a base output and a defined step at each preceding value. Minimization returns k if the test at k gives zero and each earlier test gives some positive value. An undefined earlier test blocks the search. Single-valuedness follows by induction, since two different minima would require both zero and a positive value at the first.")
text("Every such graph is enumerable. Equality of PR values has a direct test. Pair certificates for conjunction and store an intermediate value beside its certificate for existential quantification. For a bounded universal test, pack a certificate for each index as a nested pair, with zero for the empty sequence. Repeated right projection followed by left projection recovers each entry. A finite loop checks all of them. Induction on the length proves that any finite collection of successes has such a code.")
text("For recursion store the newest value first. To certify n steps, check the base at position n and, for i below n, check step i from position n−i to position n−i−1. Removing the newest entry gives the preceding history. Conversely prepend the last step’s value. Minimization uses a certificate for zero and a bounded family of certificates for earlier positive values.")
text("Conversely every single-valued enumerable graph is a run by page 2. Minimize the PR test that returns zero just when Eₑ([x,k]) is positive. Recompute that value at the minimum and take its predecessor. Thus both definitions agree on partial maps and hence on the total matrices and reductions used in the theorem.")
head("Two substitutions")
text("For a fixed scheme d, write node(j,p,q) = [j,[p,q]]. Insert n using node(2,d,node(1,[0,n+4],[0,0])). It maps x to E<sub>d</sub>([n,x]). Each constructor is PR. For search, x here pairs the input with a counter. The scheme ignores the counter.")
text("In the body proof let σ exchange 0 and 1, lifting it past a binder by fixing 0 and sending i+1 to σ(i)+1. For closed A, substituting A at zero in λ(σ u) gives λ(u[A]). The local variable stays bound, the test slot receives A unchanged, and higher indices lose one. These three cases give exactly the lifted substitution on the two sides.")
end([lean("Partial",19,"Kleene"),lean("history",120,"Kleene"),lean("partial_iff",234,"Kleene"),lean("eq₂",278,"Kleene"),lean("eq₃",283,"Kleene"),lean("promised_membership",296,"Kleene")],
    [lean("fixArg",88,"Schemes"),lean("fixed",94,"Schemes"),lean("swap01_ren_inst",14,"ApplicationTest"),lean("unpadJoin",60,"Universal")])
pdf.save()
