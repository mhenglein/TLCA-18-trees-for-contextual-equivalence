"""Build the recognition and complexity note with the fonts listed in paper/README.md."""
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
out = Path(__file__).resolve().parents[1] / "output/pdf/boundaries.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("The complexity of recovering beta conversion")
pdf.setAuthor("TLCA 18 research notes")
W, H = A4
left, width = 52, W - 104
ink, accent, gray = "#17283b", "#006861", "#465665"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
proof = repo + "/blob/fdf6a585828c53ae982f3deaacbff0114551a1b4/verification/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
main = "Levels"
tests = "Diagonal"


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


marks = "https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72"
olp = "https://builds.openlogicproject.org/content/lambda-calculus/lambda-calculus.pdf#page=8"
criterion = repo + "/blob/cd4c5465158c932a8edd44c50577d4c4e47e7077/output/pdf/classification.pdf"
proofnote = repo + "/blob/fdf6a585828c53ae982f3deaacbff0114551a1b4/research/claims/C011.md"
start(1, "Results", "The complexity of recovering β-conversion")
text("Take a variable x. Accept exactly the terms x U U. This is a decidable syntax test with one comparison. Now ask whether a term x P Q can reach an accepted term. It can exactly when P and Q have a common reduct. A very small membership test can recover an undecidable equality.")
head("Two bounds")
text("A bottom-up recognizer of any recovering set must distinguish all closed normal forms. Hence finite state does not suffice. One comparison at two fixed paths suffices. In the opening example compare left-right and right in the binary application tree.")
text("Given a program deciding membership, determining whether its set recovers β-conversion is Π₃-complete. This holds even for primitive recursive tests satisfying return. Determining return alone is Π₂-complete. Completeness refers to computable many-one reductions.")
head("What recovery means")
text("Use finite pure lambda terms up to bound renaming. Both terms and contexts may be open. A context has one hole. Its binders may capture free names in the inserted term. Write P =β Q for a common reduct. Reduction allows zero or more β-steps in any position.")
text("Relative strong activity means reaching a term R A₁ … Aₙ where each argument is in X and every reduct of R can reach a root redex. The list may be empty. X recovers if agreement on this observation in all contexts is exactly =β. We use " + link(peng, "Peng’s first-visit trees") + " and the following " + link(criterion, "classification") + " proved in the preceding note. Recovery is equivalent to both conditions below.")
text("1. Return. Every reduct of every member of X can reach X again.")
text("2. Separation. For any closed A, B with A ≠β B, choose an orientation. In some member of X, simultaneously replace disjoint occurrences of reducts of the first by the second. Some such edit must give a term that cannot reach X.")
head("Why finite state fails")
text("Assign each variable index any state, compute each node’s state by a fixed function of the child states, and decide membership solely from the final state.")
text("If two distinct closed normal forms induce the same state, every edit between them preserves the state. At a cut the only reduct is the original form. Apply the constructor functions upwards. Neither direction can separate. The infinitely many unused prefixes of λx.x therefore need distinct states, even with arbitrary states for variables. In the opening example confluence gives return. Editing the second A in x A A gives separation.")
end([lean("Classification",293,"Classification"),lean("distinguish",37,"Recognition"),lean("noFinite",69,"Recognition"),lean("oneComparison",111,"Recognition")],
    [link("https://tlca.di.unito.it/opltlca/problem18.pdf","TLCA 18"),link(proofnote,"Proof notes, coding and verification scope")])

start(2, "Upper bound and termination", "What a certificate can prove")
text("A Π₂ property has a computable test with quantifiers “for every challenge, some answer”. Π₃ adds “for every attempted refutation”. Code finite syntax and lists by naturals as on page 5. Use any standard acceptable numbering of programs. Promise total Boolean output on these codes, or require it as part of the index set. Write X(p) as the existence of a stage witnessing acceptance of p. A bounded program simulation suffices, even for an enumerable X.")
head("Two kinds of challenge")
text("For return, supply a term, a positive stage and a path to a reduct. Illegal challenges pass automatically. Otherwise demand a path from the reduct to a member and its acceptance stage. This is Π₂.")
text("For separation, supply two closed terms. Accept either two paths to a common reduct, or a member with its acceptance stage, an orientation and an edit. A finite tree describes the chosen positions, with reduction paths at the cuts. Defeat an edit by supplying a path from its result to any member and an acceptance stage.")
text("These tests are computable. For each step enumerate all redexes in the finite term. Each edit is checked by descending through matching constructors or verifying the path at a cut. This is precisely the classification on page 1. Thus recovery is in Π₃. Requiring also that the input program always returns a Boolean adds a Π₂ condition.")
head("A clock with exactly one step")
text("Write I = λx.x, D = λs.λz.s s and C₀ = D D. Let Cₖ have k extra vacuous binders over C₀. The only contraction adds one binder. D is normal, and the same redex persists under each new binder. This is the term called beast in Peng’s development.")
text("Let Nᵢ be i vacuous binders over I. Put pair(U,V) = λz.z U V for closed U,V. Accept all pair(U,U), and accept pair(Nᵢ,Cₖ) if k is zero or program e halts on i within k steps. Read the two counts from sizes and verify the shapes. If e never halts on i, the first tick from the seed at zero cannot return. If it halts at time j, any clock at stage m can advance to max(m,j). Ordinary twin pairs can always rejoin.")
text("Let Ω = (λx.x x)(λx.x x). For closed A ≠β B change the last A in pair(Ω A,Ω A) to B. The two arguments cannot rejoin and Ω A cannot become a numeral. Thus separation always holds. Totality is Π₂-complete, so this gives the exact return bound. A program ignoring i gives the single-input halting reduction.")
end([lean("game",172,"Upper"),lean("uniqueTick",34,"Complexity"),lean("returning",119,"Complexity"),lean("totalityReduction",154,"Complexity")],
    [link(marks,"Marks, Proposition 17.4"),link(upstream+"Scout.lean#L6","Peng, Scout.lean")])

start(3, "The main construction", "A family of partial tests for equality")
text("For the matching lower bound we need an enumerable sequence of equivalences Lᵢ, compatible with application and abstraction. Their intersection must be =β, yet for every n some closed A ≠β B must satisfy Lᵢ(Ω A,Ω B) for every i below n. The finite prefix can miss a different pair each time.")
head("Protect one equation at a time")
text("Let Z be Church zero, λf.λx.x. For every finite list F of equations we will specify a closed term b(F). For each equation e between arbitrary terms, take the least system D(e) closed under reflexivity, single β-steps, symmetry, transitivity and both constructors. Add Ω Z = Ω b(F) for every F containing e. With a strictly smaller proof of e in this system as premise, infer anything. Only finite proofs count.")
text("We arrange that b(F) =β Z precisely when some e in F is proved in D(e). Suppose now that D(e) proves e. Every generator of that system becomes a β-equality. If e were a genuine inequation, induction on derivation height would give only β-equalities. The rule allowing every conclusion would already require a shorter proof of e. Hence D(e) proves e exactly when e is a β-equality.")
head("Constructing b without a circular test")
text("For any finite term u set bᵤ(F) = u applied to the Church numeral encoding (u,F). On this code, search for a proof of some e in F in its own system using bᵤ. Return zero on success, otherwise continue forever. This is a partial recursive function. Page 5 gives its exact stage test. To generate a new equation we only build syntax for bᵤ(G). We never run u.")
text("By " + link(olp,"lambda-definability") + " choose a closed term U for this one function. Undefined inputs have no normal form. Set b(F) = U applied to the code of (U,F). A proof found by search gives reduction to Z. In its absence, conversion to Z would imply reduction to this normal form by confluence, which is impossible. The " + link(proofnote,"proof notes") + " give the coding and closure argument. Lean verifies the reduction given a representative of this numerical search. Its existence uses the external theorem.")
head("Taking finite intersections")
text("Take increasing finite pools of equations exhausting all pairs, and let Lᵢ intersect D(e) over pool i. Each is uniformly enumerable by waiting for finitely many proofs. Every inequation is excluded by its own test. For a prefix below n, let F list exactly the genuine inequations in pool n. Earlier pools are subsets of pool n. None can trigger, so b(F) ≠β Z. All the tests in the prefix equate Ω Z with Ω b(F), either by a generator or because the system proves everything. Only this existence argument chooses F noncomputably.")
end([lean("protect",208,tests),lean("detects",253,tests),lean("misses",259,tests),lean("searchCode",83,"Coding"),lean("reductionFor",102,"Coding")])

start(4, "Matching bound", "Encoding the third quantifier")
text("Let f(r,s,t) be a computable Boolean predicate. We construct a single decidable set X which always satisfies return and recovers exactly when the following assertion holds.")
text("For every r there exists s such that f(r,s,t) holds for every t.", "Bold", 12, 17, accent, 11)
head("A bounded guess")
text("Call (i,j) good if for every row r up to i some s up to j works for all t. A bad guess has a finite refutation. Choose a failing row and, for each s up to j, a counterexample. The largest counterexample bounds this search. If the assertion holds, each i has a good j by taking the largest of finitely many witnesses.")
text("With vᵢ and vⱼ free de Bruijn indices, accept just terms of the following shape, associated to the left.")
text("((((vᵢ vⱼ) Cₖ) P) Q)", "Bold", 14, 19, accent, 9)
text("Accept if by stage k we have either witnessed Lᵢ(P,Q) or refuted (i,j). No extra constants or binding restrictions are used. Every reduct keeps the tags, advances or preserves the clock, and reduces the payloads independently. Therefore reaching X from this term means exactly Lᵢ(P,Q) or a bad guess. In one direction advance the clock far enough. In the other use that Lᵢ contains β-conversion. This also proves return.")
head("Separation in both cases")
text("If the assertion holds, choose closed A ≠β B. Pick a test distinguishing them and a good guess at its level. For some k the frame with payloads A,A is accepted. Replace the last A by B. No reducts of A and B can be related, since Lᵢ contains β-conversion. The frame cannot reach X.")
text("If row n fails, good guesses have level below n. Take A,B from the finite-prefix property. Consider any disjoint edit from Ω A to Ω B in a member, allowing reducts at its cuts. Every reduct of Ω A is Ω a for a reduct a of A, since Ω only repeats itself and never becomes a lambda. Neither a variable-headed prefix nor a subterm of Cₖ has this shape. All cuts lie in P or Q. At a good guess, Lᵢ equates each Ω a with Ω A by β and Ω A with the replacement Ω B by the prefix property. Induction up the two syntax trees relates each payload to its edited version. Transitivity and symmetry relate the edited payloads to each other. Advance the clock to their proof stage. Bad guesses return regardless of payloads. Reverse edits work by symmetry. A common reduct of Ω A and Ω B would give a common reduct of A and B. Thus the guarded pair is incompatible but lacks a separating edit.")
text("Hard-wire the input of any Π₃ set into its matrix f. Page 5 explains why even a primitive recursive decider suffices. This gives the matching lower bound.")
end([lean("tag",108),lean("returning",128),lean("positive",135),lean("hidden",192),lean("lower",206),lean("exactReduction",296,tests)])
start(5, "Appendix", "Finite stages and effectiveness")
head("Coding the search")
text("Pair naturals a,b by (a+b)² + a. Sums s give disjoint intervals starting at s². The components can be read by bounded search. Encode variables, abstractions and applications by three times their index, body code or paired child codes, plus 0, 1 or 2 respectively. Use zero for the empty list and one plus a pair for cons. Pair the term code with the list of equations. This injection suffices. Search ignores invalid codes.")
text("Start with no terms and just the empty list. To pass from stage n to n+1, retain prior terms and add variable n, lambdas over prior terms and applications of prior terms. Pool n is the square of stage n terms. Keep prior lists and prepend each equation in pool n to each prior list. Induction covers every finite term and list.")
head("Enumerating finite derivations")
text("Start each D(e) empty. At stage n+1 retain previous facts. Add identities and all one-step β-contractions on stage n terms. Apply symmetry, transitivity, abstraction and application to old facts. Add the guarded generators from stage n lists containing e. If e was already a fact, add pool n. Every entry thus has a finite proof. Conversely, induction on a proof gives a stage for its conclusion. Take a maximum for finitely many premises and wait until all required syntax is available.")
text("At time k, try each stage k term u and list F with the given joint code. Test whether any e in F occurs in its own facts by stage k with bᵤ. This bounded search uses only syntax. The standard partial-function theorem gives a representative that reduces to Church zero exactly on successful inputs. One may close an open representative by substituting Ω for its free variables. Internal steps of marked copies repeat them. No copy can become a lambda. All other steps lift before substitution, and a normal form can retain no marked copy.")
head("The membership program")
text("Reject malformed frames. Check Cₖ by subtracting the size of C₀ and rebuilding. At each stage up to k test all systems in pool i for the payload equation. Alternatively find r ≤ i such that every s ≤ j has a false entry by time k. All operations above use primitive recursion and finite list operations, given a primitive recursive matrix.")
text("For a total recursive matrix replace t by a pair (t,h). Test that no negative output occurs on (r,s,t) within h steps. Use true on invalid pair codes. This bounded simulation is primitive recursive. Quantifying over all t,h gives the original condition because the matrix is total.")
end([lean("facts",83,tests),lean("stage",99,tests),lean("search",79,"Coding"),link(olp,"Open Logic, Definition 1.4 and Theorem 1.5")])
pdf.save()
