"""Build the three-page follow-up. Pass the folder containing the four TTF files if needed."""
import sys
from pathlib import Path

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor
from reportlab.platypus import Paragraph

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "/System/Library/Fonts/Supplemental")
for name, file in [("Serif","Georgia"), ("Sans","Arial"), ("Bold","Arial Bold"), ("Math","Times New Roman")]:
    pdfmetrics.registerFont(TTFont(name, str(folder / (file + ".ttf"))))
out = Path(__file__).resolve().parents[1] / "output/pdf/two-tests.pdf"
out.parent.mkdir(exist_ok=True, parents=True)
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("Two fixed tests for relative strong activity")
pdf.setAuthor("TLCA 18 research notes")
W,H = A4
x = 55
width = W-2*x
ink, teal, gray = "#162735","#006C65","#43566B"
repo = "https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence"
pin = repo + "/blob/bc932f48d7693d0c7b7b0671b979db3d8ff79df7/verification/"
upstream = "https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/"
peng = "https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf"

def line(y):
    pdf.setStrokeColor(HexColor("#B5C9CD"))
    pdf.setLineWidth(.6)
    pdf.line(x,y,W-x,y)

def start(page, title):
    global y
    pdf.setFillColor(HexColor(teal))
    pdf.setFont("Bold",10)
    pdf.drawString(x,H-44,"TLCA 18    /    RESEARCH NOTE")
    pdf.drawRightString(W-x,H-44,"13 DECEMBER 2026")
    line(H-55)
    line(48)
    pdf.setFillColor(HexColor(gray))
    pdf.setFont("Sans",9)
    pdf.drawString(x,31,"Relative strong activity     •     AI-assisted research and Lean verification")
    pdf.drawRightString(W-x,31,f"{page}  /  3")
    y=H-74
    text(title,"Bold",24,28,ink,14)

def text(s,font="Serif",size=11.35,leading=17,color=ink,gap=9):
    global y
    for token, index in [("ₙ₊₁","n+1"), ("ₙ","n"), ("ᵢ","i"), ("ⱼ","j"), ("ₓ","X"), ("₁","1"), ("ₖ","k")]:
        s=s.replace(token,f"<sub>{index}</sub>")
    s=s.replace("→*",'<font name="Math">→</font><super>*</super>')
    p=Paragraph(s,ParagraphStyle("p",fontName=font,fontSize=size,leading=leading,
                                 textColor=HexColor(color),splitLongWords=False))
    _,h=p.wrap(width,800)
    y-=h
    p.drawOn(pdf,x,y)
    y-=gap

def head(s):
    text(s,"Bold",14,18,teal,5)

def eq(s):
    text(s,"Math",15,22,teal,10)

def link(url, label):
    return f'<link href="{url}" color="{teal}"><u>{label}</u></link>'

def end(links):
    print("body ends at",round(y))
    if y < 92:
        raise ValueError("Body too long")
    text(links,"Sans",9.6,13,gray,0)
    if y < 56:
        raise ValueError("Links too low")
    pdf.showPage()

start(1,"Two fixed tests for relative strong activity")
text("Let I = λx.x. The term I I reduces to I. Can a context tell them apart? The answer depends on which arguments we allow a diverging computation to leave behind. Two simple choices recover two familiar relations exactly.")
head("The observation")
text("Work with finite pure lambda terms up to renaming bound variables. Inputs may be open. A finite one-hole context can capture free names. Write →* for zero or more beta contractions anywhere, using capture-avoiding substitution.")
text("A term R is root-active if every reduct can reach a redex at the root. Relative strong activity with parameter X succeeds on P when P →* R A₁ … Aₖ for such an R and every argument belongs to X. Allow k = 0. Write M ≤ₓ N if success on M implies success on N in every context.")
text("Peng’s first-visit theorem identifies agreement in both directions with literal equality of the corresponding trees. We ask how much one fixed X can detect.")
head("Two criteria")
text("For closed A and B write pair(A,B) = λz.z A B. Let D contain every pair(B,B). Let E contain every pair(freeze(B),B), where freeze is the normal syntax code on page 2. In both sets B ranges over all closed terms.")
eq("(1)   M ≤<sub>D</sub> N &nbsp; iff &nbsp; M and N reduce to a common term.<br/>(2)   M ≤<sub>E</sub> N &nbsp; iff &nbsp; N →* M.")
text("Thus D detects exactly beta conversion. E detects mutual reduction when tested in both directions. Membership in either set is decidable by inspecting syntax. This gives no decision algorithm for reaching the set.")
text("Scott’s pair argument uses equality in a chosen theory to define an observable. Here D checks two pieces of syntax for literal equality. Reduction does the work of finding a common term. The context may depend on the inputs, while the set stays fixed.")
head("The cost of a fixed test")
text("Both sets are infinite. For any fixed finite list of exceptions, even all subsets of the normal forms plus those exceptions together miss a beta distinction. The same pair also agrees on the four other observations of TLCA 18. Page 3 gives the witnesses and proof.")
end("Background · "+link("https://tlca.di.unito.it/opltlca/problem18.pdf","TLCA Problem 18")+"   /   Xuyang Peng, "+link(peng,"First-Visit Trees")+" (2026), Theorem 1.1 and Corollary 2.3.<br/>"+link(upstream+"Capture.lean#L197-L199","Named-context theorem")+"    •    "+link(repo+"/tree/main/research/claims","Proof records and attribution")+"<br/>Pair argument · Scott (1984), reported by "+link("https://doi.org/10.1016/0022-0000%2892%2990040-P","Honsell and Ronchi Della Rocca (1992), Theorem 8")+".")

start(2,"A context that compares two terms")
text("Put Ω = (λx.x x)(λx.x x). Its only contraction returns Ω. In Ω A the outer application cannot contract and is never root-active. By Peng’s channel lemma, Ω A succeeds precisely when A reduces to a member of X.")
text("Close both inputs using the same prefix of binders over all their free names. Write M° and N° for them. This preserves and reflects reduction and having a common reduct. Each reduction stays inside the prefix. In each test below the prefix closes the hole, and the left component is fixed.")
head("Equal copies detect conversion")
eq("C[ ] = Ω pair(M°, [ ]°)")
text("C[M] succeeds for D. If C[N] succeeds, only the components of the pair can have changed, since its body has a variable head. Thus M° and N° have a common reduct. Remove their equal prefixes.")
text("Conversely, suppose P reaches a twin pair(B,B) and P →* Q. By confluence, Q and that pair reach a common term pair(U,V). Both components are reducts of B. By confluence again they reach some W. Hence Q reaches pair(W,W), with W still closed.")
text("So the ability to reach D persists through reduction. Peng’s saturation criterion makes relative success itself invariant. A common reduct of M and N remains common after plugging. This proves (1), and shows that D-tree equality gives agreement for every beta-invariant relative test. The converse takes D itself.")
head("A frozen copy detects a specific reduct")
text("On de Bruijn syntax, freeze keeps variable indices, recurses under lambdas and codes U V as λ.0 freeze(U) freeze(V). No indices shift. This encodes syntax, so the new binders need not preserve the original variable references. A closed input stays closed. Every code is normal. A lambda with an application body uniquely signals the application case, since no code starts with application. This proves injectivity by recursion.")
eq("C[ ] = Ω pair(freeze(M°), [ ]°)")
text("For E the left code cannot reduce. Success on N therefore requires N° →* M°. If N reduces to M, first reduce inside the context and then follow any success on M. This works for every X, proving (2). E-tree equality is precisely agreement for all X. In particular D equates I I with I, while E separates them.")
end("Lean · "+link(pin+"Universal.lean#L136","exactOrder")+"   /   "+link(pin+"Universal.lean#L158","allTrees")+"   /   "+link(pin+"Universal.lean#L165","twinStable")+"   /   "+link(pin+"Universal.lean#L182","twinOrder")+"   /   "+link(pin+"Universal.lean#L196","stableTrees")+"<br/>Peng · "+link(upstream+"Probes.lean","channel and saturation")+"   /   "+link(upstream+"Capture.lean","named_order")+"   /   "+link(upstream+"Stack.lean","wrap_eq"))

start(3,"Why finitely many exceptions fail")
text("Fix a bound n. Allow every parameter X whose nonnormal members have at most n syntax nodes, counting each variable, lambda and application once. There is no size bound on normal members. For i ≥ n put")
eq("Pᵢ = I under i vacuous lambdas,      Aᵢ = Ω Pᵢ,      Tᵢ = Ω Aᵢ.")
text("Both Aᵢ and Tᵢ are too large and contain redexes. Every contraction returns the same term. Different indices give different sizes, so distinct terms in this family have no common reduct. Peng’s Example 4.4 gives their agreement for weak head, top, strong and head activity, since their outer arguments are closed.")
head("How to follow a copy through a context")
text("Relate identical variables, build matching applications and abstractions, and allow any Tᵢ to match any Tⱼ with i,j ≥ n. Call the last case a mark. The relation is symmetric and putting the two inputs in a common context produces related terms.")
text("A simultaneous substitution by related terms preserves the relation by induction. Under a binder lift both substitutions. Marks are closed, so renaming and substitution leave them alone. A contraction at a mark or inside it changes nothing. At any other redex both sides have the same application and lambda constructors, since a mark is neither a lambda nor a root redex. Substitute related arguments in related bodies. This accounts for both duplication and erasure.")
text("Thus either side can match any finite reduction of the other. Root activity transfers too. Match an arbitrary reduct back to the root-active side, continue to a root redex, then match that reduction forward. A root redex still matches a root redex.")
head("How to follow a successful observation")
text("A term in X cannot contain a mark. It is either normal or too small. Hence it matches only itself. Now induct on a successful active form. Its root-active base transfers as above. When an X-argument is appended, the application must match component by component. The only alternative is a mark at the whole application, which would put Aᵢ in X. That is impossible.")
text("Match the reduction to this active form and use symmetry. For a finite exception list choose n bounding all its sizes. All Tᵢ with i ≥ n agree for every allowed X. So one class of indistinguishable terms contains infinitely many beta conversion classes. The order matters. After choosing Tₙ and Tₙ₊₁, the singleton {Aₙ} separates them immediately.")
end("Lean · "+link(pin+"Finite.lean","Mark.step, Mark.root and Mark.active")+"   /   "+link(pin+"Finite.lean#L183","tailEq")+"   /   "+link(pin+"Finite.lean#L190","distinct")+"   /   "+link(pin+"Finite.lean#L196","obstruction")+"   /   "+link(pin+"Finite.lean#L205","exceptions")+"<br/>Related control · "+link(pin+"Universal.lean#L239","normal targets alone")+"   /   Peng · "+link(upstream+"Examples.lean","same_four")+"   /   "+link(repo+"/tree/main/results","Verification receipts"))
pdf.save()
