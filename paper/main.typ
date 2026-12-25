#import "layout.typ": *
#import "environments.typ": *

#import "@preview/commute:0.3.0": node, arr, commutative-diagram

#show: trivial.init
#show: template.with(
  title: "BEEP: IOPPs from List Decoding with Better Elimination of Pretenders",
  authors: (
    (
      name: "Remco Bloemen",
      affiliation: "World Foundation",
      email: "remco@world.org",
    ),
    (
      name: "Albert Garreta",
      affiliation: [World Foundation#footnote[The second author was affiliated with Nethermind Research during part of the preparation of this work.]],
      email: "albert@world.org"
    ),
  ),
  date: "November 2026"
)
#show: theorems-per-section

// Link color
#let linkcolor = rgb("#1c8699")
#show link: set text(fill: linkcolor)
#show ref:  set text(fill: linkcolor)
#show cite: set text(fill: linkcolor)
#set enum(indent: 0pt)

// Define functions:
#let submission-mode = true

#let secretsection(body) = if submission-mode {} else {body}

#let show-comments = if submission-mode {false} else {true}
#let comment(author, color) = body => if show-comments {
  text(fill: color)[*\[#author:* #body*\]*]
}


#let albert = comment("Albert", purple)
#let albert-postponable = comment("Albert (postponable)", gray)
#let remco  = comment("Remco", blue)
#let todo   = comment("TODO", orange)
#let claude = comment("Claude", rgb("#00796b"))   // replies of Claude (AI) to the comments of Albert, added on request from 2026-12-10; shown only with the comments, like them



#let vb(x) = $upright(bold(#x))$
#let Enc = $sans("Enc")$
#let Pack = $sans("Pack")$
#let bits = $sans("bits")$
#let codedim = $ell$
#let blockclength = $n$
#let numsamples = $m$
#let numconstraints = $J$   // the number of linear constraints of an instance of the relation of the section on the BEEP IOR; to change the letter, change it here
#let evalmap = $phi$
#let interleavedcode(k) = $cal(C)^(equiv #k)$
#let ctt = $sans("ctt")$   // a constraint (z, v_1, v_2, b_1, b_2, h) of Definition 3.2
#let langle = $⟨$
#let rangle = $⟩$
#let MLE(x) = $sans("MLE")[#x]$
#let hamming = $Delta$

#let prover = $sans("P")$
#let verifier = $sans("V")$
#let Relation = $cal(R)$
#let inp = $bb(x)$
#let oracle = $bb(y)$
#let wit = $bb(w)$
#let provermsg = $m$
#let verifiermsg = $rho$
#let kstate = $sans("State")$
#let tr = $sans("tr")$
#let kswit = $vb(w)$
#let knowledgeerror = $kappa$
#let rbrextractor = $sans("Ext")$

#let check = $sans("check")$
#let fold = $sans("fold")$
#let batch = $sans("batch")$

#let expdata = json("tables/tables128.json")
#let num(key) = if key in expdata.numbers { eval(expdata.numbers.at(key), mode: "markup") } else { highlight[pending] }
#let exprows(name) = {
  let rows = expdata.tables.at(name, default: ())
  if rows.len() == 0 { (table.cell(colspan: 2, highlight[pending]),) } else {
    rows.map(r => r.map(c => eval(c, mode: "markup"))).flatten()
  }
}
#let exptable(columns, header, name, size: 7.5pt) = text(size: size, table(
  columns: columns, stroke: none, align: center + horizon, inset: (x: 3.5pt, top: 0.7pt, bottom: 1.5pt),
  table.hline(stroke: 0.6pt), ..header, table.hline(stroke: 0.4pt), ..exprows(name), table.hline(stroke: 0.6pt),
))

// The numbers of @tab:fold_numbers and of its section. scripts/fold_numbers.py writes them; they are not typed by hand.
#let folddata = json("tables/fold_numbers.json")
#let foldnum(key) = if key in folddata.numbers { eval(folddata.numbers.at(key), mode: "markup") } else { highlight[pending] }
#let foldcells(name, part: "a") = folddata.tables.at(part).at(name).map(c => eval(c, mode: "markup"))   // one row of the table up to the Johnson bound (part "a"), or of the one near capacity (part "b")

// Abstract
#abstract[

  We present an improved soundness analysis of the DEEP technique for linear codes @deep (after a minor modification), which, unlike its predecessor, results in negligible error bounds for   parameters typically used in practice.
  The modification consists simply in performing $m$ DEEP samples, instead of one. The resulting  DEEP sampling error decreases exponentially with $m$.   The subsequent folding error is of $(delta dot n +1)\/|FF|$, for $delta$ a proximity parameter and $n$ the code length. For codes and proximity regimes with polynomial list sizes,   $m=2$--$5$ makes the DEEP sampling error tiny. Additionally, one can also work in proximity regimes close to capacity, with large list sizes, by taking $m$ sufficiently large. 

  We  construct an IOPP  with this technique, similar to other modern IOPPs such as WHIR, Ligerito, Basefold, etc. @whir @ligerito@basefold. As a result, we obtain code-based IOPPs that only require list decodability of the underlying codes, instead of Mutual Correlated Agreement (MCA), with smaller soundness errors than their counterparts. 

  Since it does not rely on MCA for its soundness, this improved DEEP technique allows to use #emph[arbitrary linear codes] in IOPPs with $delta$ up to the Johnson bound. Additionally, this opens the door to using  codes (e.g. perhaps Reed-Solomon codes) with $delta$ beyond the Johnson bound, assuming the code is $delta$-list decodable, even if it does not have the $delta$-MCA property.  BEEP can even work with codes with exponential list decoding sizes $L$, e.g. $L=2^{1000}$ is practically feasible.

  Finally, we also provide an #emph[affine] version of our improved DEEP analysis, where the folding challenges are affine polynomials instead of field elements, following @polygero@CWYZ26. We provide a simple proof showing that, after the DEEP samples are done, the folding error with affine folding challenges is $2\/|FF|$,  which is smaller than the affine-MCA error  from @CWYZ26.
]

// Table of contents
#show outline.entry: set text(fill: linkcolor)
#outline(depth: 3)

// Rest of paper



= Introduction



 Many efficient proof systems have, at their core, a  protocol for testing proximity to linear codes @whir@zook, called IOPP (or PCS). The soundness of modern such IOPPs relies on the underlying codes satisfying the so-called #emph[$delta$-Mutual Correlated Agreement (MCA) property] @whir, usually for a proximity parameter $delta$ as large as possible. It is relatively intricate to prove that a code has  MCA for  parameters $delta$ and error bounds suitable for practical purposes.

  Prior to @BCIKS20@whir, before good enough MCA results were known to hold, @deep proposed a technique called DEEP  (Domain Extending for Eliminating Pretenders), by which FRI @fri (the seminal  IOPP) achieved soundness without needing  MCA (or the weaker plain Correlated Agreement (CA) @BCIKS20) to hold. Instead, @deep only asked for the underlying code  to have good #emph[list decodability]  bounds.   Arguably, list decodability is
   a property of codes that is easier to establish than MCA, and for which, in some sense, more and more attractive bounds are known to hold (see below). However, as we will see, the IOPP from @deep proves an error bound that is
    too large for practical applications.






 #paragraph[List decodability and MCA.] A code $cal(C)$ with blocklength $blockclength$ and dimension $codedim$ is  #emph[$(delta, L)$-list decodable] if for any word $u in FF^blockclength$ there are at most $L$ codewords from $cal(C)$ at relative Hamming distance $≤ delta$ from $u$. The code $cal(C)$  satisfies #emph[$delta$-MCA] if, for any two words $u_1, u_2 in FF^blockclength$, for almost all $alpha in FF$, if $u_1+ alpha dot u_2$ agrees with a codeword $c$ from $cal(C)$ on a _large_ set $S$ (concretely $|S|≥ (1-delta) dot blockclength$), then both $u_1$ and $u_2$ agree as well with codewords from $cal(C)$ on $S$.



It is known that all codes are $(delta, L)$-list decodable for $delta$ approaching the #emph[Johnson bound]. Precisely, for $delta = 1-sqrt(1 - hamming(cal(C))) - eta$, where $hamming(cal(C))$ is the relative minimum distance of $cal(C)$ and $eta >0$ is small, any linear code $cal(C)$ is $(delta, L)$-list decodable with $L = 1\/(2dot eta dot sqrt(1 - hamming(cal(C))))$ @Joh62 (see e.g. @deep[Theorem 20]). On the other hand,  linear codes in general are only known to have MCA up to the so-called 1.5 Johnson bound $1-(1-hamming(cal(C)))^(1\/3)$ @GKL24 @Zei26 @BCGM25, and this is known to be a tight bound @KTZ26 (see also @Man26 and @deep[Lemma 22]). In contrast, Reed-Solomon (RS) codes achieve MCA up to the Johnson bound @BCIKS20 @Hab25 @BCHKS25. For MCA, all errors we are aware of depend linearly on $blockclength dot sans("poly")(eta^(-1))$, where $eta$ is the additive distance to the exact Johnson bound. This is acceptable for practical purposes, but can sometimes become the "bottleneck error" (the largest error) in a proof system,  and in some occassions it forces to either use larger fields, more grinding, or a smaller proximity parameter $delta$ than one would hope for. Indeed, some deployed proof systems set $delta$ up to the Unique Decoding Radius (smaller than Johnson's), for which smaller error bounds are known. As we discuss later, recently @polygero@CWYZ26 proposed using low degree polynomials as folding challenges, so as to reduce the MCA error.

It was shown recently that in fields of large characteristic and for adequate parameters, RS codes attain  MCA  above the Johnson  bound  @DKT26 @Jer26. In fact, the problem of whether RS codes achieve MCA (and list decodability) above Johnson bound, potentially all the way up to capacity, has recently received a great amount of attention and has undergone rapid development due to its practical and theoretical relevance, see the Proximity Prize @proximityprize (and #link("https://better.codes")[better.codes]), the survey @ABF26, and for example @CS25 @DG25 @BCHKS25 @GG25 @BCPZZ26 @Jer26 @Gab26 @DKT26 @DKTZ26 @Jo26.




// There are examples of codes having good list decodability bounds, but not good MCA bounds, see  @Man26[Theorem 3], @KTZ26,  @deep[Lemma 22]. Conversely, @Man26[Theorem 4] provides examples of codes with good MCA bounds but superpolynomially large lists #albert-postponable[wow check this].


// As we mentioned, modern code-based IOPPs rely on the MCA (or the weaker CA#footnote[The notion of MCA was introduced relatively recently in @whir. Before that, researchers and practitioners used the weaker notion of Correlated Agreement (CA).] property @BCIKS20) of their underlying codes in order to achieve soundness.

#paragraph[The DEEP technique.] We explain the DEEP technique briefly. We focus on Reed-Solomon codes because they allow concretizing some otherwise slightly abstract concepts (namely, that of #emph[zero evader]). We note that the DEEP technique also applies to arbitrary linear codes, and so does our work. For the sake of intuition, we describe the DEEP approach as  an interactive protocol between a prover and a verifier, even though the actual relevant results establish a property of the code $cal(C)$, independently of any protocol built around it.



Similarly as above, the DEEP technique also analyses the number of elements $alpha in FF$ for which, given $u_1, u_2 in FF^blockclength$, the #emph[folded word] $u_1 + alpha dot u_2 in FF^blockclength$ agrees with a codeword $c in cal(C)$ on a large set $S$, while $u_1, u_2$ do not. The element $alpha in FF$ is called a #emph[folding challenge], and in practice it is sent by a verifier. We say $alpha$ is _MCA-bad_ if the previous scenario holds (i.e. $u_1+ alpha dot u_2$ agrees on a large set $S$ but $u_1, u_2$ not), and in this case we call $c$ an #emph[$alpha$-pretender].

In the DEEP approach @deep, before $alpha$ is sampled, the verifier sends a so-called   #emph[DEEP sample point] $z in FF$. The  prover then replies with $b_1, b_2 in FF$, which are supposedly the evaluations at $z$ of codewords $c_1, c_2$ (which we think of as polynomials) that are $delta$-close to $u_1, u_2$, respectively.  The verifier then responds with the folding challenge $alpha$, and the  prover and verifier add the constraint (to be proved in further steps of the protocol) that a codeword  $c$ close to the folded word $u_1 + alpha dot u_2$ satisfies $c(z) = b_1 + alpha dot b_2$, where $c(z)$ is the evaluation of $c$ at $z$.  The  hope is that the number of $alpha$-pretenders $c$ such that $c(z) = b_1 + alpha dot b_2$ is much lower and easier to bound than the number of raw $alpha$-pretenders.

Recapping, one can show (see our Section @s:BEEP_fold or @deep) that in a typical IOPP including this DEEP sampling step,   (round-by-round) knowledge soundness follows from the following property: for most $z in FF$, for any prover answer $b_1, b_2 in FF$, there are negligibly many $alpha in FF$  such that: 1) $alpha$ is MCA-bad; and 2) there is an $alpha$-pretender $c in cal(C)$ that, evaluated at $z$, equals $b_1 + alpha dot b_2$.  In @deep and in the present work, such a bound on these $alpha$'s is obtained by  using only the list decodability of $cal(C)$, and not its MCA or CA (which may in any case not hold).

We are not aware of any other results of this kind, even though plenty of prior work uses evaluations at random points (called #emph[Out Of Domain (OOD)] samples) to pin  words to a single close codeword. Even so, these works rely on CA or MCA to obtain soundness of their folding step, and use this pinning phenomena to obtain soundness not of the folding step  but of other protocol steps, e.g. code-switching in @whir, see  @stir@whir@BCFW25@zook@deepfold etc.

// #remark[DEEP evaluations and OOD evaluations][
  // Above, we deliberately distinguished between DEEP sampling and OOD sampling. As we mentioned, we understand the latter as the technique by which a word is pinned to a single close codeword by means of evaluating the word at a random point. By DEEP sampling we refer to a technique by which evaluations of the two halves $u_1, u_2$ of a word $u$ are used to obtain an MCA-like property when folding these two halves.
// ]<r:deep_ood>


To the best of our understanding, the reason the above DEEP approach  is not used in practice  is because the soundness error bound $epsilon_(sans("DEEP"))$  obtained in @deep is too large for practical parameters. Concretely, @deep[Theorem 3] shows the following. Let $0<epsilon<1/3$ be a tunable parameter. Assume that $u_1, u_2$ do not agree with two codewords of $cal(C)$ on a common set of size $(1-delta-epsilon) dot blockclength$. Then the probability, over both $z$ and $alpha$, that some codeword $c$ at relative distance less than $delta$ from $u_1 + alpha dot u_2$ satisfies $c(z) = b_1 + alpha dot b_2$, is less than
$
epsilon_(sans("DEEP"))= max(2 dot L dot lr(( (codedim)/(|FF|) + epsilon  ))^(1/3), (4)/(epsilon^2 dot |FF|))
$<e:original_deep_error>
where   $L$ is the list size of the underlying code $cal(C)$ at radius $delta$. One can see that, for typical $codedim$ and $L$, and targeting $epsilon_(sans("DEEP")) ≤ 2^(-128)$, one needs $|FF|$ to be  above $2^900$, which for practical purposes is far from the standard $128$-$256$ bit fields. Indeed, from $4\/(epsilon^2 dot |FF|) ≤ 2^(-128)$ we obtain $|FF| ≥ 2^130\/epsilon^2$, and then, taking cubes, we additionally need $epsilon + codedim\/|FF| ≤ 2^(-384)/(8 dot L^3)$, which yield in particular that $epsilon ≤ 2^(-387)/(L^3)$ and so $|FF| ≥ 2^130\/epsilon^2 ≥ 2^(904) dot L^6$.

In @r:original_deep_multiple_samples we discuss why increasing the number of samples and making a naive adaptation of the original DEEP proof @deep[Theorem 3] still yields essentially the same impractical error (still requiring $|FF| ≥ 2^(904) dot L^6$).


#paragraph[MCA.] On the other hand, as we mentioned, today we have practical MCA results for Reed-Solomon codes up to the Johnson bound, and for any linear code up to the 1.5 Johnson bound.

Recently, the error bound of @BCHKS25[Theorem 4.6] for RS codes was improved in @DKT26[Theorem 4.4]. In @DKT26 it is shown that, for an RS code of rate $rho$, any $eta > 0$ and $delta <= 1 - sqrt(rho_-) - eta$, where $rho_- := rho - 1\/blockclength$, the fraction of MCA-bad elements $alpha in FF$ is less than
$
epsilon'_(sans("RS-MCA")) := 1/(|FF|) dot (8 dot (r_- + 1\/2)^3)/(3 dot rho_-) dot blockclength,
$<e:mca_error>
where $r_- := max(ceil(sqrt(rho_-)\/(2 dot eta)), 3)$. For practical rates (ranging from, say $1\/2$ to $1\/64$) and a small $eta$ (say $eta$ between $0.01$ and $0.001$) this is roughly $codedim\/(3 dot sqrt(rho) dot eta^3 dot |FF|)$.

Equipped with these bounds, practitioners and researchers turned away from DEEP sampling, using @BCIKS20@BCHKS25@DKT26  to directly bound the number or raw MCA-bad elements.


#paragraph[Mixing in linear claims with the folding step.] Before folding two words $u_1, u_2 in FF^n$, it is customary nowadays to have linear constraints  of the form, say 
$
langle vb(f)_1, vb(v)_1rangle = m_1, quad quad langle vb(f)_2, vb(v)_2 rangle = mu_2
$ <e:intro_linear>
where $vb(f)_1, vb(f)_2 in FF^codedim$ are two messages such that $Enc_cal(C)(vb(f)_i)$ is close to $u_i$. In this case, at the folding step, one also #emph[folds the constraint @e:intro_linear]. To do so, after the verifier sends $z in FF$ and prior to sending $alpha$, the prover replies with the DEEP evaluations $b_1, b_2$, together with the  degree $≤2$ polynomial 
$
  h(X) = langle vb(f)_1 + X dot vb(f)_2, vb(v)_1 +  X dot vb(v)_2  rangle in FF^(<3)[X].
$<e:intro_poly_sumcheck>
Then the claim @e:intro_linear is replaced by
$
  langle vb(f), vb(v)_1 + alpha dot vb(v)_2 rangle = h(alpha),
$
for $vb(f) in FF^codedim$ such that $Enc_(cal(C))(vb(f))$ is close to $u_1 + alpha dot u_2$. The verifier checks that the constant and leading coefficients of $h(X)$ are $mu_1$ and $mu_2$, respectively. #footnote[It is more customary for the linear constraint to be $langle vb(f)_1, vb(v)_1 rangle + langle vb(f)_2, vb(v)_2 rangle = mu$ rather tha two separate constraints. Then the verifier may check that the sum of the constant and the leading coefficients of $h$ is $mu$.] 

Accordingly, in this setting we should aim to bound the number of  elements $alpha in FF$ for which there is an $alpha$-pretender $c in cal(C)$ such that $c(z)=b_1+alpha dot b_2$, and $langle c, vb(v)_1 + alpha dot vb(v)_2 rangle = h(alpha)$.

However, note that, besides bounding those $alpha$, we also need to bound the number of  $alpha in FF$ for which there is 
$c in cal(C)$ such that $u_1 + alpha dot u_2$ agrees with $c in cal(C)$ on  $S$  with $|S|≥ (1-delta) dot n$, with $c(z)= b_1 + alpha dot b_2$, and there is a pair of codewords $(c_1, c_2) in cal(C)^2$ agreeing with $(u_1, u_2)$ on $S$ (so in particular $c$ is not an $alpha$-pretender), but  $langle vb(c)_1, vb(v)_1 rangle + langle vb(c)_2, vb(v)_2rangle != mu$ while $langle c, vb(v)_1 + alpha dot vb(v)_2rangle = h(alpha)$, where $vb(c)_i in FF^codedim$ are the messages behind $c_i$ ($i=1,2$), i.e. $Enc_cal(C)(vb(c_i))=c_i in FF^n$. Indeed, if the verifier were to send such an $alpha$, a malicious prover could falsely pass its initial claim.

== Contributions<s:contributions>

We describe the main results of this work.

=== Better Elimination of Pretenders (BEEP), an improvement to DEEP.
We provide a new soundness analysis of the DEEP technique after modifying the technique slightly. Precisely, the modification consists simply in making $numsamples$ DEEP sample evaluations, rather than only $1$, for a tunable parameter $numsamples$, or, even, using an abstract zero evader (see next).

We state our main result next, but before we generalize the notion of "an evaluation of a codeword" to arbitrary linear codes $cal(C)$, and not to just RS codes. Throughout, $FF$ is an arbitrary field and $cal(C)$ a code of blocklength $blockclength$ and dimension $codedim$.


#remark[General linear codes and zero evaders][
  For a non-RS code $cal(C)$, we generalize the notion of "evaluation of a codeword $c in cal(C)$ at a point $z$". A #emph[zero evader] is a family of linear maps $evalmap_z:FF^codedim -> FF^numsamples$, indexed by $z$ in some set $cal(Z)$.  Its error is $max_(vb(w) in FF^codedim, thin vb(w) != 0)Pr_(z in cal(Z))[evalmap_z (vb(w))=vb(0)]$. We refer to  $z in cal(Z)$ as a #emph[DEEP sample point]. We extend $evalmap_z$ to codewords $c =  Enc_cal(C)(vb(w)) in cal(C)$ by letting $evalmap_z (c) = evalmap_z (vb(w))$, and this is what we call the evaluation of $c$ at $z$.

  For example, if $cal(C)$ is an RS code of dimension $codedim$, we may take $cal(Z)=FF^numsamples$ and $evalmap_(vb(z))(c)$  the vector of evaluations of the polynomial corresponding to $c$, at the points from $vb(z)$. Its error is $(codedim\/|FF|)^numsamples$. For general linear codes, MLE or univariate evaluation of the message corresponding to $c in cal(C)$ lead to similar  evader errors, see Section @s:zero_evaders.
]

We now state our main result. Given a codeword $c = Enc_cal(C)(vb(c))$ and a vector $vb(v) in FF^codedim$, we write $langle c, vb(v) rangle := langle vb(c), vb(v) rangle$. Our result allows for an  agreement loss of $s≥0$ points, meaning that if a folded word $u_1 + alpha dot u_2$ agrees with $cal(C)$ on a set $S$ with $|S|≥ (1-delta) dot n$ then we wish to guarantee that $u_1, u_2$ agree with $cal(C)$ on a subset of $S$ with at least $|S| -s$ elements. Losing a few positions of agreement is a known technique, used for MCA in @polygero@CWYZ26@Zei26, and for DEEP sampling in the concurrent work @revisited. The reader may assume $s = 0$ on a first reading.


#theorem[@t:main_thm, informal][
  Let $cal(C)$ be a linear code of blocklength $blockclength$, dimension $codedim$, and relative minimum distance $hamming(cal(C))$. Let $u_1, u_2 in FF^blockclength$ be two words,  let $delta in (0, Delta(cal(C)))$ be a proximity parameter and let $L$ be such that $cal(C)$ is $(delta, L)$-list decodable.
  Let $(evalmap_z)_(z in cal(Z))$ be a zero evader with error $epsilon_(sans("evader"))$, and let $s ≥ 0$ be an integer (the agreement loss).
  
 Let $z in cal(Z)$ be a DEEP sample point. Let  $vb(v)_1, vb(v)_2 in FF^codedim$ (as in the linear constraint @e:intro_linear), $vb(b)_1, vb(b)_2 in FF^numsamples$  (supposedly  evaluations under $evalmap_z$ of codewords close to $u_1,u_2$), and let $h(X) in FF^(<3)[X] $  be a quadratic polynomial (supposedly the  polynomial from @e:intro_poly_sumcheck, i.e. $h(X) = langle vb(f)_1 + X dot vb(f)_2, vb(v)_1 +  X dot vb(v)_2rangle$). Define $A_(z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h) subset FF$  as the set of all folding challenges $alpha in FF$ for which there exist a codeword $c in cal(C)$ and a set $S subset [blockclength]$ with $|S| ≥ (1-delta) dot blockclength$ such that:
  1. $c$ agrees with $u_1 + alpha dot u_2$ on $S$;
  2. $evalmap_z (c) = vb(b)_1 + alpha dot vb(b)_2$ and $langle c, vb(v)_1 + alpha dot vb(v)_2 rangle = h(alpha)$; and
  3. there are no codewords $c_1, c_2 in cal(C)$ with $evalmap_z (c_1) = vb(b)_1$, $evalmap_z (c_2) = vb(b)_2$ and $h(X) = langle c_1 + X dot c_2, vb(v)_1 + X dot vb(v)_2 rangle$, such that $u_1$ and $u_2$ agree with $c_1$ and $c_2$, respectively, on a common subset of $S$ with at least $|S| - s$ elements.
  Then
  $
    Pr_(z in cal(Z))[ lr(( max_(vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h) lr(|A_(z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)|))) > epsilon_(sans("BEEP"),2) dot |FF| ] ≤  epsilon_(sans("BEEP"),1),
  $
  where
  $
     epsilon_(sans("BEEP"),1)= (M dot L)^3/(delta dot blockclength \/ (s+1) +1)^2 dot epsilon_(sans("evader")), quad quad quad epsilon_(sans("BEEP"),2) := (ceil(delta dot blockclength \/ (s+1)) +1)/(|FF|),

  $
  and $M = |FF|$. Moreover, if $cal(C)$ has $delta$-MCA error $epsilon_(sans("MCA"))$ and $delta + s\/blockclength < hamming(cal(C))$, then the same holds with $M = epsilon_(sans("MCA")) dot |FF|$, and with $epsilon_(sans("BEEP"),2) + 2 dot L_(equiv 2)\/|FF|$ in place of $epsilon_(sans("BEEP"),2)$. Here $L_(equiv 2)$ is such that the $2$-wise interleaved code $interleavedcode(2)$ is $(delta + s\/blockclength, L_(equiv 2))$-list decodable (cf. Section @s:linear_codes).
]<t:main_thm_informal>
When $cal(C)$ is a RS code of dimension $codedim$ we have, for some $m≥1$,
$
cal(Z) = FF^numsamples, quad quad epsilon_(sans("evader")) = lr(((codedim)/(|FF|) ))^numsamples.
$


@t:main_thm also allows other ways of folding, e.g. with the weights $(1-alpha, alpha)$ so that the folded word is $(1-alpha) dot u_1 + alpha dot u_2$ instead of $u_1 + alpha dot u_2$. The errors are the same.

In @tab:mca_comparison we compare the errors $epsilon_(sans("BEEP"),1), epsilon_(sans("BEEP"),2)$ (without agreement loss, i.e. with $s = 0$) with known MCA errors. We also include the affine version of our result (@t:affine_main_0), which we discuss later.




The statement of @t:main_thm_informal is tailored for obtaining round-by-round knowledge soundness when using DEEP sampling in an IOPP. The analogue of our statement in the formulation of @deep would be that, for any $vb(v)_1, vb(v)_2 in FF^codedim$,  $vb(b)_1, vb(b)_2 in FF^numsamples$ and $h in FF^(<3)[X]$,
$
  Pr_(vb(z) in FF^numsamples, alpha in FF)[ alpha in A_(vb(z), vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h) ] ≤ epsilon_(sans("BEEP"),1) + epsilon_(sans("BEEP"),2).
$
The way @t:main_thm_informal would be used inside an IOPP is as follows: the result states that for at least a $1-epsilon_(sans("BEEP"),1)$ fraction of DEEP samples $z in cal(Z)$ sent by the verifier, the following occurs: for any prover answer $vb(b)_1, vb(b)_2$, $h$ (and any $vb(v)_1, vb(v)_2$), there is at most an $epsilon_(sans("BEEP"),2)$ fraction of folding challenges $alpha in FF$ in the set $A_(z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$. The reader may find apparent that $epsilon_(sans("BEEP"),1)$ would then be the  round-by-round knowledge soundness error of the DEEP sampling round of the IOPP, and that $epsilon_(sans("BEEP"),2)$ would be  the error of the folding round. See @s:IOPP_intro and @s:BEEP_fold for more details.

#[
#show figure.caption: set align(left)
#figure(
  {
    set text(size: 11pt, hyphenate: false)
    set par(justify: false)
    // a result: its name, and its source on the line below, indented
    let res(name, source) = stack(spacing: 0.65em, name, pad(left: 1em, source))
    let thickrule = table.hline(stroke: 0.8pt)
    let thinrule = table.hline(stroke: 0.5pt)
    let listdecone = [any $delta in (0, hamming(cal(C)^+))$ at which $cal(C)^+$  is $(delta, L)$-list decodable#footnote[$cal(C)^+$ is  $cal(C)$ with the dimension increased by one, cf. @s:affine.]]
    let listdectwo = [any $delta in (0, hamming(cal(C)))$ at which $cal(C)$  is $(delta, L)$-list decodable]
    stack(spacing: 0.6em,
    table(
      columns: (auto, auto, 1fr, auto, auto),
      stroke: none,
      align: left + horizon,
      // no outer padding, so the text lines up with the caption (like @{} in LaTeX)
      inset: (x, y) => (left: if x == 0 { 0pt } else { 5pt }, right: if x == 4 { 0pt } else { 5pt }, y: 6pt),
      thickrule,
      [Result], [Code], [Range of $delta$],
      [Folding error \ (MCA, or $epsilon_(sans("BEEP"),2)$)],
      [DEEP error \ ($epsilon_(sans("BEEP"),1)$)],
      thinrule,
      // prior work
      res[MCA][@DKT26[Thm 4.4]], [RS],
      [$delta <= 1 - sqrt(rho_-) - eta$],
      [$approx display(codedim/(3 sqrt(rho) thin eta^3 thin |FF|))$, see @e:mca_error],
      [---],
      res[MCA, affine fold][@CWYZ26[Thm 1.1]], [RS],
      [$delta <= 1 - sqrt(rho) - eta$, \ if $blockclength eta^2 >= 4\/rho$],
      [$display(4/(eta thin |FF|) + (2^(14) blockclength^2)/(rho^3 eta^(10) thin |FF|^2))$],
      [---],
      res[Khatam#footnote[@Zei26 loses $gamma dot blockclength$ positions of agreement. Without the loss ($gamma approx 1\/blockclength$), the error is about $3 dot blockclength\/(eta dot |FF|)$.]][@Zei26[Thm 3]], [linear],
      [$delta < 1 - root(3, 1 - hamming(cal(C)) + eta) - gamma$],
      [$display(3/(eta thin gamma thin |FF|))$],
      [---],
      thinrule,
      // this work
      table.cell(rowspan: 2, res[BEEP][This work, @t:main_thm_informal[Thm]]), [linear],
      [$delta <= 1 - sqrt(1 - hamming(cal(C))) - eta$],
      table.cell(rowspan: 2, $display((delta blockclength + 1)/(|FF|))$),
      table.cell(rowspan: 2)[$display(((M L)^3 thin epsilon_(sans("evader")))/((delta blockclength + 1)^2))$ \ #box(text(size: 8.5pt)[(e.g. $epsilon_(sans("evader")) = (codedim\/|FF|)^numsamples$)])],
      [linear], listdectwo,
      res[BEEP, affine fold][This work, @t:affine_main_0[Thm]], [RS],
      listdecone,
      [$display(2/(|FF|))$],
      [$display(((|FF| L)^3 (codedim + 1)^numsamples)/(3 |FF|^numsamples))$],
      thickrule,
    ),
    )
  },
  //placement: auto,
  caption: [
    Comparison of known MCA error bounds with the errors from @t:main_thm_informal (with $s = 0$) and its affine version @t:affine_main_0 (discussed below).  $blockclength$ is the code length and $codedim$ its dimension.
    The error $epsilon_(sans("BEEP"),1)$ can always be made arbitrarily small by taking a zero evader with $epsilon_(sans("evader"))$ small. For example, when the evader consists in evaluating on $numsamples$ points the polynomial whose coefficients are given by the message entries,  then $epsilon_(sans("evader")) = (codedim/(|FF|))^numsamples$, cf. Section @s:zero_evaders. See @tab:fold_capacity for concrete examples.
    $M$ is either $|FF|$ or $epsilon_(sans("MCA")) dot |FF|$, for a $delta$-MCA error $epsilon_(sans("MCA"))$ of the code (in this case the folding error has the additional term $2 dot L_(equiv 2)\/|FF|$ of @t:main_thm_informal). In practice $m$ is $4$--$5$ when $M=|FF|$, and $2$ when $epsilon_(sans("MCA"))$ is the error of @DKT26[Thm 4.4] (see @tab:fold_numbers for an example).  In the last row we need $|FF| ≥ (delta dot blockclength +2)^2$.
  ]
) <tab:mca_comparison>
]


=== BEEP-IOR: folding of constrained interleaved codes with BEEP<s:IOPP_intro>
 We construct an IOPP for constrained codes (see below) whose soundness does not require the underlying codes to have the CA or MCA properties. It is enough for the codes to be $(delta, L)$-list decodable, for $L$ not too large. This applies to  any linear code when $delta$ is below the Johnson bound, where $L$ is polynomial (and concretely small). Potentially one can go take $delta$ beyond the Johnson bound, even if $L$ is then exponential, as long as $L$ is not stratospheric. For example, in @tab:intro_numbers and Section @s:BEEP_numbers, we instatiate our IOPP with $L=2^(1000)$ at no significant overhead. 

 Our IOPP is very similar to known modern IOPPs, e.g. Basefold @basefold, WHIR @whir, Ligerito @ligerito,  ZOOK @zook (without zero-knowledge), etc. We outline the main differences later in this section. 
 
 
 As we mentioned, our IOPP applies allows to prove the relation of #emph[constrained codes]. This is defined as follows. Let $hat(cal(C)) subset FF^(hat(n))$ be a linear code of length $hat(n)$ and dimension $hat(ell)$. Then define 
   $ cal(R)_(hat(cal(C))) := lr({
    lr(( cases(delim: #none,
      bb(x) = (numconstraints, (mu_i, vb(v)_i)_(i in [numconstraints])) \,,
      bb(y) = f in FF^(hat(blockclength))\,,
      bb(w) = vb(f) in FF^(hat(codedim)),
    ) ))
    mid(|)
    cases(delim: #none,
      f = Enc_(hat(cal(C)))(vb(f)) \,,
      lr(⟨vb(f), vb(v)_i ⟩) = mu_i "for all" i in [numconstraints],\
      J in NN\,  vb(v)_i in FF^(hat(codedim))\, mu_i in FF
    )
  }) . $
  In words,  $cal(R)_(hat(cal(C))) $ consists of triples $(inp, oracle, wit)$ where $wit$ is a message for the code $hat(cal(C))$ satisfying $J$ linear constraints (specified in $inp$), and $oracle$ is an encoding under $hat(cal(C))$ of $wit$.The verifier will be given oracle access to $oracle$, while $inp$ is and $wit$ is a private witness.

 Our IOPP proves $ cal(R)_(hat(cal(C)))$.
 At its core is  an Interactive Oracle Reduction (IOR) (@c:BEEP), denoted $Pi$, that reduces  $cal(R)_(hat(cal(C)))$ to  $cal(R)_(cal(C))$ where $cal(C)$ is a code of length $n$, and dimension $ell$ so that $hat(ell) = k dot ell$ for some power of two $k$. We call $Pi$ the #emph[BEEP IOR].

With such an IOR, one can compose $Pi$ with itself iteratively, for a suitable sequence of codes, unitl instances become small enough that the verifier can check them by fully by itself. This yields the IOPP for $cal(R)_(hat(cal(C)))$.



We now provide an overview of the IOR $Pi$. We begin with the case that $hat(cal(C))=interleavedcode(k)$, i.e.  $hat(cal(C))$ is the $k$-wise interleaving of $cal(C)$ (see Section @s:linear_codes).  Let $r := log k$. For $j in {0, dots, r}$ we let
$
cal(C)_j := interleavedcode(k\/2^j), quad quad codedim_j := (k\/2^j) dot codedim, quad quad n_j := (k\/2^j) dot n
$
so that $cal(C)_j$ has dimension $codedim_j$, and $cal(C)_(j-1) = cal(C)_j^(equiv 2)$ for $j ≥ 1$. Given a vector $vb(g) in FF^(codedim_(j-1))$, we write $vb(g)_(1*), vb(g)_(2*) in FF^(codedim_j)$ for its two halves, so that $vb(g)=(vb(g)_(1*), vb(g)_(2*))$, and similarly for vectors in $FF^(n_j)$. 

For simplicity, for zero evaders we always take $cal(Z)=FF^m$ and $phi_vb(z)(c)$ for $c in cal(C)'$ is  the vector from $FF^numsamples$ formed by the evaluations at $vb(z)=(vb(z)_1, dots, vb(z)_ numsamples)$ of the polynomial whose coefficients are the entries of a message $vb(c)$ such that $Enc_(cal(C)')(vb(c)) = c$. 


#construction[BEEP: an IOR from $cal(R)_(interleavedcode(k))$ to $cal(R)_cal(C)$][
  The prove and verifier receive $(inp, oracle)$ with $inp=(J, (mu_i, vb(v)_i)_(i in [J]))$, $oracle = f in FF^(hat(n))$. The prover also receives $wit = vb(f) in FF^(hat(ell))$ such that $(inp, oracle, wit) in cal(R)_(interleavedcode(k))$. 
  1. *DEEP samples.*  The verifier uniformly samples and sends $vb(z) in FF^numsamples$. The prover replies with  $vb(b)_0 = φ_vb(z)(f) in FF^(numsamples)$.
2. *Batching of linear claims.* The verifier uniformly samples and sends $gamma_1, dots, gamma_J in FF$. The linear constraints $langle vb(f), vb(v)_i rangle = mu_i$ are batched into the single constraint $langle vb(f),  vb(v)_0 rangle = mu_0$, where $vb(v)_0 = sum_(i in [J]) gamma_i dot vb(v)_i $ and $mu_0 = sum_(i in [J]) gamma_i dot mu_i$.
  
  Importantly, the DEEP evaluation claim $vb(b)_0 = φ_z (f)$ is not batched together with the above claims.
3. *Fold and sumcheck rounds.*  Let $f_0 := f$ and $vb(f)_0 := vb(f)$.  Let $f_(j-1,1*), f_(j-1,2*) in FF^(n_j)$ be the two halves of $f_(j-1)$, let $vb(f)_(j-1,1*), vb(f)_(j-1,2*) in FF^(codedim_j)$ be the two halves of $vb(f)_(j-1)$,#footnote[As an optimization, it is always possible to send only $vb(b)_(j,1)$, due to the guaranteed equality $vb(b)_(j,1) + vb(z)_i^(ell_j) dot vb(b)_(j,2) = vb(b)_(j-1)$.] and let $vb(v)_(j-1,1*), vb(v)_(j-1,2*) in FF^(codedim_j)$ be the two halves of $vb(v)_(j-1)$. The prover sends
    $vb(b)_(j,1) = φ_z (vb(f)_(j-1,1*))$, $vb(b)_(j,2) = φ_z (vb(f)_(j-1,2*)),
    $
    and the quadratic  polynomial
    $
      h_j (X) = lr(⟨  vb(f)_(j-1,1*) + X dot vb(f)_(j-1,2*), thick vb(v)_(j-1,1*) + X dot vb(v)_(j-1,2*) ⟩) in FF^(<3)[X].
    $
    The verifier checks that the sum of the constant and leading coefficients of $h(X)$ equals $mu_(j-1)$,#footnote[In the main body (@c:BEEP) we use the folding weights $(1-alpha_j, alpha_j)$ instead of $(1, alpha_j)$, since they match sumcheck better. One can actually use any weights that are linear on $alpha_j$ and linearly independent (cf. @s:better_pretenders).] and
     $vb(b)_(j,1) + vb(z)_i^(ell_j) dot vb(b)_(j,2) = vb(b)_(j-1).
    $ for all $i in [numsamples]$.
    
    Then the verifier  samples and sends  $alpha_j in FF$. Define $mu_j := h_j (alpha_j)$, 
    $
      f_j &:=  f_(j-1,1*) + alpha_j dot f_(j-1,2*), quad quad &
      vb(f)_j &:=  vb(f)_(j-1,1*) + alpha_j dot vb(f)_(j-1,2*),\
      vb(v)_j &:=  vb(v)_(j-1,1*) + alpha_j dot vb(v)_(j-1,2*), quad quad &
      vb(b)_j &:= vb(b)_(j,1) + alpha_j dot vb(b)_(j,2).
    $
    If the prover is honest, then $f_j = Enc_(cal(C)_j)(vb(f)_j)$ and
    $langle vb(f)_j, vb(v)_j rangle = mu_j, φ^((j))_z (vb(f)_j) = vb(b)_j.
    $
4. *Output.* The prover and verifier output $(inp', oracle', wit') in cal(R)_cal(C)$, with
    $oracle' := f_r in FF^blockclength, wit' := vb(f)_r in FF^codedim,
    $
    and $inp'$ capturing the linear constraints
    $ langle vb(f)_r, vb(v)_r rangle = mu_r$ and $phi_z^((r))(vb(f)_r)=vb(b)_r.$
]<c:intro_basic_IOR>


 The oracle $f_r$ of the output is a linear expression of $f$. In particular, the verifier can obtain $f_r (x)$ for any $x in [blockclength]$ by querying $f$.


 Recall that @c:intro_basic_IOR is an IOR from $cal(R)_(interleavedcode(k))$ to $cal(R)_cal(C)$. To obtain a fully general IOR from $cal(R)_(hat(cal(C)))$ to $cal(R)_cal(C)$, we extend @c:intro_basic_IOR with a codeswitch-like step @RR22@blaze as follows:


#construction[Full IOR from $cal(R)_(hat(cal(C)))$ to $cal(R)_cal(C)$][
  The prove and verifier receive $(inp, oracle)$ with $inp=(J, (mu_i, vb(v)_i)_(i in [J]))$, $oracle = f in FF^(hat(n))$. The prover also receives $wit = vb(f) in FF^(hat(ell))$ such that $(inp, oracle, wit) in cal(R)_(hat(cal(R)))$. 
  1. *Round 1: Codeswitch and DEEP samples.* The prover computes and sends the oracle $f'=Enc_(interleavedcode(k))(vb(f))$.

    As in @c:intro_basic_IOR, the verifier  samples and sends $vb(z) in FF^numsamples$.
3. *Round 2: DEEP evaluation and queries.* The prover replies with  $vb(b)_0 = φ_vb(z)(f') in FF^(numsamples)$. Then the verifier samples and sends $x_1, dots, x_Q in [hat(blockclength)]$. If the prover is honest, then $vb(f)$ satisfies
  $
    (M_(hat(cal(C))))_(x_i) dot vb(f) = hat(f)(x_i) quad "for all" i in [Q],
  $<e:codeswitch_lin_claims_0>
  where $(M_(hat(cal(C))))_x$ denotes the $x$-th row of an encoding matrix $M_(hat(cal(C)))$ of $hat(cal(C))$.
  The verifier obtains the values $hat(f)(x_1), dots, hat(f)(x_Q)$ by querying $hat(f)$.
4. *Round 3: Batching of linear claims.* This is as the batching step in @c:intro_basic_IOR, except that we also batch the claims @e:codeswitch_lin_claims_0. Again,  the DEEP evaluation claim $vb(b)_0 = φ_z (f)$ is not batched together with the rest of the claims.
5. *Fold and sumcheck rounds*. The rest of the IOR proceeds axactly as the fold and sumcheck rounds of @c:intro_basic_IOR.
]<c:intro_full_IOR>


We state the soundness of @c:intro_full_IOR.
#theorem[@t:beep_soundness, informal][
  Let $delta in (0, hamming(cal(C)))$, and let $L$ be such that the codes $cal(C)_0, dots, cal(C)_r$ are $(delta, L)$-list decodable. Then @c:intro_full_IOR is perfectly complete and round-by-round knowledge sound. The errors of its first, second, and third rounds are :
  $
    kappa_1 &:= frac(L^2 dot epsilon_(sans("evader")),2) + (1 + |FF| + dots.c + |FF|^(r-1)) dot epsilon_(sans("BEEP"),1), quad quad kappa_2 := (1 - delta)^Q,quad quad
    kappa_3 &:= 1\/|FF|
  $
  Here $epsilon_(sans("BEEP"),1)$ and $epsilon_(sans("BEEP"),2)$ are the errors of @t:main_thm_informal, i.e.
  $
         epsilon_(sans("BEEP"),1)= (M dot L)^3/(delta dot blockclength  +1)^2 dot epsilon_(sans("evader")), quad quad quad epsilon_(sans("BEEP"),2) := (ceil(delta dot blockclength) +1)/(|FF|),
  $
   with $M = |FF|$ or $epsilon_(sans("MCA")) dot |FF|$ and $epsilon_(sans("evader")) = (k dot codedim\/|FF|)^numsamples$.
]<t:beep_soundness_informal>


We note that, using the erasure-decoding techniques from @BCFW25, the codes used in this IOR need not have an efficient decoding algorithm.

As we mentioned, @c:intro_full_IOR is similar to other modern IOPPs, e.g. @whir@ligerito@zook@blaze. We list the main differences of @c:intro_full_IOR with these schemes:
1. In prior IOPPs, out  of domain samples (which in this work we call DEEP samples) are used to pin words to unique nearby codewords (which we also do). However, in our soundness analysis these are also obtain to obtain soundness of the folding and sumcheck rounds without relying on the CA or MCA property, unlike other IOPPs. 

2. The DEEP evaluation claims are not batched with the rest of the linear claims, until after the folding and sumcheck rounds have concluded. This is because the evaluation claims need to be present during the folding  and sumcheck rounds so as to obtain soundness.

3. Unlike prior IOPPs, all appearance of the list size $L$ of a code in the errors of @c:intro_full_IOR appear next to a zero evader error  (in @c:intro_full_IOR this is $(codedim\/|FF|)^m$), and hence, even if $L$ is very large (say $L=2^(1000)$) the error can be made negligible by reducing the zero evader error (i.e. by increasing $m$).

4. In @whir@zook, the DEEP sample evaluations  are sent only when a new oracle is sent (to pin it to a unique nearby codeword). In our case, evaluations $vb(b)_(j-1,i)$ are sent before each folding and sumcheck round. These evaluations are always on the same DEEP sample points $vb(z)$, which are sent by the verifier only once, right after the oracle is sent. 



#paragraph[Example numbers.] 
In Section @s:BEEP_numbers we provide  numerical instantiations of our results for @c:intro_full_IOR. Below in @tab:intro_numbers  we summarize these.

We take $hat(cal(C)) = interleavedcode(k)$, rate $1/2$, $codedim = #foldnum("ell")$ (so $n = #foldnum("n")$), $|FF|=2^(128)$, and consider two regimes: $delta$ close to the Johnson bound, and $delta$ close to capacity. The first four rows of @tab:intro_numbers describe, for each regime: 1) the additive slack $eta$ between $delta$ and the Johnson bound or capacity; 2) the list size $L$ of the code $cal(C)$. For the capacity regime, we consider a hypothetical code (whose existence we conjecture) where $L=2^(1000)$ when $delta$ is close to capacity, and the same holds for its interleavings $interleavedcode(k)$. 3) The error of the fold and sumcheck round; and 4) the error of the DEEP sampling round.


The rest of the table is about folding #foldnum("intro:rows") "rows", i.e. about reducing from a code of dimension $#foldnum("intro:rows") dot codedim$ to one of dimension $codedim$. It gives, for each regime, the total number of DEEP sample points (i.e. field elements from vectors $vb(z)$) sent by the verifier, and the total number of DEEP evaluations sent by the prover (i.e. field elements in $vb(b)_0, vb(b)_(j,1)$ etc.). In all cases we take the least number of sample points for which every DEEP sampling round has error at most #foldnum("target").


 

To fold $32$ rows, it can be better to compose @c:intro_full_IOR with itself several times than to run a single execution of @c:intro_full_IOR with $k = 32$. This is because the prover of @c:intro_full_IOR sends $(1 + log k) dot numsamples$ DEEP evaluations per execution of @c:intro_full_IOR ($numsamples$ evaluations in the DEEP sample round, and  $numsamples$ evaluations in each fold and sumcheck round#footnote[It need only send $vb(b)_(j,1)$, see @r:one_vector.]).  The number of required sample points $m$ grows with $log k$, and so a larger $k$ is not always better. Indeed, to fold $32$ rows up to the Johnson bound, the optimal choice is to run @c:intro_full_IOR twice, once with $k = 4$ and once with $k = 8$ (in either order). Up to capacity, however, the optimal choice is a single execution of @c:intro_full_IOR with $k = 32$. The reason for this is that $m$ is much larger there, and so each additional execution is expensive (it costs $m$ more evaluations in its DEEP sample round). See @tab:intro_numbers.




The numbers in parentheses also use the MCA error of @DKT26[Thm 4.4], as in the second part of @t:main_thm_informal. With it, the optimal choice (which depends on $eta$) is to run @c:intro_full_IOR three to five times, each time with $k = 2$ or $k = 4$. For comparison, this MCA error is about #foldnum("mca:error-min") for $eta = #foldnum("eta:first")$ and about #foldnum("mca:error-max") for $eta = #foldnum("eta:last")$, while our fold rounds have error #foldnum("fold:error").

Finally, @tab:intro_numbers shows the same numbers for the concurrent work @revisited. We consider the setting where $k = 2$ and @revisited is composed with itself $5$ times (we note that @revisited does not describe any IOR, so we infer one). For larger $k$, @revisited is not compatible with modern IOPPs that integrate sumcheck rounds (as ours), since the main result of @revisited requires folding $k$ words using $k-1$ independent random coefficients (the first word has coefficient $1$). Even if we removed the linear claims (which are the ones requiring the sumcheck-like steps), our approach requires $m dot (1+log k)$ evaluations, while @revisited would require $m dot k$ (each with its own $m$).  For the numbers about @revisited, we use their technique of making two batches of DEEP sampling, which reduces the total $m$.  In a future update, we will incorporate this technique to our work.

We consider only univariate zero evaders, both for our results and @revisited. In Section @s:concurrent_work we compare @revisited with our work further.

#[
#show figure.caption: set align(left)
#let thickrule = table.hline(stroke: 0.8pt)
#let thinrule = table.hline(stroke: 0.5pt)
// the line that names a part of the table, and a row of a part
#let group(body) = table.cell(colspan: 3, inset: (top: 5.5pt, bottom: 2.5pt), emph(body))
#let row(body) = pad(left: 1em, body)
#figure(
  {
    set text(size: 10pt, hyphenate: false)
    set par(justify: false)
    table(
      columns: (auto, auto, auto),
      column-gutter: 1fr,
      stroke: none,
      align: (x, y) => if x == 0 { left + horizon } else { center + horizon },
      inset: (x: 3pt, y: 3.6pt),
      thickrule,
      [], [Reed-Solomon code, \ up to the Johnson bound], [hypothetical code, \ up to capacity],
      thinrule,
      [slack $eta$], [#foldnum("eta:last") to #foldnum("eta:first")], [#foldnum("hyp:eta:min") to #foldnum("hyp:eta:max")],
      [list size $L$], foldnum("intro:list"), foldnum("hyp:list"),
      thinrule,
      [error of each fold and sumcheck  round], table.cell(colspan: 2, foldnum("fold:error")),
      [error of each DEEP sampling round], table.cell(colspan: 2)[at most #foldnum("target")],
      thinrule,
      group[Total number of DEEP sample points to fold #foldnum("intro:rows") rows],
      row[@c:intro_full_IOR, best configuration], [#foldnum("intro:uni:best:total") (#foldnum("intro:uni:mca:best:total"))], foldnum("intro:uni:hyp:best:total"),
      row[@revisited, $k = 2$ in every execution], foldnum("intro:uni:fty:k2:points"), foldnum("intro:uni:hyp:fty:k2:points"),
      thinrule,
      group[Total number of DEEP evaluations to fold #foldnum("intro:rows") rows],
      row[@c:intro_full_IOR, best configuration], [#foldnum("intro:uni:values") (#foldnum("intro:uni:mca:values"))], foldnum("intro:uni:hyp:values"),
      row[@revisited, $k = 2$ in every execution], foldnum("intro:uni:fty:k2:values"), foldnum("intro:uni:hyp:fty:k2:values"),
      thickrule,
    )
  },
  placement: auto,
  caption: [
    Example numbers for @c:intro_full_IOR. See above for a description of these results. See Section @s:BEEP_numbers for more numbers.
  ],
) <tab:intro_numbers>
]

//#figure(
//  exptable(11,
//    (table.cell(colspan: 2)[$lambda = //128$], table.cell(colspan: 3)//[Ligerito (Flock)], table.cell//(colspan: 3)[BEEP-Ligerito, $eta = //#num("eta:lig")$], table.cell//(colspan: 3)[BEEP-Ligerito, $eta = //#num("eta:beep")$],
//     [size], [commit], [proof], [prove], //[verify], [proof], [prove], //[verify], [proof], [prove], //[verify]),
//    "bits128"),
//  caption: [Proof sizes (KiB) and times //(ms) at $128$ bits of security. //"Prove" is the opening, without the //commitment ("commit"), which all the //variants share. $dagger$: a process of //this row ran short of memory.],
//) <tab:measured_0>


=== Affine folding version of BEEP
 Restricting to RS codes,  in @polygero, the authors propose to use, as folding challenges $alpha$, polynomials of small degree $s$, instead of field elements. The soundness error from @polygero is of about $1\/|FF|$, with up to $s$ positions of agreement lost after the fold. It requires however $s$ to grow linearly with the block length, e.g. in @polygero[Remark 2] $s=74$  when $blockclength = 25724$, over a $128$-bit field. In  @CWYZ26 (concurrent to @polygero), the authors show that affine challenges, i.e. $s=1$, suffice. They obtain an MCA-type error bound of $4\/(eta dot |FF|) + 2^(14) dot blockclength^2\/(rho^3 dot eta^(10) dot |FF|^2)$ for RS codes of rate $rho$ and $delta = 1 - sqrt(rho) - eta$, assuming $blockclength dot eta^2 ≥ 4\/rho$ @CWYZ26[Theorem 1.1]. As in @polygero, one position of agreement may be lost after the folding.

In Section @s:affine we provide a version of our results (concretely of @t:main_thm_informal without linear constraints) where $alpha$ is an affine polynomial, for RS codes. In this setting, the errors in @t:main_thm_informal are as follows: the DEEP sampling error $
epsilon_(sans("affine-BEEP"),1) = (|FF| dot L')^3/3 dot ((codedim+1)/(|FF|))^numsamples
$
(where $L'$ is a list size for the Reed-Solomon code of dimension $codedim+1$), while the folding error $epsilon_(sans("BEEP"),2)$ becomes
$
epsilon_(sans("affine-BEEP"),2) = 2/(|FF|).
$
As in @CWYZ26@polygero, one position of agreement may be lost. We require $|FF| ≥ (delta dot blockclength +2)^2$.



In contrast to @CWYZ26, our analysis in the affine setting is elementary, amounting to about five pages, with half of them being a simple rephrasing for the affine setting of definitions and arguments already used in Section @s:better_pretenders.  We note that ours is a different result than @CWYZ26@polygero though. Roughly, @CWYZ26 proves that RS codes have MCA with a smaller error when using affine folding (up to the Johnson bound, and with one position of agreement loss). Our result, on the other hand, is the affine-variant of the DEEP technique,  and requires only list-decodability of the code.




=== Conclusions
We list some implications of our results:\
\
*Code-agnostic IOPPs up to the Johnson bound and beyond.* Our work provides a code-based IOPP which is very similar to modern IOPPs. The IOPP can work with arbitrary codes (e.g. @era@bolt@blaze@qacodes), not necessarily RS codes, and still use a proximity parameter $delta$ approaching the Johnson bound, over fields of practical size.  Prior to this work, most other linear codes were confined to using $delta$ up to the 1.5 Johnson bound.

One can also envision IOPPs using codes with good list decodability for $delta$ beyond the Johnson bound, even if the code does not have MCA at that distance. RS codes are a possible candidate. We stress that the list sizes need not be polynomial for this. For example, in @tab:fold_capacity we consider a hypothetical code with list size #foldnum("hyp:list") for $delta$ close to capacity, and there $numsamples = #foldnum("hyp:points")$ sample points make the error of the DEEP sampling round at most #foldnum("target") for a fold of two rows (with multilinear zero evaders, and #foldnum("uni:hyp:points") with univariate ones).\
\
*Folding error bounds which improve upon those obtained solely with MCA.* When using DEEP sampling in an IOPP (@c:BEEP), the error $epsilon_(sans("BEEP"),2)$ (or the affine error $epsilon_(sans("affine-BEEP"),2)$ if using affine folds @CWYZ26), effectively replaces the MCA error bound from @e:mca_error. As displayed in @tab:mca_comparison, this error is smaller than known plain MCA errors. When using affine folding, our folding error is $2\/|FF|$ which again is smaller than the affine-MCA error from @CWYZ26. Smaller errors can lead to a plethora of benefits: such as being able to use smaller fields, less grinding work, or a parameter $delta$ closer to some bound (which decreases proof size).

== Concurrent work <s:concurrent_work>

In concurrent work, Frolov, Thaler, Yogev and Zheng @revisited also analyze the DEEP technique with several out of domain samples and obtain soundness results similar to those of @t:main_thm_informal and @t:main_thm. 


@revisited allows to fold $k$ words $u_1, dots, u_k$ together, using independent random coefficients for $u_2, dots, u_k$ (the coefficient of $u_1$ is $1$). As a result, @revisited requires $m dot k$ DEEP evaluations when folding $k$ words together.  In our case we focus on foldings of two words (Section @s:better_pretenders), and only fold $k$ words together as part of our sumcheck-based IOR. The total number of DEEP evaluations for us is $(1 + log(k)) dot m$, where $m$ is the number of DEEP samples (each approach has a different $m$). For example, to fold #foldnum("intro:rows") rows we need #foldnum("intro:uni:values") DEEP evaluations (#foldnum("intro:uni:mca:values") using the MCA error) in the Johnson regime for RS codes, and #foldnum("intro:uni:hyp:values") in the capacity regime (see @tab:intro_numbers). On the other hand, folding the #foldnum("intro:rows") rows at once with univariate DEEP samples, @revisited would require #foldnum("intro:uni:fty:values") and #foldnum("intro:uni:hyp:fty:values") evaluations, respectively, but only #foldnum("intro:uni:fty:points") and #foldnum("intro:uni:hyp:fty:points") sample points.

Additionally,  because @revisited uses independent random coefficients, it is not compatible with a sumcheck-like IOPP unless one restricts to $k=2$. The difference is then that, with the analysis of @revisited, each fold needs its own sample points, while in our IOR the same sample points serve all the folds of an execution. Since the number of sample points of @revisited does not depend on $k$, restricting to $k = 2$ lowers its number of DEEP evaluations for the #foldnum("intro:rows") rows to #foldnum("intro:uni:fty:k2:values") and #foldnum("intro:uni:hyp:fty:k2:values"), which is still more than ours, but it raises its total number of DEEP sample points to #foldnum("intro:uni:fty:k2:points") and #foldnum("intro:uni:hyp:fty:k2:points"), against our #foldnum("intro:uni:best:total") (#foldnum("intro:uni:mca:best:total") using the MCA error) and #foldnum("intro:uni:hyp:best:total"). 



Our results also cover affine folds for Reed-Solomon codes (Section @s:affine), and we use the MCA error of the code when it is known, which brings the number of sample points down to about $2$ for Reed-Solomon codes below the Johnson bound.


On the other hand, the results from @revisited allow for agreement loss, which we have incorporated into this version of the paper. Additionally, @revisited makes two  batches  of DEEP samples. For proximity regimes near capacity, this saves about $20%$ of the required number $m$ of DEEP sample points. This technique can be used in our work as well, and we will incorporate it in a further update.

== Use of AI and Lean formalization
The results  in this work were arrived at in collaboration with AI. Much of the text has been written directly by us. Some parts were drafted with AI and were heavily edited by us afterward.

The Lean formalization of the results  (see #link("https://github.com/worldfnd/BEEP")) was made by an AI and the corresponding definitions and statements were reviewed by us subsequently. 

== Acknowledgements


We thank Ulrich Haböck and Kai Zhe Zheng for insightful  discussions that helped improve this work.









= Preliminaries

== General notation and terminology

A #emph[relation] $cal(R)$ consists of triples  $(bb(x), bb(y), bb(w))$, where $bb(x)$ is the explicit instance, $bb(y)$ the implicit instance or oracle, and $bb(w)$ the witness.

Given an integer $n ≥ 1$, we write $[n]$ to denote the set ${1,dots, n}$.
We often denote vectors with boldface letters, e.g. $vb(u),vb(v)$. By $vb(u)_i$ we denote the $i$-th position of $vb(u)$. When a vector $vb(u)$ is indexed by ${0,1}^k$ we denote its multilinear extension with $MLE(vb(u))$.

Denote with $Pr_(s ← 𝒮)$ the probability under uniform random sampling of $s ∈ 𝒮$.



== Linear codes <s:linear_codes>
 Let $cal(C) subset FF^(blockclength)$ be a linear code over $FF$ of dimension $codedim$ and blocklength $blockclength$. We fix an injective linear encoding map $Enc_cal(C): FF^codedim arrow cal(C)$.  Given two words $w_1, w_2 in FF^blockclength$, the relative Hamming distance between $w_1$ and $w_2$ (the fraction of positions in which they differ) is denoted $hamming(w_1,w_2)$. The #emph[relative minimum distance] of $cal(C)$, denoted $hamming(cal(C))$, is the minimum of $hamming(c_1,c_2)$ over distinct codewords $c_1,c_2 in cal(C)$.

Given $delta in (0,1)$ and an integer $L ≥ 1$, we say $cal(C)$ is #emph[$(delta, L)$-list-decodable] if for every word $w in FF^blockclength$ there are at most $L$ codewords that are #emph[$delta$-close] to $w$, i.e. such that $hamming(w,c) ≤ delta$.


We denote codewords and words with non-boldface letters such as $w,c,f$, etc. We do not use boldface for these, even though they are vectors. We do use boldface letters for messages. For example, we often let $f in FF^blockclength$ denote the encoding of a message $vb(f) in FF^codedim$ with a linear code $cal(C)$.

Given a word $u in FF^blockclength$ and $x in [blockclength]$, we let $u(x)$ denote the $x$-th entry of $u$. Given $S subset [blockclength]$, we write $u_S$ for the restriction of $u$ to the positions in $S$. We say that two words _agree on $S$_ if their restrictions to $S$ are equal, and that $u$ _agrees with $cal(C)$ on $S$_ if $u$ agrees on $S$ with some codeword of $cal(C)$.


#paragraph[Interleaved codes]
Given $k ≥ 1$, the #emph[$k$-interleaving] of $cal(C)$ is the code $interleavedcode(k) subset (FF^k)^blockclength$ whose codewords are  tuples $(c_1, dots, c_k)$ of codewords of $cal(C)$, seen as words of length $blockclength$ over the alphabet $FF^k$. The minimum distance of $interleavedcode(k)$ is the same as that of $cal(C)$. Moreover, for $delta < 1 - sqrt(1-Delta(cal(C)))- eta$, $interleavedcode(k)$ admits the Johnson decodability bound $
L=floor(1\/(2 dot eta dot sqrt(1-Delta(cal(C))))),
$ the same as $cal(C)$. For $delta$ at or above the Johnson bound, if  $cal(C)$ is $(delta, L)$-list decodable, then $interleavedcode(k)$ is $(delta, L^k)$-list decodable. The following lemma improves such bound  for larger values of $k$.
#lemma[@GGR11, see @zook[Lemma 3.18]][
  Let $delta in [0, hamming(cal(C)))$ and assume $cal(C)$ is $(delta, L)$-list decodable. Let
  $b := ceil(delta / (hamming(cal(C)) - delta))$ and  $r := ceil(log_2 (hamming(cal(C))) / (hamming(cal(C)) - delta)).$
  Then, for every $k ≥ 1$, the code $interleavedcode(k)$ is $(delta, L_(equiv))$-list decodable with $L_(equiv) := binom(b+r, r) dot L^r$. 
]<l:interleaved_list>


== Zero-evaders<s:zero_evaders>

We use the notion of a zero evader from @BCFW25, expressed as an indexed family of linear maps with vector-valued outputs.

#let evaderdim = $e$

#definition[Zero evader][
  A _zero evader_ is a family of linear maps ${φ_z : 𝔽^evaderdim → 𝔽^numsamples | z in cal(Z)}$ indexed by a finite non-empty set $𝒵$, whose elements are called #emph[DEEP sampling points]. We call $ε ∈ [0,1]$ an _error bound_ of the evader if #albert-postponable[For consistency we should write $phi_z(vb(b))$]
  $
    max_(𝐯 ∈ 𝔽^evaderdim \ 𝐯 ≠ 𝟎) thick Pr_(z ← 𝒵) thick [φ_z 𝐯 = 𝟎] ≤ ε.
  $
]

#remark[
  In a given basis $φ_z$ is an $numsamples × evaderdim$ matrix. When $numsamples=1$ we call it a _scalar zero evader_.
]

#definition[Univariate evader][
  Define the $numsamples$-sample _univariate evader_ with index family $𝒵 ≔ 𝔽^numsamples$ and $φ_𝐳$ for $𝐳 = (z_1, …, z_numsamples)$ as the map given by the $numsamples × evaderdim$ Vandermonde matrix on $𝐳$. #albert-postponable[Maybe let's now write the evader explicitly]

By Schwartz-Zippel lemma, the $numsamples$-sample univariate zero evader has error bound
  $ε = min(1, ((evaderdim- 1) / (|FF|))^numsamples).
  $
]



#definition[Multilinear evader][
  Let $e_0 := ceil(log_2 evaderdim)$ and fix a basis. We define the scalar _multilinear evader_ with index family $𝒵 ≔ 𝔽^(e_0)$ and $φ_𝐳$ for $𝐳 = (z_1, …, z_(e_0))$ as the first $evaderdim$ values of the MLE tensor product:
  $φ_𝐳 = (⨀_(i ∈ [e_0]) mat(1 - z_i; z_i))_[evaderdim].$
  #albert-postponable[As with the other one, let's write the application of $phi_z$ explicitly now.]
  
  By Schwartz-Zippel lemma, the _multilinear evader_ has error bound $ε = min(1, e_0\/|𝔽|)$.
]


== Interactive Oracle Reductions (IOR)<s:IOR>

An _Interactive Oracle Reduction (IOR) of proximity_ $Pi = (prover, verifier)$ from a relation $Relation$ to a relation $Relation'$ is specified as follows. The prover $prover$ receives $(inp, oracle, wit) in Relation$. The verifier $verifier$ receives $inp$ and query access to $oracle$. They interact for $k$ rounds. In round $j in [k]$, the prover sends an oracle $provermsg_j$ and the verifier sends a uniformly random message $verifiermsg_j in {0,1}^(r_j)$. After the $k$ rounds, the verifier makes queries to $oracle$ and to $provermsg_1, dots, provermsg_k$. Then:
1. $verifier$ either rejects or outputs a new pair $(inp', oracle')$, where $oracle'$ is specified implicitly in terms of the oracles $oracle$ and $provermsg_1, dots, provermsg_k$.
2. $prover$ outputs a witness $wit'$ such that $(inp', oracle', wit') in Relation'$.
We write $⟨prover, verifier⟩(inp, oracle, wit)$ for the interaction of prover and verifier during the IOR.

#definition[Completeness][
  $Pi$ has _(perfect) completeness_ if for every $(inp, oracle, wit) in Relation$,
  $
    Pr_(verifiermsg_1, dots, verifiermsg_k) lr([ (inp', oracle'; wit') in Relation' mid(|) (inp', oracle'; wit') <- ⟨prover, verifier⟩(inp, oracle, wit) ]) = 1.
  $
] <def:ior-completeness>

#remark[
  An IOP for a relation $Relation$ is an IOR from $Relation$ to the trivial relation $Relation_sans("triv") = {(inp = bot, oracle = bot, wit = bot)}$.
]

We proceed to define round-by-round knowledge soundness of an IOR, following @BCFW25 in the formulation with relaxed relations of @zook.

#definition[Knowledge state function with relaxation][
  Let $Pi = (prover, verifier)$ be an IOR from a relation $Relation$ to $Relation'$. A _knowledge state function with relaxation $(tilde(Relation), tilde(Relation'))$_ for $Pi$ is a (possibly inefficient) function $kstate$ that, on input $(inp, oracle)$, interaction transcript $tr$, and knowledge state witness $kswit$, outputs a bit and has the following properties.
  1. *Empty transcript.* If $tr = emptyset$ is the empty transcript, then $kstate(inp, oracle, tr, kswit) = 1$ if and only if $(inp, oracle; kswit) in tilde(Relation)$.
  2. *Prover moves.* If $tr$ is a transcript where the prover is about to move and $kstate(inp, oracle, tr, kswit) = 0$, then $kstate(inp, oracle, tr, provermsg, kswit) = 0$ for every prover message $provermsg$.
 3. *Full transcript.* If $tr = (provermsg_1, verifiermsg_1, dots, provermsg_k, verifiermsg_k)$ is a full transcript, then $kstate(inp, oracle, tr, kswit) = 1$ if and only if $verifier$ on $tr$ outputs $(inp', oracle')$ such that $(inp', oracle'; kswit) in tilde(Relation')$.
] <def:knowledge-state-function>

#definition[Round-by-round knowledge soundness][
  A $k$-round IOR $Pi$ has _round-by-round knowledge soundness with relaxation_ $(tilde(Relation), tilde(Relation'))$ with errors $(knowledgeerror_1, dots, knowledgeerror_k)$ if there exists a knowledge state function $kstate$ as in @def:knowledge-state-function and a deterministic extractor $rbrextractor$ such that for every $(inp, oracle)$, every $j in [k]$, and every transcript $tr$ where the verifier is about to send $verifiermsg_j$,
  $
    Pr_(verifiermsg_j) lr([ exists kswit "such that" cases(delim: #none,
      and kstate(inp, oracle, tr, rbrextractor(inp, oracle, tr, verifiermsg_j, kswit)) = 0,
      and kstate(inp, oracle, tr, verifiermsg_j, kswit) = 1,
    ) ]) <= knowledgeerror_j (inp, oracle).
  $
  If $(tilde(Relation), tilde(Relation')) = (Relation, Relation')$ then we say the round-by-round knowledge soundness of $Pi$ is _without relaxation_.
] <def:rbr-knowledge-new>

#lemma[Composition of IORs @zook[Theorem 4.7]][
  Let $Pi_1$ be a perfectly complete $k_1$-round IOR from $Relation_1$ to $Relation_2$ with round-by-round knowledge soundness with relaxation $(tilde(Relation_1), tilde(Relation_2))$ and errors $kappa_(11), dots, kappa_(1 k_1)$, and let $Pi_2$ be a perfectly complete $k_2$-round IOR from $Relation_2$ to $Relation_3$ with round-by-round knowledge soundness with relaxation $(tilde(Relation_2), tilde(Relation_3))$ and errors $kappa_(21), dots, kappa_(2 k_2)$. Then the IOR from $Relation_1$ to $Relation_3$ that runs $Pi_1$ and then $Pi_2$ on the output of $Pi_1$ is perfectly complete, has $k_1 + k_2$ rounds, and has round-by-round knowledge soundness with relaxation $(tilde(Relation_1), tilde(Relation_3))$ and errors $kappa_(11), dots, kappa_(1 k_1), kappa_(21), dots, kappa_(2 k_2)$.
] <r:ior_compositoin>



= BEEP:  Better Elimination of Pretenders <s:better_pretenders>

In this section we prove @t:main_thm_informal. In Section @s:affine we prove an analogous version when folding challenges are affine polynomials.

== Pretender codewords and consistency

We start by establishing some concepts and terminology. Let $FF$ be a finite field and let $cal(C) subset FF^blockclength$ be a linear code of blocklength $blockclength$ and dimension $codedim$, with $blockclength$ a power of two. Let $delta in (0,1)$ be a proximity parameter.

We fix two linear maps $theta_1, theta_2: FF arrow FF$, so that $theta_i (alpha) = a_i + alpha dot d_i$ for some $a_i, d_i in FF$, and we assume that $a_1 dot d_2 != a_2 dot d_1$, i.e. the maps are $FF$-linearly independent in the vector space of linear polynomials. We use $theta_1(alpha)$ and $theta_2(alpha)$ as the weights when folding two words with a challenge $alpha in FF$. For example, $(theta_1(alpha), theta_2(alpha))$ can be $(1, alpha)$, or $(1-alpha, alpha)$ as in Section @s:BEEP_fold.

Given $alpha in FF$, a variable $X$, and two vectors $y_1, y_2$ of the same length with entries in $FF$, we write
$
y_alpha := theta_1(alpha) dot y_1 + theta_2(alpha) dot y_2, quad quad y_X := theta_1(X) dot y_1 + theta_2(X) dot y_2.
$
We call $y_alpha$  the #emph[fold] of $y_1, y_2$ with the challenge $alpha$. Note that $y_X$ is a vector of linear polynomials on the variable $X$, whose value at each $alpha in FF$ is $y_alpha$. 

\

 Throughout this section we fix two words $u_1, u_2 in FF^blockclength$. Let $cal(D) subset interleavedcode(2)$ be a set of pairs of codewords of $cal(C)$. Given $S subset [blockclength]$, we say $(u_1,u_2)$ has #emph[Correlated Agreement with $cal(D)$ over $S$] if there exists a pair $(c_1,c_2) in cal(D)$ such that $u_1$ agrees with $c_1$ on $S$ and $u_2$ agrees with $c_2$ on $S$. In this case we also say that $(u_1,u_2)$ #emph[agrees with the pair] $(c_1,c_2)$ on $S$. When $cal(D) = interleavedcode(2)$ we simply  speak of Correlated Agreement #emph[with $cal(C)$]. Below we also take $cal(D)$ to be a constrained code, i.e. the set of the pairs of codewords that satisfy some linear constraints (see @d:constrained_code).

We fix an integer $s ≥ 0$, which we call the #emph[agreement loss]. We say that $(u_1,u_2)$ has #emph[Correlated Agreement with $cal(D)$ over $S$ up to $s$ positions] if it has Correlated Agreement with $cal(D)$ over some set $S' subset S$ with $|S'| ≥ |S| - s$. With $s = 0$ this is Correlated Agreement over $S$. The reader may assume $s = 0$ on a first reading.


#definition[Mutual Correlated Agreement and pretenders][
Let $alpha in FF$,  $c in cal(C)$ and let $cal(D) subset interleavedcode(2)$. We say that $c$ is an $alpha$-pretender #emph[with respect to $u_1, u_2$ and $cal(D)$] if $c$ agrees with $u_alpha$ on a set $S subset [blockclength]$ with $|S| ≥ (1-delta) dot blockclength$ over which $(u_1, u_2)$ does not have Correlated Agreement with $cal(D)$ up to $s$ positions. If there exists an $alpha$-pretender with respect to $u_1, u_2$ and $cal(D)$, we say that $alpha$ is #emph[MCA-bad with respect to $cal(D)$].



// The first version of the definitions of the MCA property, of the MCA-bad elements and of the pretender codewords follows:
// Let  $u_1,u_2 in FF^blockclength$ be two words. We say that a field element $alpha in FF$ satisfies the #emph[$delta$-Mutual Correlated Agreement (MCA) property] with respect to $u_1,u_2$, if for every subset $S subset [blockclength]$ with $|S|≥ (1-delta) dot blockclength$ such that $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$ agrees with $cal(C)$ on $S$, the pair $(u_1,u_2)$ has Correlated Agreement (CA) with $cal(C)$ over $S$ up to $s$ positions.
// #definition[MCA-bad element][
//    We say $alpha$ is #emph[MCA-bad] if it does not satisfy the $delta$-MCA property.
// ]

//   Fix two words $u_1,u_2 in FF^blockclength$, and let $alpha in FF$ be an MCA-bad field element. We say that a codeword $c in cal(C)$ is an #emph[$alpha$-pretender] if, intuitively speaking, it is a witness to the failing of the MCA property for $alpha$. Formally, $c$ is an $alpha$-pretender if $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$ and $c$ agree on a set $S subset [blockclength]$ of size $|S| ≥ (1-delta) dot blockclength$ and $(u_1,u_2)$ does not have CA with $cal(C)$ over $S$ up to $s$ positions.
// ]
// 
//
// 

The code $cal(C)$ is said to have #emph[$delta$-Mutual Correlated Agreement (MCA)] with respect to $cal(D)$, for the maps $theta_1, theta_2$, with error $epsilon$, if for any two words $u_1,u_2 in FF^blockclength$, there are at most $epsilon dot |FF|$ field elements that are MCA-bad with respect to $cal(D)$. When $cal(D) = interleavedcode(2)$ this is the standard notion of MCA, and we simply say that $cal(C)$ has $delta$-MCA error $epsilon$. When $s ≥ 1$ we speak of $delta$-MCA #emph[with agreement loss $s$].
]<d:pretender>




Fix a zero-evader $(φ_z)_(z ∈ 𝒵)$  (cf. Section @s:zero_evaders), i.e.  a family of linear maps $phi_z : FF^codedim -> FF^numsamples$, with error bound $ε$.  Abusing the notation, we also define $phi_z$ on $cal(C)$ by letting $phi_z  (Enc_cal(C)(vb(w))) := phi_z (vb(w))$. Since $Enc_cal(C)$ is linear and injective, $phi_z$ is linear on $cal(C)$ and $Pr_(z <- Z)[phi_z (c) =0] ≤ epsilon$ for all nonzero codeword $c$.

Let $𝐛_(1), 𝐛_(2) ∈ 𝔽^numsamples$, $vb(v)_1, vb(v)_2 in FF^codedim$ and $mu in FF$. For intuition, for an honest prover, $𝐛_1, 𝐛_2$ will be the values $φ_z (c_1), φ_z (c_2)$ (for $z in cal(Z)$ sampled by the verifier), where $c_1, c_2 ∈ 𝒞$ are two codewords that are $δ$-close to $u_1$  and $u_2$; and $vb(v)_1, vb(v)_2, mu$ determine a linear constraint on $c_1, c_2$, namely
$
  langle c_1, vb(v)_1rangle + langle c_2, vb(v)_2 rangle = mu 
$<e:linear_claim>
where given a codeword $c = Enc_cal(C)(vb(w))$ and a vector $vb(v) in FF^codedim$, we define $langle c, vb(v) rangle := langle vb(w), vb(v) rangle$.
We call $(vb(v)_1, vb(v)_2)$ the #emph[linear constraint weights].

Looking ahead, modern IOPP designs @whir@ligerito@zook prove, together with proximity claims, linear constraints as @e:linear_claim. Such constraint is proved by integrating sumcheck into the IOPP. For the sumcheck protocol, the first prover message is  the quadratic polynomial 
$
h(X)= langle c_X, vb(v)_X rangle = sum_(vb(b) in {0,1}^(log codedim)) MLE[(vb(c)_1,vb(c)_2)](X, vb(b)) dot MLE[(vb(v)_1,vb(v)_2)](X, vb(b))  in FF[X] 
$ (with $theta_1(X)=(1-X)$ and $theta_2(X)=X$, and where $vb(c)_i in FF^codedim$ are such that $Enc_(cal(C))(vb(c)_i) = c_i$, for $i=1,2$).  

 In our framework (see Section @s:BEEP_IOR), after the verifier sends $z in cal(Z)$, the prover sends $h$ together with $vb(b)_1=φ_z (c_1), vb(b)_2=φ_z (c_2)$, right after the verifier samples and sends $z in cal(Z)$. Accordingly, we call
$
  (vb(b)_1, vb(b)_2, h) in FF^numsamples times FF^numsamples times FF^(<3)[X]
$
a #emph[reply].



#definition[Constrained codes][
  Let $z in cal(Z)$, let $vb(v)_1, vb(v)_2 in FF^codedim$ be linear constraint weights, and let $(vb(b)_1, vb(b)_2, h) in FF^numsamples times FF^numsamples times FF^(<3)[X]$ be a reply. We call $ctt := (z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$ a  #emph[constraint]. Define the following #emph[constrained code:]
  $
  interleavedcode(2)_ctt := lr({(c_1, c_2) in interleavedcode(2) mid(|) cases(delim: #none, phi_z (c_1) = vb(b)_1,\  phi_z (c_2) = vb(b)_2, \ langle c_X\, vb(v)_X rangle = h(X))}) .
  $
]<d:constrained_code>




#definition[Consistency, pretenders, and DEEP-MCA-bad challenges][
 Let $ctt = (z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$ be a constraint (@d:constrained_code). Let $alpha in FF$ and $c in cal(C)$. We say that $(alpha, c)$ is #emph[consistent] with $ctt$ if
    $
      phi_z (c) = vb(b)_alpha quad "and" quad langle c, vb(v)_alpha rangle = h(alpha).
    $
  Note that if $c = c_alpha$ for $(c_1, c_2) in interleavedcode(2)_ctt$, then $(alpha, c)$ is consistent for all $alpha$.
  
  
  
  When $alpha in FF$ is MCA-bad with respect to $interleavedcode(2)_ctt$ and there is an $alpha$-pretender $c$ (with respect to $interleavedcode(2)_ctt$) such that $(alpha, c)$ is consistent, we say $alpha$ is a #emph[DEEP-MCA-bad challenge] (with respect to $z$, $vb(v)_1, vb(v)_2$, $vb(b)_1, vb(b)_2, h$ and $u_1, u_2$). We call such a codeword $c$ a #emph[consistent $alpha$-pretender].
 ]<d:bad_challenge>

When we speak of MCA-bad challenges $alpha$ and we do not specify $cal(D)$, we mean that $alpha$ is MCA-bad with respect to the constrained code $interleavedcode(2)_ctt$ of the constraint $ctt$ under consideration (@d:constrained_code). Otherwise we specify $cal(D)$, e.g. we say that $alpha$ is MCA-bad with respect to $interleavedcode(2)$, which in this case corresponds to the standard notion of MCA-bad challenge.



== Most out of domain samples admit few DEEP-MCA-bad challenges<s:main_thm>

We are now ready to state and prove the rigorous version of @t:main_thm_informal.


#theorem[For most $z ∈ 𝒵$, there are few DEEP-MCA-bad challenges $alpha in FF$][
  Let $delta in (0,1)$  and let $L$ be such that  $cal(C)$ is $(delta, L)$-list decodable.
  Let $u_1, u_2 in FF^blockclength$ be two words, and let $(φ_z)_(z ∈ 𝒵)$ be a zero evader with error $epsilon_(sans("evader"))$.

  For each $z ∈ cal(Z)_(sans("evader"))$ and each constraint $ctt = (z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$ (@d:constrained_code), let $A_ctt subset FF$ be the set of the DEEP-MCA-bad challenges with respect to $ctt$ and $u_1, u_2$ (@d:bad_challenge). For fixed $z, u_1, u_2$, let $ctt^*$ be  a constraint $ctt$ such that $|A_(ctt^*)|$ is maximal, and denote $A_z := A_(ctt^*)$. Let $s ≥ 0$ be the agreement loss, and let
  $
    N := max lr(( 2, thick 1 + (delta dot blockclength) / (s+1) )).
  $

  Then for any $t ≥ N + 1$,
  $
    Pr_(z ← cal(Z)_(sans("evader")))[ abs(A_(z)) ≥ t] ≤ ((|FF| dot L)^3 dot epsilon_(sans("evader"))) / (t dot (t-1) dot (t- N))
  $<e:beep_bound>
  //
   Moreover, assume that $cal(C)$ has $delta$-MCA error $epsilon_(sans("MCA"))$ (with agreement loss $s$, or without it), that $delta + s\/blockclength < hamming(cal(C))$, and let $L_(equiv 2)$ be such that $interleavedcode(2)$ is $(delta + s\/blockclength, L_(equiv 2))$-list decodable (cf. Section @s:linear_codes). Then for any $t ≥ N + 1$,
  $
    Pr_(z ← cal(Z)_(sans("evader")))[ abs(A_(z)) ≥ t + 2 dot L_(equiv 2)] ≤ ((epsilon_(sans("MCA")) dot |FF| dot L)^3 dot epsilon_(sans("evader"))) / (t dot (t-1) dot (t-N)).
  $<e:beep_bound_mca>
]<t:main_thm>

#albert-postponable[We should aim to allowsel a skimmer to understand or guess what the theorem says in a more self-contained way. Also we should provide an example of $epsilon_(sans("evader"))$.]

#remark[Using @t:main_thm to replace the MCA error with the list decodability size in code-based PCS][ Looking ahead, we will use this result as follows: before performing the fold of two words during a code-based PCS, we have the verifier sample an element $z in cal(Z)$, and the prover replies with $vb(b)_1, vb(b)_2 in FF^numsamples$, supposedly the evaluations on $evalmap_z$ of the two words (which are supposedly codewords $c_1, c_2 in cal(C)$). If $c_1, c_2$ are subject to some linear constraint, the prover sends as well a sumcheck polynomial $h(X)$ (as defined above).  Now, due to @t:main_thm, with high probability over $z$, there are very few DEEP-MCA-bad challenges $alpha in FF$ with respect to $(u_1, u_2)$ and $sans(ctt)=(z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$. In that case, folding becomes sound by standard arguments about folding constrained codes (see Section @s:BEEP_IOR for all the details), even if  the code $cal(C)$ is not known to possess (or is known to not possess) MCA at the proximity parameter $delta$ used by the PCS. We formalize this intuition in Section @s:BEEP_fold. ]<r:using_main_thm>




//  @t:main_thm bounds more folding challenges than @t:main_thm_informal, which is about the MCA-bad ones that have a consistent pretender. A folding challenge is also bad when $u_1, u_2$ agree with pairs of codewords on the set $S$, but none of these pairs matches the reply. For the values $vb(b)_1, vb(b)_2$ of the zero evader, this stronger conclusion already appears in the concurrent work @revisited (see @revisited[Lemma 3.3], which also has an agreement loss). Here the reply additionally has the polynomial $h$ of a sumcheck round. This way, the pair of codewords that we obtain also satisfies the linear claim that is being folded.

//  The polynomial $h$ is the reason for the maximum with $2$ in the definition of $N$. A pair of codewords $(c_1, c_2)$ with $phi_z (c_1) = vb(b)_1$, $phi_z (c_2) = vb(b)_2$ and $langle c_X, vb(v)_X rangle != h(X)$ does not match the reply, and $(alpha, c_alpha)$ may be consistent for up to two folding challenges $alpha$, i.e. for the roots of $langle c_X, vb(v)_X rangle - h(X)$.

 //  We also note that @e:beep_bound is about all the linear claims and all the replies at once, for two words $u_1, u_2$ that are fixed before $z$ is sampled. In particular, the linear claim $vb(v)_1, vb(v)_2$ does not need to be fixed before $z$ is sampled. We use this in Section @s:BEEP_fold, where the linear claim of a fold is determined after $z$ is sampled.

 // Finally, we comment on the term $2 dot L_(equiv 2)$ in the second part of @t:main_thm. A $delta$-MCA error only limits the number of MCA-bad elements, and the bad folding challenges of the second kind do not need to be MCA-bad. For example, let $u_1, u_2$ be codewords, so that no field element is MCA-bad. Consider the reply with $vb(b)_1 = phi_z (u_1)$, $vb(b)_2 = phi_z (u_2)$ and $h(X) = langle c_X, vb(v)_X rangle + (X - alpha_1) dot (X - alpha_2)$, where $(c_1, c_2) = (u_1, u_2)$ and $alpha_1, alpha_2 in FF$. If $s < hamming(cal(C)) dot blockclength$, then $alpha_1$ and $alpha_2$ are bad folding challenges, for every $z$. Because of this, in the second part of @t:main_thm the smaller factor accounts for the bad folding challenges that are MCA-bad, and the rest of them are bounded with a list size (@l:bad_not_mca).
//]<r:matching_reply>
// ]



We proceed to prove @t:main_thm. We assume the notation of its hypothesis. // We fix $vb(b)_1, vb(b)_2 in FF^numsamples$ and show that $Pr_(z <- cal(Z)) sans("Pr")[ |A_(z,vb(b)_1, vb(b)_2)|≥ t ]$ is at most the right-hand side of @e:beep_bound. This implies that $Pr_(z <- cal(Z)) sans("Pr")[ max_(vb(b)_1, vb(b)_2 in FF^numsamples) |A_(z,vb(b)_1, vb(b)_2)| ≥ t ]$ satisfies the same bound.

#let lmap = $theta$
#let linfuns = $cal(L)^(1)[FF arrow cal(C)]$
#let im = math.sans("Graph")



#definition[Parameterized lines][We let $linfuns$ be the set of all linear maps $lmap: FF arrow cal(C)$, so that $lmap(alpha) = c_(theta,1) + alpha dot c_(theta,2)$ for some codewords $c_(theta,1), c_(theta,2) in cal(C)$.  Given $lmap in linfuns$, we let $im(lmap)= {(alpha, theta(alpha)) | alpha in FF} subset FF times cal(C)$ and we call $im(lmap)$ a #emph[parameterized line in $cal(C)$].]

//Let $c_1, c_2 in cal(C)$ be two (not necessarily distinct) codewords. The  #emph[line] in $cal(C)$ spanned by  $c_1,c_2$  is the set $cal(C)_(c_1,c_2):={c_1 + alpha dot c_2 | alpha in FF}$.  // Given a MCA-bad $alpha in FF$ and an $alpha$-pretender (w.r.t. $(u_1,u_2)$) $c in cal(C)$, we say $c$ is in the



The following result is folklore when $s=0$, see also @revisited for $s>0$.


#lemma[A parameterized line contains few pretenders][
 Let $u_1,u_2 in FF^blockclength$ be two words, and let $lmap in linfuns$. Let $c_1, c_2 in cal(C)$ be the two codewords such that $lmap(alpha) = theta_1(alpha) dot c_1 + theta_2(alpha) dot c_2$ for all $alpha in FF$ (they exist and are unique because $a_1 dot d_2 != a_2 dot d_1$). Let $cal(D) subset interleavedcode(2)$ be such that $(c_1, c_2) in cal(D)$, and let $A_(lmap)^(sans("pret")) subset FF$ be the set of all field elements $alpha in FF$ such that the codeword $lmap(alpha) in cal(C)$ is an $alpha$-pretender with respect to $u_1,u_2$ and $cal(D)$ (@d:pretender). Then
  $|A_(lmap)^(sans("pret"))| ≤ 1 + delta dot blockclength \/ (s+1).
  $
]<l:few_bad_points_on_line>
#proof[
  Since $a_1 dot d_2 != a_2 dot d_1$, there exist codewords $c_1, c_2 in cal(C)$ such that $lmap(alpha) = theta_1(alpha) dot c_1 + theta_2(alpha) dot c_2$ for all $alpha in FF$ (they are the solution to the system $a_1 dot c_1 + a_2 dot c_2 = c_(lmap,1)$, $d_1 dot c_1 + d_2 dot c_2 = c_(lmap,2)$). Let $D subset [blockclength]$ be the set
  $
  D := {x in [blockclength] | u_1(x) != c_1(x) " or " u_2(x) != c_2(x)}.
  $
  Let $alpha in A_lmap^(sans("pret"))$, and let $S_alpha subset [blockclength]$ be a set as in @d:pretender. That is, $|S_alpha| ≥ (1-delta) dot blockclength$, the codeword $lmap(alpha)$ agrees with $u_alpha$ on $S_alpha$, and $(u_1,u_2)$ does not have Correlated Agreement with $cal(D)$ over $S_alpha$ up to $s$ positions. Since $(c_1, c_2) in cal(D)$, the pair $(u_1,u_2)$ does not agree with $(c_1,c_2)$ on any subset of $S_alpha$ with at least $|S_alpha| - s$ elements. Now, $u_1$ and $u_2$ agree with $c_1$ and $c_2$ on $S_alpha \\ D$. Hence $|S_alpha \\ D| < |S_alpha| - s$, i.e. $|S_alpha inter D| ≥ s+1$.

  We claim that for every distinct $alpha, alpha' in A_lmap^(sans("pret"))$ we have $(S_alpha inter D) inter (S_(alpha') inter D) = emptyset$. Indeed, assume to the contrary that $x in [blockclength]$ belongs to such set. Then $theta_1(alpha) dot u_1(x) + theta_2(alpha) dot u_2(x)= theta_1(alpha) dot c_1(x) + theta_2(alpha) dot c_2(x)$ and $theta_1(alpha') dot u_1(x) + theta_2(alpha') dot u_2(x)= theta_1(alpha') dot c_1(x) + theta_2(alpha') dot c_2(x)$. Since $alpha != alpha'$, the vectors $(theta_1(alpha), theta_2(alpha))$ and $(theta_1(alpha'), theta_2(alpha'))$ are linearly independent, and so we obtain $u_1(x)=c_1(x)$ and $u_2(x)=c_2(x)$, contradicting the fact that $x in D$, and thus proving the claim.

  This immediately implies that $(s+1) dot |A_lmap^(sans("pret"))| ≤ |D|$, since each set $S_alpha$ contains at least $s+1$ elements of $D$, and the sets $S_alpha inter D$ are pairwise disjoint. Now if $|D|≤ delta dot blockclength + s + 1$ we are done, since then $|A_lmap^(sans("pret"))| ≤ |D| \/ (s+1) ≤ 1 + delta dot blockclength \/ (s+1)$. Hence assume this is not the case.

  Since $|S_alpha| ≥ (1-delta) dot blockclength$ and $S_alpha = (S_alpha inter D) union (S_alpha \\ D)$, we obtain  $|S_alpha inter D| ≥ (1-delta) dot blockclength - |S_alpha \\ D|  ≥ (1-delta) dot blockclength - |[blockclength] \\ D| = |D| - delta dot blockclength$. Now since the sets $S_alpha inter D$ are pairwise disjoint and contained in $D$,
  $
  |A_lmap^(sans("pret"))|dot (|D| - delta dot blockclength) ≤ lr(|union.big_(alpha in A_lmap^(sans("pret"))) (S_alpha inter D)|)  ≤ |D|.
  $
  Since we assumed $|D|> delta dot blockclength + s + 1$, the factor $(|D| - delta dot blockclength)$ is positive.  Dividing by it and using the inequality on $|D|$ again:
  $
  |A_lmap^(sans("pret"))| ≤ frac(|D|,|D|-delta dot blockclength) = 1 + frac(delta dot blockclength, |D|- delta dot blockclength) < 1 + frac(delta dot blockclength, s+1),
  $
  as required.
]

We now deduce the analogous statement for the consistent pretenders of @d:bad_challenge, i.e. for the ones that are defined with respect to a constraint $ctt$.

#lemma[A parameterized line contains at most $N$ consistent pretenders, for any constraint][
  Let $u_1,u_2 in FF^blockclength$ be two words, and let $ctt = (z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$ be a constraint. Let $lmap in linfuns$. Then there are at most $N$ elements $alpha in FF$ such that the codeword $lmap(alpha)$ is a consistent $alpha$-pretender (with respect to $u_1, u_2$ and $interleavedcode(2)_ctt$), where $N = max(2, thick 1 + delta dot blockclength \/ (s+1))$ is as in @t:main_thm.
]<l:pretenders_on_line>
#proof[
  Let $c_1, c_2 in cal(C)$ be the two codewords such that $lmap(alpha) = theta_1(alpha) dot c_1 + theta_2(alpha) dot c_2$ for all $alpha in FF$, as in @l:few_bad_points_on_line. That is, $lmap(alpha) = c_alpha$ for all $alpha in FF$. Let $vb(e)_i := phi_z (c_i) - vb(b)_i$ for $i=1,2$. We distinguish three cases.
  
  First, assume that $vb(e)_1 = vb(e)_2 = vb(0)$ and that $langle c_X, vb(v)_X rangle = h(X)$, i.e. that $(c_1, c_2) in interleavedcode(2)_ctt$. If $lmap(alpha)$ is a consistent $alpha$-pretender, then in particular it is an $alpha$-pretender with respect to $u_1, u_2$ and $interleavedcode(2)_ctt$. Because of this, by @l:few_bad_points_on_line with $cal(D) = interleavedcode(2)_ctt$, there are at most $1 + delta dot blockclength \/ (s+1)$ such $alpha$.

  Now assume that $vb(e)_1 = vb(e)_2 = vb(0)$ and that $langle c_X, vb(v)_X rangle != h(X)$. Let $alpha in FF$ be such that $lmap(alpha)$ is a consistent $alpha$-pretender. Then $(alpha, c_alpha)$ is consistent, and so $langle c_alpha, vb(v)_alpha rangle = h(alpha)$. That is, $alpha$ is a root of the polynomial $langle c_X, vb(v)_X rangle - h(X)$, which is nonzero and has degree at most $2$. Hence there are at most $2$ such $alpha$.

  Finally, assume that $vb(e)_1$ and $vb(e)_2$ are not both zero. Let $alpha in FF$ be such that $lmap(alpha)$ is a consistent $alpha$-pretender. Then $(alpha, c_alpha)$ is consistent, and so $phi_z (c_alpha) = vb(b)_alpha$, i.e. $theta_1(alpha) dot vb(e)_1 + theta_2(alpha) dot vb(e)_2 = vb(0)$. If this holds for two distinct $alpha, alpha' in FF$ then, since the vectors $(theta_1(alpha), theta_2(alpha))$ and $(theta_1(alpha'), theta_2(alpha'))$ are linearly independent, we obtain $vb(e)_1 = vb(e)_2 = vb(0)$, a contradiction. This means that there is at most one such $alpha$.

  In the three cases above there are at most $N$ such elements $alpha$, as required.
]

Given two codewords $c_1,c_2 in cal(C)$, we let $lmap_(c_1,c_2):FF arrow cal(C)$ be the linear map from $linfuns$ defined as $lmap_(c_1,c_2)(alpha)=c_1+alpha dot c_2$. The following is an elementary characterization of colinearity:

#lemma[Colinearity of codewords][Let $(alpha_i, v_i)_(i in [3]) in (FF times cal(C))^3$ with $alpha_1, alpha_2, alpha_3$ pairwise distinct. Then the three tuples $(alpha_i, v_i)_(i in [3])$  belong to the same parameterized line (i.e. there exists $lmap in linfuns$ such that $(alpha_i, v_i)in im(lmap)$ for all $i in [3]$) if and only if
$
U((alpha_i, v_i)_(i in [3])) := (alpha_3 -alpha_1) dot (v_2 - v_1) - (alpha_2 -alpha_1) dot (v_3-v_1) = 0,
$
//
// Moreover, if $U((alpha_i, v_i)_(i in [3])) =0$, then $v_1, v_2, v_3$ belong to the line spanned by $c_1 = v_1$ and $c_2 = (v_2 -v_1)/(alpha_2 -alpha_1)$, and $v_3 = c_1 + (alpha_3- alpha_1) dot c_2$
]<l:colinear>

#proof[
  Assume $(alpha_i, v_i) in im(lmap_(c_1,c_2))$ for some $c_1,c_2in cal(C)$. Then $v_i = c_1 + alpha_i dot c_2$ for all $i=1,2,3$. Now $v_2-v_1 = (alpha_2-alpha_1) dot c_2$ and $v_3-v_1 = (alpha_3-alpha_1) dot c_2$. Plugging this into the definition of $U((alpha_i, v_i)_(i in [3]))$ yields $U((alpha_i, v_i)_(i in [3]))=0$.

  Conversely, assume $U((alpha_i, v_i)_(i in [3]))=0$, so that $(v_2-v_1)/(alpha_2-alpha_1) = (v_3-v_1)/(alpha_3-alpha_1)$. Then taking $c_2 = (v_2-v_1)/(alpha_2 - alpha_1)$ and $c_1= v_1 - alpha_1 dot c_2$ we have $v_1 = c_1 + alpha_1 dot c_2$, $v_2 = v_1 + (alpha_2-alpha_1)dot c_2 = c_1 + alpha_2 dot c_2$ and  $v_3 = v_1 + (alpha_3-alpha_1)dot c_2 = c_1 + alpha_3 dot c_2$, and so $(alpha_i, v_i) in im(lmap_(c_1,c_2))$ for all $i in [3]$.
]

Note that, for any $(alpha_i, v_i)_(i in [3]) in (FF times cal(C))^3$, the element $U((alpha_i, v_i)_(i in [3]))$ is a codeword from $cal(C)$.



#lemma[$U((alpha_i, v_i)_(i in [3]))$ vanishes under $evalmap_z$  for consistent $vb(alpha)$][
  Let $z ∈ 𝒵$, let $vb(b)_1, vb(b)_2 in FF^numsamples$, and  let $(alpha_i,v_i)_(i in [3]) in (FF times cal(C))^3$   be such that $evalmap_z (v_i) = theta_1(alpha_i) dot vb(b)_1 + theta_2(alpha_i) dot vb(b)_2$ for each $i=1,2,3$ (this is the first of the two conditions of consistency in @d:bad_challenge). Then
  $
  evalmap_z (U((alpha_i, v_i)_(i in [3]))) = 𝟎
  $
]<l:colinear_zero>
#proof[
  It follows by direct evaluation, using the linearity of $evalmap_z$ and the assumption that $evalmap_z (v_i) = theta_1(alpha_i) dot 𝐛_1 + theta_2(alpha_i) dot 𝐛_2$ for $i=1,2,3$. Writing $theta_j (alpha) = a_j + alpha dot d_j$ and $𝐛' := d_1 dot 𝐛_1 + d_2 dot 𝐛_2$, this gives $evalmap_z (v_i) - evalmap_z (v_1) = (alpha_i - alpha_1) dot 𝐛'$ for $i=2,3$, and so:
  $
     evalmap_z (U((alpha_i, v_i)_(i in [3]))) &=
     (alpha_3-alpha_1) dot (evalmap_z (v_2) - evalmap_z (v_1))-(alpha_2-alpha_1) dot (evalmap_z (v_3) - evalmap_z (v_1)),\
     &= (alpha_3-alpha_1) dot (alpha_2-alpha_1) dot 𝐛' - (alpha_2-alpha_1) dot (alpha_3-alpha_1) dot 𝐛' = 𝟎,
  $
  as required.
]

Let $P subset FF times cal(C)$ be the set of all tuples $(alpha, c)$ such that $c$ is $delta$-close to $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$, and let $P^(sans("MCA")) subset P$  be the set of those tuples for which $alpha$ is MCA-bad with respect to $interleavedcode(2)$. Let $z ∈ 𝒵$,  and let $T_z$ be the set of triples $(alpha_i, v_i)_(i in [3]) in P^3$ such that: 1) $evalmap_z (U((alpha_i, v_i)_(i in [3]))) = vb(0)$; 2) $U((alpha_i, v_i)_(i in [3])) != 0$; and 3) $alpha_i != alpha_j$ for all $1 ≤ i <j≤3$. We also let $T_z^(sans("MCA")) := T_z inter (P^(sans("MCA")))^3$.

By @l:pretenders_on_line, a parameterized line in $cal(C)$ contains few points $(alpha, c) in FF times cal(C)$ with $c$ being a consistent $alpha$-pretender. On the other hand, for every $alpha in A_z$,  there exists a consistent $alpha$-pretender $c in cal(C)$, by @d:bad_challenge. Hence, intuitively, if $|A_z|$ is large, then there are many triples $(alpha_i, c_i)_i$ that are not colinear, and so  we expect $|T_z|$ to be large too. We formalize this intuition in the next result.

#lemma[Bounding $|A_z|^3$ with $|T_z|$][
  Let $z ∈ 𝒵$ and let $T_z$ and $T_z^(sans("MCA"))$ be defined as above, and let $N$ be as in @t:main_thm. Then
  $
    |A_z| dot (|A_z| -1) dot (|A_z| - N) ≤ |T_z|.
  $
  Moreover, let $A^(sans("MCA"))_z subset A_z$ be the set of $alpha in A_z$ that are MCA-bad with respect to $interleavedcode(2)$. Then $|A^(sans("MCA"))_z| dot (|A^(sans("MCA"))_z| - 1) dot (|A^(sans("MCA"))_z| - N) ≤ |T_z^(sans("MCA"))|$.
]<l:third_moment_bound>
#proof[
   We prove the two inequalities at the same time. Let $ctt = (z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$ be a constraint such that $A_z = A_ctt$. For each $alpha in A_z$, fix a consistent $alpha$-pretender $c_alpha in cal(C)$ with respect to $interleavedcode(2)_ctt$, which exists by @d:bad_challenge. In this proof $c_alpha$ denotes this codeword, and not the fold of a pair of codewords. Let $Y = {(alpha, c_alpha) | alpha in A_z}$ and note that $|Y|=|A_z|$ and $Y subset P$, since a consistent $alpha$-pretender agrees with $u_alpha$ on at least $(1-delta) dot blockclength$ positions. For the second inequality we also let $Y^(sans("MCA")) := {(alpha, c_alpha) | alpha in A^(sans("MCA"))_z} subset Y$, so that $|Y^(sans("MCA"))| = |A^(sans("MCA"))_z|$ and, by the definition of $A^(sans("MCA"))_z$, $Y^(sans("MCA")) subset P^(sans("MCA"))$.
  Let $(alpha_i, c_alpha_i)_(i in [3]) in Y^3$ be a triple with $alpha_i != alpha_j$ for all $i !=j$. Each tuple $(alpha_i, c_alpha_i)$ is consistent, and so $evalmap_z (c_alpha_i) = theta_1(alpha_i) dot vb(b)_1 + theta_2(alpha_i) dot vb(b)_2$. Then, by @l:colinear_zero, the triple satisfies Condition 1 in the definition of $T_z$. It also satisfies Condition 3. Hence it suffices  to lower bound the number of such triples for which $U((alpha_i, c_alpha_i)_(i in [3])) != 0$.

  We claim that for every pair $(alpha, v), (alpha',v') in FF times cal(C)$ with $alpha != alpha'$, there exists a unique $lmap in linfuns$ such that $(alpha,v)$ and $(alpha',v')$ both belong to $im(lmap)$.  Indeed, let $c_2 = (v - v')/(alpha - alpha') in cal(C)$ and $c_1=v - alpha dot c_2$. Now $v = c_1 + alpha dot c_2$, and $c_1 + alpha' dot c_2 = v - alpha dot c_2 + alpha' dot c_2 = v'$, hence $(alpha,v)$ and $(alpha',v')$ both belong to $im(theta_(c_1,c_2))$. On the other hand, if $theta_(v_1,v_2)(alpha)=v$ and $theta_(v_1,v_2)(alpha')=v'$ for some $v_1,v_2 in cal(C)$, then
  $
    v = v_1 + alpha dot v_2, quad quad
    v'= v_1 + alpha' dot v_2
  $
  Subtracting, $(v - v')/ (alpha-alpha') = v_2 = c_2$, and then $v_1 = v - alpha dot v_2= v - alpha dot c_2 = c_1$, hence $theta_(v_1,v_2)=theta_(c_1,c_2)$, completing the proof of the claim.

   There are exactly  $|A_z| dot (|A_z|-1)$  pairs $(alpha_1,c_alpha_1), (alpha_2,c_alpha_2) in Y$ with $alpha_1 != alpha_2$. Similarly, there are $|A^(sans("MCA"))_z| dot (|A^(sans("MCA"))_z| - 1)$ pairs   $(alpha_1,c_alpha_1), (alpha_2,c_alpha_2) in Y^(sans("MCA"))$. Fixing such $(alpha_1,c_alpha_1), (alpha_2,c_alpha_2) in Y$, let $lmap in linfuns$ be the unique map such that both tuples belong to $im(lmap)$ (see the claim above). Then, by @l:pretenders_on_line,  there are at most $N$ pairs $(alpha_3, c_alpha_3) in Y$ belonging to the parameterized line $im(lmap)$, since for each of them the codeword $lmap(alpha_3) = c_alpha_3$ is a consistent $alpha_3$-pretender. Hence there are at least $|A_z| - N$ tuples $(alpha_3, c_alpha_3) in Y$ that do not belong to  $im(lmap)$, and at least $|A^(sans("MCA"))_z| - N$ of them are in $Y^(sans("MCA"))$.  Each of them satisfies $alpha_3 != alpha_1$ and $alpha_3 != alpha_2$, because otherwise, by definition of $Y$, $(alpha_3, c_alpha_3)$ would be either $(alpha_1, c_alpha_1)$ or $(alpha_2, c_alpha_2)$, and these two tuples belong to $im(lmap)$.


    Overall, there are at least $|A_z| dot (|A_z|-1) dot (|A_z| - N)$ triples $(alpha_i, c_alpha_i)_(i in [3]) in Y^3$ with $alpha_i != alpha_j$ for all $i!= j$,  such that $(alpha_3, c_alpha_3)$ does not belong to the unique parameterized line containing $(alpha_1, c_alpha_1)$ and $(alpha_2, c_alpha_2)$, and at least $|A^(sans("MCA"))_z| dot (|A^(sans("MCA"))_z| - 1) dot (|A^(sans("MCA"))_z| - N)$ of them belong to $(Y^(sans("MCA")))^3$. By  @l:colinear, for such triple we have $U((alpha_i, c_alpha_i)_(i in [3])) != 0$. The two inequalities then follow, since, as we discussed before, $T_z$ contains all the triples $(alpha_i, c_alpha_i)_(i in [3]) in Y^3$ with $alpha_i != alpha_j$ for all $i!=j$ such that $U((alpha_i, c_alpha_i)_(i in [3])) != 0$, and $T_z^(sans("MCA")) = T_z inter (P^(sans("MCA")))^3$ contains those of them that belong to $(Y^(sans("MCA")))^3$.
]

For the second part of @t:main_thm we also need to bound the number of DEEP-MCA-bad challenges that are not MCA-bad with respect to $interleavedcode(2)$.

#lemma[DEEP-MCA-bad challenges that are not MCA-bad with respect to $interleavedcode(2)$][
  Assume that $delta + s\/blockclength < hamming(cal(C))$, and let $L_(equiv 2)$ be such that $interleavedcode(2)$ is $(delta + s\/blockclength, L_(equiv 2))$-list decodable. Let $ctt = (z, vb(v)_1, vb(v)_2, vb(b)_1, vb(b)_2, h)$ be a constraint. Then at most $2 dot L_(equiv 2)$ DEEP-MCA-bad challenges with respect to $ctt$ are not MCA-bad with respect to $interleavedcode(2)$.
]<l:bad_not_mca>
#proof[
  Let $W$ be the set of pairs of codewords with which $(u_1, u_2)$ agrees on a set with at least $(1-delta) dot blockclength - s$ elements. These are the codewords of $interleavedcode(2)$ that are $(delta + s\/blockclength)$-close to $(u_1, u_2)$, and so $|W| ≤ L_(equiv 2)$.

  Let $(c_1, c_2) in W$ be a pair that does not belong to $interleavedcode(2)_ctt$. Then $(alpha, c_alpha)$ is consistent for at most two $alpha in FF$. This is shown in the second and the third cases of the proof of @l:pretenders_on_line, which only use that $(alpha, c_alpha)$ is consistent.

  Now let $alpha$ be a DEEP-MCA-bad challenge that is not MCA-bad with respect to $interleavedcode(2)$, and let $c in cal(C)$ be a consistent $alpha$-pretender, with a set $S subset [blockclength]$ as in @d:pretender, for $cal(D) = interleavedcode(2)_ctt$. Since $c$ agrees with $u_alpha$ on $S$ and $alpha$ is not MCA-bad with respect to $interleavedcode(2)$, the pair $(u_1, u_2)$ has Correlated Agreement with $cal(C)$ over $S$ up to $s$ positions. That is, $(u_1, u_2)$ agrees with a pair of codewords $(c_1, c_2)$ on a set $S' subset S$ with $|S'| ≥ |S| - s$. Then $(c_1, c_2) in W$ and, since $(u_1, u_2)$ does not have Correlated Agreement with $interleavedcode(2)_ctt$ over $S$ up to $s$ positions, $(c_1, c_2) in.not interleavedcode(2)_ctt$. Now, $c$ and $c_alpha$ both agree with $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$ on $S'$, and $|S'| ≥ (1-delta) dot blockclength - s > (1 - hamming(cal(C))) dot blockclength$. Hence $c = c_alpha$, and so $(alpha, c_alpha)$ is consistent. By the previous paragraph, there are at most $2 dot |W| ≤ 2 dot L_(equiv 2)$ such $alpha$.
]

We are ready to prove @t:main_thm.

#proof[Proof of @t:main_thm][
   Let $cal(Z)_t subset cal(Z)$ be the set of all $z in cal(Z)$ such that $|A_z| ≥ t$ for all $z in cal(Z)_t$. Then by @l:third_moment_bound,
  $
  cases(delim: #none,
  sum_(z in cal(Z)_t) |T_z| &≥ sum_(z in cal(Z)_t) |A_z| dot (|A_z| -1) dot (|A_z| - N), &≥ t dot (t -1) dot (t - N) dot |cal(Z)_t|
  )
  $<e:proof_thm_1>
  For the second inequality we use that $|A_z| ≥ t > N ≥ 1$ for all $z in cal(Z)_t$, so that the three factors are positive.
  
  
  We now claim that
  $
  sum_(z in cal(Z)) |T_z| ≤ (|FF| dot L)^3 dot epsilon_(sans("evader")) dot |cal(Z)|,
  $<e:sum_Tz>
  and,  additionally that if $cal(C)$ has $delta$-MCA error $epsilon_(sans("MCA"))$ then the same holds for $T_z^(sans("MCA"))$ in place of $T_z$, with the factor $(|FF| dot L)^3$ in @e:sum_Tz replaced by
$(epsilon_(sans("MCA")) dot |FF| dot L)^3$.
  Indeed, recall that $P subset FF times cal(C)$ is the set of all tuples $(alpha, c)$ such that $c$ is $delta$-close to $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$. We  have $|P| ≤ |FF| dot L$,
  where the list size factor $L$ is due  to the fact that $cal(C)$ is $(delta, L)$-list decodable, and so, for each $alpha in FF$, there are at most $L$ codewords in $cal(C)$ that are $delta$-close to $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$. Additionally, we also have $|P^(sans("MCA"))| ≤ epsilon_(sans("MCA")) dot |FF| dot L$ if $cal(C)$ has $delta$-MCA error $epsilon_(sans("MCA"))$, since for $(alpha, c)$ to belong to $P^(sans("MCA"))$, we need $alpha$ to be an MCA-bad element with respect to $interleavedcode(2)$, and there are at most $epsilon_(sans("MCA")) dot |FF|$ such elements.

  Now,  let $(alpha_i, c_i)_(i in [3]) in P$ be such that $alpha_i != alpha_j$ for all $i!=j$ and $U((alpha_i, c_i)_(i in [3])) != 0$. Then if  $(alpha_i, c_i)_(i in [3]) in T_z$, by definition we have $evalmap_z (U((alpha_i, c_i)_(i in [3])))=0$. Then, since $0!=U((alpha_i, c_i)_(i in [3])) in cal(C)$, by the definition of zero evader there are at most $epsilon_(sans("evader")) dot |cal(Z)|$ elements $z in cal(Z)$ such that $evalmap_z (U((alpha_i, c_i)_(i in [3])))=0$. In other words, for every triple $(alpha_i, c_i)_(i in [3]) in P^3$ such that $alpha_i != alpha_j$ for all $i!=j$  and $U((alpha_i, c_i)_(i in [3])) != 0$,
  $
  lr(|{z in cal(Z) | (alpha_i, c_i)_i in T_z}|)≤ epsilon_(sans("evader")) dot |cal(Z)|.
  $
  For  the rest of triples $(alpha_i, c_i)_(i in [3]) in P^3$ the same inequality holds, since then we actually have $lr(|{z in cal(Z) | (alpha_i, c_i)_i in T_z}|)=0$.
   Now we obtain by double counting and using $T_z subset P^3$,
 $
&sum_(z in cal(Z)_t) |T_z| ≤ sum_(z in cal(Z)) |T_z| = lr(|{ (z,(alpha_i,c_i)_(i in [3])) in cal(Z) times P^3 mid(|) (alpha_i,c_i)_(i in [3]) in T_z}|)
\ &=sum_((alpha_i, c_i)_(i in [3]) in P^3) lr(|{z in cal(Z) mid(|) (alpha_i, c_i)_(i in [3]) in T_z}|) <= sum_((alpha_i, c_i)_(i in [3]) in P^3) epsilon dot |cal(Z)| <= (|FF| dot L)^3 dot epsilon_(sans("evader")) dot |cal(Z)|.
$<e:proof_thm_2> The first inequality is due to $cal(Z)_t subset cal(Z)$; the two equalities are the result of double counting, using that $T_z subset P^3$ for the first one, so that ${(z,(alpha_i,c_i)_(i in [3])) in cal(Z) times (FF times cal(C))^3 | (alpha_i,c_i)_(i in [3]) in T_z}={ (z,(alpha_i,c_i)_(i in [3])) in cal(Z) times P^3 mid(|) (alpha_i,c_i)_(i in [3]) in T_z}$; the second inequality is due to our previous bound; and the last inequality is due to our prior bound on $|P|$. This proves the first part of the claim. The second part follows from the same double counting, with $T_z^(sans("MCA"))$ and $P^(sans("MCA"))$ in place of $T_z$ and $P$.

Combining @e:proof_thm_1 and @e:proof_thm_2 we now obtain
  $
  t dot (t-1) dot (t - N) dot |cal(Z)_t| ≤ (|FF| dot L)^3 dot epsilon_(sans("evader")) dot |cal(Z)|
  $
  and, since $t > N$, both sides of the inequality are positive and then @e:beep_bound follows since $Pr_(z <- cal(Z))[ |A_z| ≥ t ] = |cal(Z)_t| \/ |cal(Z)|$.

  This proves the first part of the theorem. We now prove the second part. Assume that $cal(C)$ has $delta$-MCA error $epsilon_(sans("MCA"))$, and let $A^(sans("MCA"))_z$ be as in @l:third_moment_bound. The argument above, with $A^(sans("MCA"))_z$, $T_z^(sans("MCA"))$ and $P^(sans("MCA"))$ in place of $A_z$, $T_z$ and $P$, shows that
  $
    Pr_(z <- cal(Z))[ |A^(sans("MCA"))_z| ≥ t ] ≤ ((epsilon_(sans("MCA")) dot |FF| dot L)^3 dot epsilon_(sans("evader"))) / (t dot (t-1) dot (t-N)),
  $
  where we used the second inequality of @l:third_moment_bound in @e:proof_thm_1, and the second part of the claim above in place of @e:proof_thm_2.

  Assume now that $delta + s\/blockclength < hamming(cal(C))$ and that $interleavedcode(2)$ is $(delta + s\/blockclength, L_(equiv 2))$-list decodable. Let $z in cal(Z)$, and let $ctt$ be a constraint such that $A_ctt = A_z$. Now $A_z$ consists of two types of field elements: those that are MCA-bad with respect to $interleavedcode(2)$, i.e. those in $A^(sans("MCA"))_z$, and those that are not. By @l:bad_not_mca applied to $ctt$, there are at most $2 dot L_(equiv 2)$ elements of the second type.  Hence $|A_z| ≤ |A^(sans("MCA"))_z| + 2 dot L_(equiv 2)$. Because of this, if $|A_z| ≥ t + 2 dot L_(equiv 2)$ then $|A^(sans("MCA"))_z| ≥ t$, and @e:beep_bound_mca follows.
]



#remark[Multiple DEEP samples in the original DEEP work @deep][
   We consider the question of what would happen if in the original soundness analysis of @deep we increase the amount of DEEP samples, or, more generally, use an arbitrary zero evader. Upon inspecting the proofs of  @deep[Theorem 3 and Lemma 28]#footnote[In the eprint version of @deep, the corresponding results are Theorem 4.1 and Lemma 4.6], it is apparent that the proof can be  word-by-word generalized so as to use an abstract evader $(evalmap_z)_(z in cal(Z))$. However, the resulting error still requires a field of size $|FF| ≥ 2^(904)dot L^6$, when targeting $128$ bits of security (see our derivation below @e:original_deep_error). Indeed,  the only spot in the proofs of  @deep[Theorem 3 and Lemma 28] where the zero evader error $epsilon_(sans("evader"))$   plays a role is when concluding that, in their notation, if $(x_0, P_(x_0)(z)), (beta_0, P_(beta_0)(z)), (gamma, P_(gamma)(z))$ are colinear over $FF times FF$ for more $z$'s than $epsilon_(sans("evader")) dot |cal(Z)|$ (for @deep, this is simply $codedim$ in Theorem 3 and $sigma/N$ in Lemma 28), then $(x_0, P_(x_0)(X)), (beta_0, P_(beta_0)(X)), (gamma, P_(gamma)(X))$ are colinear over $FF times FF[X]$. With an abstract zero evader, the proofs of @deep[Theorem 3 and Lemma28] would then yield an error of
  $
  max(2 dot L dot lr(( epsilon_(sans("evader")) + epsilon  ))^(1/3), (4)/(epsilon^2 dot |FF|)).
  $
  The derivation below @e:original_deep_error does not use the term $codedim\/|FF|$, hence it applies as is.
]<r:original_deep_multiple_samples>

= An IOPP for constrained   codes  <s:BEEP_fold>

We now build an IOPP for constrained codes (see below). This IOPP does not require the underlying codes to have correlated agreement, nor to have polynomial list sizes $L$, e.g. in Section @s:BEEP_numbers we instantiate our scheme with $L=2^1000$ (among others).


Given a linear code $cal(C)' subset FF^(blockclength')$ with message space $FF^(codedim')$, we define the following relation, which we call a #emph[constrained code relation]:
$ cal(R)_(cal(C)') := lr({
    lr(( cases(delim: #none,
      bb(x) = (numconstraints, (mu_i, vb(v)_i)_(i in [numconstraints])) \,,
      bb(y) = f in FF^(blockclength')\,,
      bb(w) = vb(f) in FF^(codedim'),
    ) ))
    mid(|)
    cases(delim: #none,
     J in NN union {0}\,  ,  (mu_i, vb(v)_i) in FF times FF^(codedim') " for all"  i in [J] ,
      f = Enc_(cal(C)')(vb(f)) \,,
      lr(⟨vb(f), vb(v)_i ⟩) = mu_i "for all" i in [numconstraints],
    )
  }) . $
  Our goal is to build an IOPP for $cal(R)_(cal(C)')$. To do so,  we construct an IOR  from $cal(R)_(cal(C)_1)$ to $cal(R)_(cal(C)_2)$ for any two codes $cal(C)_1, cal(C)_2$ of dimensions $codedim dot k$ and $codedim$, respectively, for some $codedim$ and a power of two $k$.  Once such an IOR $Pi$ is constructed, one can compose $Pi$ with itself repeatedly (each time with a suitable choice of codes), until  instances are small enough for the verifier to check them itself. This yields an IOPP for $cal(R)_(cal(C)_1)$. Hence, it suffices to build the IOR $Pi$.
  
  




The resulting IOPP is similar to those of   WHIR @whir, Ligerito @ligerito, and  ZOOK paper @zook. The main differences of our IOPP with these are outlines in the introduction (Section @s:IOPP_intro)




== The  BEEP IOR<s:BEEP_IOR>


In this section we define the core scheme our IOPP is built upon (@c:BEEP). This is an Interactive Oracle Reduction (IOR) from $cal(R)_(hat(cal(C)))$ to $cal(R)_(cal(C))$, where $cal(C)$ a linear code of dimension $codedim$ and length $n$; and $hat(cal(C))$ a linear code of dimension $k dot codedim$ with $k$ a power of two.
  The structure of this IOR is as follows, first, it reduces   $cal(R)_(cal(C)_1)$  to  $cal(R)_(cal(C)_2^(equiv k))$ (Rounds 1 to 3), and then it reduces  $cal(R)_(cal(C)_2^(equiv k))$ to $cal(R)_(cal(C)_2)$ (the fold  and sumcheck rounds).

// In its basic form we have $hat(cal(C)) = interleavedcode(k)$, and the IOR folds the $k$ rows of the input oracle into one word. In general, the prover first sends a new oracle, which is supposedly the encoding with $interleavedcode(k)$ of the message of the input oracle (a "code switch" as in @whir@ligerito@blaze@zook), and then the $k$ rows of the new oracle are folded.

\
We assume the notation from Section @s:better_pretenders. Throughout this section, we fix the linear maps $theta_1, theta_2$ as $theta_1(alpha) = 1-alpha$ and $theta_2(alpha) = alpha$, so that  two words $u_1, u_2$ are folded as $(1-alpha) dot u_1 + alpha dot u_2$. These maps satisfy the assumption $a_1 dot d_2 != a_2 dot d_1$ made in Section @s:better_pretenders (where $theta_i (X)=a_i + d_i dot X$).


Let $interleavedcode(k) subset (FF^k)^blockclength$ be the $k$-interleaving of the code $cal(C)$. We think of codewords $f in cal(C)^(equiv k)$ as matrices of $k times blockclength$ field elements, where each row of the matrix is a codeword. We write the rows of $f$ as
$
f = (f_(1*), dots, f_(k*)) in cal(C)^k subset (FF^blockclength)^k, quad quad quad f_(i*) in cal(C) "for all" i in [k].
$
Similarly, we think of messages $vb(f)in FF^(k dot codedim)$ to be encoded with $interleavedcode(k)$ as $k times codedim$  matrices with rows $vb(f)_(1*), dots, vb(f)_(k*) in FF^codedim$.

 Let $r := log k$ be the number of folds. For $j in {0, dots, r}$ we let
$
cal(C)_j := interleavedcode(k\/2^j), quad quad codedim_j := (k\/2^j) dot codedim,
$
so that $cal(C)_j$ has dimension $codedim_j$, and $cal(C)_(j-1) = cal(C)_j^(equiv 2)$ for $j ≥ 1$. Given a message $vb(g) in FF^(codedim_(j-1))$, we write $vb(g)_(1*), vb(g)_(2*) in FF^(codedim_j)$ for its two halves, and similarly for words. That is, abusing the notation, $vb(g)_(1*)$ and $vb(g)_(2*)$ are the matrices formed by the first $k\/2^j$ rows and by the last $k\/2^j$ rows of $vb(g)$, respectively.

In @c:BEEP below, we look at a linear constraint $langle vb(f), vb(v) rangle = mu$ from $cal(R)_(interleavedcode(k))$ as a sumcheck claim for the product of the MLE's of $vb(f)$ and $vb(v)$, exploiting that
$
langle vb(f), vb(v) rangle = sum_(vb(b)in {0,1}^(log k+ log(codedim))) MLE(vb(f))(vb(b)) dot MLE(vb(v))(vb(b)).
$
where here we index the entries of the $k times codedim$ matrices $vb(f)$ and $vb(v)$ over the set ${0,1}^(log k+log codedim)$, so that the first bit in the index indicates the half of the matrix. This way $MLE(vb(f))(X, vb(Y)) = (1-X) dot MLE(vb(f)_(1*))(vb(Y)) + X dot MLE(vb(f)_(2*))(vb(Y))$, and similarly for $MLE[vb(v)](X, vb(Y))$, where $vb(Y)=(Y_1, dots, Y_(log k - 1 + log(codedim)))$.




#definition[Chain of zero evaders][
  A #emph[chain of zero evaders] consists of a finite non-empty set $cal(Z)$ and, for each $j in {0, dots, r}$, a zero evader $(φ^((j))_z)_(z in cal(Z))$ with $φ^((j))_z : FF^(codedim_j) -> FF^(numsamples_j)$, together with maps $psi_(j,z) : FF^(numsamples_j) times FF^(numsamples_j) -> FF^(numsamples_(j-1))$, for $j in [r]$ and $z in cal(Z)$, such that for all $vb(g) in FF^(codedim_(j-1))$,
  $
    φ^((j-1))_z (vb(g)) = psi_(j,z) lr(( φ^((j))_z (vb(g)_(1*)), thick φ^((j))_z (vb(g)_(2*)) )).
  $<e:chain_link>
  We call the maps $psi_(j,z)$ the #emph[zero evader link maps] of the chain.
]<d:evader_chain>

#example[The multilinear chain of zero evaders][
  Assume $codedim = 2^d$. Let $cal(Z) := (FF^(r+d))^numsamples$. Given $z = (vb(z)_1, dots, vb(z)_numsamples) in cal(Z)$, we write $vb(z)_i^((j)) in FF^(r-j+d)$ for the last $r-j+d$ entries of $vb(z)_i$, and we let
  $
    φ^((j))_z (vb(g)) := lr(( MLE(vb(g))(vb(z)_1^((j))), dots, MLE(vb(g))(vb(z)_numsamples^((j))) )) in FF^numsamples.
  $
  By the Schwartz-Zippel lemma, $(φ^((j))_z)_(z in cal(Z))$ is a zero evader with error $((r-j+d)\/|FF|)^numsamples$. For $vb(g) in FF^(codedim_(j-1))$ we have $MLE(vb(g))(X, vb(Y)) = (1-X) dot MLE(vb(g)_(1*))(vb(Y)) + X dot MLE(vb(g)_(2*))(vb(Y))$, and so @e:chain_link holds with
  $
    psi_(j,z)(vb(b), vb(b)') := lr(( (1 - z_(i,j)) dot b_i + z_(i,j) dot b'_i ))_(i in [numsamples]),
  $
  where $z_(i,j)$ is the $j$-th entry of $vb(z)_i$, i.e. the first entry of $vb(z)_i^((j-1))$. We call this chain the #emph[multilinear chain].
]<ex:chains>

#example[The univariate chain of zero evaders][
  Let $cal(Z) := FF^numsamples$. Given $z = (z_1, dots, z_numsamples) in cal(Z)$, we let $φ^((j))_z : FF^(codedim_j) -> FF^numsamples$ be the univariate zero evader of Section @s:zero_evaders on $z_1, dots, z_numsamples$, i.e.
  $
    φ^((j))_z (vb(g)) := lr(( P_vb(g) (z_1), dots, P_vb(g) (z_numsamples) )), quad quad P_vb(g) (X) := sum_(t in [codedim_j]) g_t dot X^(t-1),
  $
  where $g_1, dots, g_(codedim_j)$ are the entries of $vb(g)$, listed row by row. It has error $((codedim_j - 1)\/|FF|)^numsamples$. For $vb(g) in FF^(codedim_(j-1))$ we have $P_vb(g) (X) = P_(vb(g)_(1*)) (X) + X^(codedim_j) dot P_(vb(g)_(2*)) (X)$, and so @e:chain_link holds with
  $
    psi_(j,z)(vb(b), vb(b)') := lr(( b_i + z_i^(codedim_j) dot b'_i ))_(i in [numsamples]).
  $
]<ex:univariate_chain>


Below, we treat the linear maps $φ^((j))_z$ indistinctly as linear maps and matrices from $FF^(numsamples_j times codedim_j)$. We use the latter point of view to incorporate DEEP sample evaluation claims into the output of our IOR.

#construction[IOR from $cal(R)_(hat(cal(C)))$ to $cal(R)_(cal(C))$][
  *Parameters.* The code $cal(C)$; a power of two $k = 2^r$; a chain of zero evaders with zero evader maps $(φ^((j))_z)_(z in cal(Z))$ and  link maps $psi_(j,z)$; a linear code $hat(cal(C)) subset FF^(hat(blockclength))$ of dimension $k dot codedim$; a number of queries $Q ≥ 1$. We call $cal(Z)$ a set of DEEP sampling points.
  
  \ 
  *Inputs.* The prover and verifier receive as input $inp = (hat(numconstraints), (hat(mu)_i, hat(vb(v))_i)_(i in [hat(numconstraints)]))$, where $hat(numconstraints) ≥ 1$ and $(hat(mu)_i, hat(vb(v))_i) in FF times FF^(k dot codedim)$ for all $i in [hat(numconstraints)]$, and $oracle = hat(g) in FF^(hat(blockclength))$. The prover also receives $wit = vb(g) in FF^(k dot codedim)$ such that $(inp, oracle, wit) in$ $cal(R)_(hat(cal(C)))$.\
  \
  *Round 1 (New oracle (optional) and out of domain samples).* The prover sends a word $f in (FF^k)^blockclength$, supposedly $f = Enc_(interleavedcode(k))(vb(g))$. The verifier uniformly samples and sends $z in cal(Z)$. The prover replies with $vb(b)_0 in FF^(numsamples_0)$, supposedly $vb(b)_0 = φ^((0))_z (vb(g))$.

  If $hat(cal(C))=interleavedcode(k)$, then the prover can opt to not send $f$, since in this case $hat(g)$ is supposedly already $Enc_(interleavedcode(k))(vb(g))$. We then let $f := hat(g)$.\
  \
  *Round 2 (Queries (optional)).* The verifier uniformly samples and sends $x_1, dots, x_Q in [hat(blockclength)]$. If the prover is honest, then $vb(g)$ satisfies the following linear claims:
  $
    lr(⟨vb(g), hat(vb(v))_i⟩) = hat(mu)_i quad "for all" i in [hat(numconstraints)]\, quad  quad
    (M_(hat(cal(C))))_(x_i) dot vb(g) = hat(g)(x_i) quad "for all" i in [Q],
  $<e:codeswitch_lin_claims>
  where $(M_(hat(cal(C))))_x$ denotes the $x$-th row of an encoding matrix $M_(hat(cal(C)))$ of $hat(cal(C))$.
  The verifier obtains the values $hat(g)(x_1), dots, hat(g)(x_Q)$ by querying $hat(g)$. When $hat(g)$ is the output oracle of a previous execution of this IOR, it is a linear combination of the rows of an oracle that the prover sent previously. To obtain $hat(g)(x_i)$, thus, the verfier samples the mentioned oracle at appropriate points and computes the corresponding linear combination.

  If $hat(cal(C)) = interleavedcode(k)$ and in Round 1 the prover did not send a new oracle $f$, then this round is skipped and we set $Q=0$ below.\
  \
  *Round 3 (Batching of linear claims (optional)).* The verifier uniformly samples and sends $vb(gamma) in FF^(hat(numconstraints) + Q)$ to batch the linear claims from @e:codeswitch_lin_claims into a single claim. That is, let
  $
    vb(v)_0 := vb(gamma) dot (hat(vb(v))_1\, dots\, hat(vb(v))_(hat(numconstraints)), (M_(hat(cal(C))))_(x_1), dots, (M_(hat(cal(C))))_(x_Q))^(sans("T")), quad
    mu_0 := vb(gamma) dot (hat(mu)_1\, dots\, hat(mu)_(hat(numconstraints)), hat(g)(x_1), dots, hat(g)(x_Q))^(sans("T")),
  $
  and let $f_0 := f$ and $vb(f)_0 := vb(g)$. If the prover is honest, then $f_0 = Enc_(interleavedcode(k))(vb(f)_0)$, $langle vb(f)_0, vb(v)_0 rangle = mu_0$ and $φ^((0))_z (vb(f)_0) = vb(b)_0$. Note that the claim  $φ^((0))_z (vb(f)_0) = vb(b)_0$  is not batched with the rest.

  If $hat(numconstraints) + Q = 1$, i.e. if Round 2 is skipped and the input has one linear constraint, then there is nothing to batch. In this case this round is skipped too, and we let $(vb(v)_0, mu_0) := (hat(vb(v))_1, hat(mu)_1)$.\
  \
  *Round $j+3$, for $j = 1, dots, r$ (Fold and sumcheck rounds).* Let $f_(j-1,1*), f_(j-1,2*)$ be the two halves of $f_(j-1)$, let $vb(f)_(j-1,1*), vb(f)_(j-1,2*) in FF^(codedim_j)$ be the two halves of $vb(f)_(j-1)$, and let $vb(v)_(j-1,1*), vb(v)_(j-1,2*) in FF^(codedim_j)$ be the two halves of $vb(v)_(j-1)$. The prover sends two vectors $vb(b)_(j,1), vb(b)_(j,2) in FF^(numsamples_j)$, supposedly
    $
      vb(b)_(j,1) = φ^((j))_z (vb(f)_(j-1,1*)), quad quad vb(b)_(j,2) = φ^((j))_z (vb(f)_(j-1,2*)),
    $
    (see @r:one_vector for an optimization that allows to send half the field elements in $vb(b)_(j-1,1), vb(b)_(j-1,2)$) and the quadratic univariate polynomial#footnote[#text(fill: black)[Some optimizations related to sumcheck may be used in this step, see e.g. @Gru24 and @BDDT25.]]
    $
      h_j (X) :=&  sum_(vb(b) in {0,1}^{r -j + log codedim}) MLE[vb(f)_(j)](X,vb(b)) dot MLE[vb(v)_j](X,vb(b)) \ =& lr(⟨ (1-X) dot vb(f)_(j-1,1*) + X dot vb(f)_(j-1,2*), thick (1-X) dot vb(v)_(j-1,1*) + X dot vb(v)_(j-1,2*) ⟩) in FF^(<3)[X].
    $
    The verifier checks that
    $
      h_j (0) + h_j (1) = mu_(j-1) quad quad "and" quad quad psi_(j,z)(vb(b)_(j,1), vb(b)_(j,2)) = vb(b)_(j-1).
    $<e:beep_checks>
    We call the second one the (zero evader) #emph[link check]. Then the verifier uniformly samples and sends a folding and sumcheck challenge $alpha_j in FF$. Define $mu_j := h_j (alpha_j)$ and
    $
      f_j &:= (1-alpha_j) dot f_(j-1,1*) + alpha_j dot f_(j-1,2*), quad quad &
      vb(f)_j &:= (1-alpha_j) dot vb(f)_(j-1,1*) + alpha_j dot vb(f)_(j-1,2*),\
      vb(v)_j &:= (1-alpha_j) dot vb(v)_(j-1,1*) + alpha_j dot vb(v)_(j-1,2*), quad quad &
      vb(b)_j &:= (1-alpha_j) dot vb(b)_(j,1) + alpha_j dot vb(b)_(j,2).
    $
    If the prover is honest, then $f_j = Enc_(cal(C)_j)(vb(f)_j)$ and
    $
      langle vb(f)_j, vb(v)_j rangle = mu_j, quad quad φ^((j))_z (vb(f)_j) = vb(b)_j.
    $<e:beep_claims>

  *Output.* The prover and verifier output $(inp', oracle', wit') in cal(R)_cal(C)$, with
    $
     oracle' := f_r in FF^blockclength, quad quad wit' := vb(f)_r in FF^codedim,
    $
    and $inp'$ capturing the linear constraints
$ langle vb(f)_r, vb(v)_r rangle = mu_r$ and $phi_z^((r))(vb(f)_r)=vb(b)_r.$
    Precisely,
    $
     inp' := lr(( 1 + numsamples_r, thick lr(( (mu_r, vb(v)_r), thick (b_(r,i), (φ^((r))_z)_i)_(i in [numsamples_r]) )) )),
     $ 
    where $b_(r,i)$ is the $i$-th entry of $vb(b)_r$ and $(φ^((r))_z)_i$ is the $i$-th row of the matrix of $φ^((r))_z$.\
  \
  The oracle $f_r$ of the output is a linear combination of the rows of $f$, i.e. of the input oracle or of the oracle that the prover sends in Round 1, with coefficients that depend on $alpha_1, dots, alpha_r$. In particular, the verifier can obtain $f_r (x)$ for any $x in [blockclength]$ by querying $f$.
]<c:BEEP>

We say that @c:BEEP is in its #emph[basic form]  if $hat(cal(C)) = interleavedcode(k)$ and the input has one linear constraint. In this case Rounds 2 and 3 are skipped.


#remark[Avoid sending $vb(b)_(j,1)$ or $vb(b)_(j,2)$][The equality  $psi_(j,z)(vb(b)_(j,1), vb(b)_(j,2)) = vb(b)_(j-1)$  is linear on $vb(b)_(j,1), vb(b)_(j,2)$, and has to be met by all prover messages.  Because of this, the prover can send only  $vb(b)_(j,1)$, for all $j$, and the verifier can then obtain $vb(b)_(j,2)$ from the equality. (If some entry of $vb(z)$ is zero, then the prover  sends the corresponding entry of  $vb(b)_(j,2)$ instead of  $vb(b)_(j,1)$.) ]<r:one_vector>


Note that the output claim of @c:BEEP includes $1+m_r$ linear claims, and that the oracle $f_r$ is a linear combination of the rows in $f$. Looking ahead, to obtain an IOPP for the constrained code relation, we will iteratively compose @c:BEEP with itself. Then, at each execution of @c:BEEP, all linear claims from the previous execution are batched into one during Rounds 1 to 3, with an error of $1\/|FF|$ (as opposed to $L\/|FF|$). Similarly, the output oracle $f_r$ of @c:BEEP is a linear combination of the rows of $f$, and hence the verifier has oracle access to $f_r$ virtually, by querying $f$ appropriately. Similarly as with the linear constraints, when composing @c:BEEP with itself, the codeswitch step (Round 1) allows to replace the virtual oracle from the previous execution of @c:BEEP with a fresh new oracle. 

\
Before stating and proving the completeness and knowledge soundness of @c:BEEP, we define relaxed versions of the relations  $cal(R)_(hat(cal(C)))$ and  $cal(R)_(cal(C))$:
#definition[The relaxed relation $cal(R)_(cal(C)')^delta$][ Let $cal(C)'$ be a linear code and let $delta in (0,1)$ be a proximity parameter. The $delta$-relaxation $cal(R)_(cal(C)')^delta$ of the relation $cal(R)_(cal(C)')$ is exactly the same as $cal(R)_(cal(C)')$, but replacing the constraint $f = Enc_(cal(C)')(vb(f))$ with $hamming(f, Enc_(cal(C)')(vb(f))) ≤ delta$.
]


#theorem[Completeness and round-by-round knowledge soundness of @c:BEEP][
  Let $s ≥ 0$ be an agreement loss parameter. Let $delta in (0,1)$, let $delta_j := delta + (r-j) dot s\/blockclength$ for $j in {0, dots, r}$, and assume that $delta_0 < Delta(cal(C))$, where $Delta(cal(C))$ is the minimum distance of $cal(C)$. For each $j in {0, dots, r}$, let $L_j$ be such that $cal(C)_j$ is $(delta_j, L_j)$-list decodable (we do not require decodability to be efficient), and let $epsilon_j$ be an error bound of the zero evader $(φ^((j))_z)_(z in cal(Z))$ of the chain used in @c:BEEP. For each $j in [r]$, let
  $
    N_j := max lr(( 2, thick 1 + (delta_j dot blockclength) / (s+1) )),
  $
  let $t_j ≥ N_j + 1$ be an integer, and let
  $
    epsilon^(sans("DEEP"))_j := ((|FF| dot L_j)^3 dot epsilon_j) / (t_j dot (t_j - 1) dot (t_j - N_j)).
  $
  Let $p_1 := 1$ and, for each $j in {2, dots, r}$, let $p_j in [1\/|FF|, 1]$ be a parameter. Finally, let $hat(delta) in (0,1)$. Then @c:BEEP is a perfectly complete IOR from $cal(R)_(hat(cal(C)))$ to $cal(R)_(cal(C))$ with #box[$log k + 3$] rounds and with round-by-round knowledge soundness with relaxation $(cal(R)_(hat(cal(C)))^(hat(delta)), cal(R)_(cal(C))^(delta))$. Its errors are $kappa_(sans("pin")) + kappa_(sans("sample"))$ for Round 1, $kappa_(sans("query"))$ for Round 2, $kappa_(sans("batch"))$ for Round 3, and $kappa_(sans("fold"),j)$ for Round $j+3$ with $j in [r]$, where
  $
    kappa_(sans("pin")) &:= (L_0^2 dot epsilon_0) / 2, quad quad && kappa_(sans("sample")) := sum_(i in [r]) (epsilon^(sans("DEEP"))_i) / (p_i^(i-1)), quad quad  kappa_(sans("query")) := (1 - hat(delta))^Q, \
  kappa_(sans("fold"),j) &:= (t_j - 1) / (|FF|) + sum_(i=j+1)^(r) (ceil(p_i dot |FF|) - 1) / (|FF|)\, quad quad
    && kappa_(sans("batch")) := 1 / (|FF|).
  $
  The extractor is polynomial on $n, ell, k, log|FF|$, and $binom(blockclength, s)$,#footnote[Note that if $s$ is a fraction of $n$, then this makes the extractor exponential on $n,ell,k,log|FF|$.] and it does not use a decoder for the codes $cal(C)_j$.

   Moreover, assume that for each $j in [r]$ the code $cal(C)_j$ has $delta_j$-MCA error $epsilon_(sans("MCA"),j)$ (with agreement loss $s$, or without it). Then the above also holds when $epsilon^(sans("DEEP"))_j$ and $kappa_(sans("fold"),j)$ are instead defined as
  $
    epsilon^(sans("DEEP"))_j := ((epsilon_(sans("MCA"),j) dot |FF| dot L_j)^3 dot epsilon_j) / (t_j dot (t_j - 1) dot (t_j - N_j)), quad quad
    kappa_(sans("fold"),j) := (t_j - 1 + 2 dot L_(j-1)) / (|FF|) + sum_(i=j+1)^(r) (ceil(p_i dot |FF|) - 1) / (|FF|).
  $

  If $hat(cal(C)) = interleavedcode(k)$ and the prover sends no new oracle, then the above holds with $hat(delta) = delta_0$, with #box[$log k + 2$] rounds and without the error $kappa_(sans("query"))$, since Round 2 is skipped. If moreover the instances have one linear constraint, i.e. in the basic form of @c:BEEP, then Round 3 is skipped too, and the above holds with #box[$log k + 1$] rounds, without the error $kappa_(sans("batch"))$ and with the error $kappa_(sans("sample"))$ for Round 1.
]<t:beep_soundness>

In Section @s:BEEP_numbers we provide example instantiations of @c:BEEP and the resulting soundness errors.



#remark[Choosing the parameters $p_j$][
   We discuss two example choices for the thresholds $p_j$ @t:beep_soundness.
 1.  Take $p_j = 1\/|FF|$ for all $j ≥ 2$. Then
  $
    kappa_(sans("sample")) = sum_(i in [r]) epsilon^(sans("DEEP"))_i dot |FF|^(i-1), quad quad kappa_(sans("fold"),j) = (t_j - 1) / (|FF|).
  $
 2. Take $p_j = (epsilon^(sans("DEEP"))_j)^(1\/j)$ for all $j ≥ 2$, assuming that these values are at least $1\/|FF|$.  Then
  $
    kappa_(sans("sample")) = sum_(i in [r]) (epsilon^(sans("DEEP"))_i)^(1\/i), quad quad kappa_(sans("fold"),j) ≤ (t_j - 1) / (|FF|) + sum_(i=j+1)^(r) (epsilon^(sans("DEEP"))_i)^(1\/i).
  $
If we want all these errors to be around $2^(-lambda)$ for a security parameter $lambda$, then, leaving the terms $(t_j-1)\/|FF|$ aside (as they may require grinding), roughly the first choice needs $epsilon^(sans("DEEP"))_j ≤ 2^(-lambda) \/ |FF|^(j-1)$, and the second one needs $epsilon^(sans("DEEP"))_j ≤ 2^(-j dot lambda)$ for all $j ≥2$. Both can be guaranteed by lowering the zero evader error (which in practice, for the typical multilinear (cf. @ex:chains) or univariate (cf. @ex:univariate_chain) zero evaders, translates to sending more DEEP sample points). The option that allows to have the largest zero evader error depends on whether $|FF| ≤ 2^lambda$. If $|FF| ≤ 2^lambda$, then the first option is better, and otherwise the second option is preferable. #albert[How does grinding affect these calculations? How about the parameters $t_j$? How to choose them?]

See Section @s:BEEP_numbers for example numbers with the first choice.
]<r:beep_thresholds>





== Round-by-round knowledge soundness of the BEEP IOR.


We prove @t:beep_soundness. The proof follows arguments similar to those in @zook@BCFW25, with the main difference being that the DEEP samples in @c:BEEP are used to obtain soundness of the subsequent folding and sumcheck rounds (using @t:main_thm), while in prior approaches these samples are used uniquely to pin $f$ to a unique nearby codeword (in our analysis, this is the case too).

Note that the  claims about the  evaluations at the DEEP sample points are not batched with the other linear claims in Round 3.  This is because those claims need to be present when analysing the soundness of the fold and sumcheck rounds, so that we can apply @t:main_thm. 

\
#proof[Proof of @t:beep_soundness][
  Let $Pi$ denote @c:BEEP. In our formalization of IORs (Section @s:IOR), every round starts with the prover sending a message, and then the verifier replies with a challenge. Since, as described, Round 1 of @c:BEEP starts off with a verifier challenge when no new oracle is sent, we modify $Pi$ so that the prover then sends an empty message $sans("msg")_1$ at the beginning of that round, and so that it always sends its reply $vb(b)_0$ to $z$ as part of its message of the next round that takes place, i.e. of Round $2$, $3$ or $4$. The messages $sans("msg")_2$ and $sans("msg")_3$ of the prover in Rounds 2 and 3 contain nothing else. When a new oracle is sent, $sans("msg")_1$ is the word $f$. We write $sans("msg")_(j+3)$ for the message of the prover in Round $j+3$, which contains $vb(b)_(j,1), vb(b)_(j,2)$ and $h_j$. We write $vb(x) := (x_1, dots, x_Q)$ for the queries of Round 2.

  It is clear that $Pi$ is perfectly complete (the claims of @e:codeswitch_lin_claims hold for $vb(g)$, and so does their combination with $vb(gamma)$; the first check of @e:beep_checks passes because $h_j (0) + h_j (1) = langle vb(f)_(j-1), vb(v)_(j-1) rangle = mu_(j-1)$, and the link check passes by @e:chain_link). We prove soundness of $Pi$.  Let $inp = (hat(numconstraints), (hat(mu)_i, hat(vb(v))_i)_(i in [hat(numconstraints)]))$ and  $oracle = hat(g) in FF^(hat(blockclength))$. Let $tr$ be a partial interaction transcript for $Pi$.

  We progressively describe a knowledge state function $kstate$ for $Pi$. For all $kswit$, if  $tr = emptyset$ is the empty transcript, then we set $kstate(inp, oracle, tr, kswit) = 1$ if and only if $(inp, oracle; kswit) in cal(R)_(hat(cal(C)))^(hat(delta))$. If $tr$ is a transcript where the prover is about to move, then we define $kstate(inp, oracle, tr, sans("msg"), kswit) = kstate(inp, oracle, tr, kswit)$ for every prover message $sans("msg")$. If $tr = (sans("msg")_1, z, sans("msg")_2, vb(x)\, sans("msg")_3\, vb(gamma)\, sans("msg")_4\, alpha_1, dots, sans("msg")_(r+3), alpha_r)$ is a full transcript (without the messages and challenges of the rounds that are skipped, if any), then we define $kstate(inp, oracle, tr, kswit) = 1$ if and only if $verifier$ on $tr$ outputs $(inp', oracle')$ such that $(inp', oracle'; kswit) in cal(R)_(cal(C))^delta$.

  So far $kstate$ satisfies the conditions of Knowledge State function from @def:knowledge-state-function. We now complete our definition of $kstate$ on the rest of partial transcripts $tr$ for which $kstate(inp, oracle, tr, kswit)$ has not yet been defined. These are precisely the nonempty transcripts where the prover is about to move.

  #paragraph[The events $E_j$.] We fix the first message $sans("msg")_1$ of the prover, and with it the word $f_0 = f$. For every $j in [r]$, the oracle $f_(j-1)$ is determined by $f$ and by the challenges $alpha_1, dots, alpha_(j-1)$. It depends neither on $z$ nor on the prover's later messages, nor on $vb(x)$ or $vb(gamma)$.

  Let $j in [r]$, $z in cal(Z)$ and $alpha_1, dots, alpha_(j-1) in FF$. We use @t:main_thm with the following choices. The code is $cal(C)_j$, the zero evader is $(φ^((j))_z)_(z in cal(Z))$, the proximity parameter is $delta_j$, the agreement loss is $s$, and the two words are $u_1 := f_(j-1,1*)$ and $u_2 := f_(j-1,2*)$, i.e. the two halves of $f_(j-1)$.

  A constraint (@d:constrained_code) is then a tuple $ctt in cal(Z) times FF^(codedim_j) times FF^(codedim_j) times FF^(numsamples_j) times FF^(numsamples_j) times FF^(<3)[X]$. For each constraint $ctt$ whose first entry is $z$, we let $A^((j))_ctt subset FF$ be the set of the DEEP-MCA-bad challenges with respect to $ctt$ and the words $f_(j-1,1*), f_(j-1,2*)$ (@d:bad_challenge). We write $E_j (z, alpha_1, dots, alpha_(j-1))$ for the event that
  $
    max_ctt |A^((j))_ctt| ≥ t_j,
  $<e:beep_Ej_def>
  where the maximum is over all the constraints $ctt$ whose first entry is $z$. In other words, $E_j (z, alpha_1, dots, alpha_(j-1))$ holds if and only if some constraint with first entry $z$ has at least $t_j$ DEEP-MCA-bad challenges.

  The maximum in @e:beep_Ej_def is the cardinality of the set $A_z$ of @t:main_thm. We apply this theorem with $L = L_j$, $epsilon_(sans("evader")) = epsilon_j$, and  $N = N_j$. Since $t_j ≥ N_j + 1$, by @t:main_thm, for every $alpha_1, dots, alpha_(j-1) in FF$ we have
  $
    Pr_(z <- cal(Z)) lr([ E_j (z, alpha_1, dots, alpha_(j-1)) ]) ≤ epsilon^(sans("DEEP"))_j.
  $<e:beep_Ej>

  #paragraph[The events $D_(i,j)$.] Let $i in [r]$. For $j in {0, dots, i-1}$ we define an event $D_(i,j)$, which depends on $z$ and on $alpha_1, dots, alpha_j$, as follows. We let $D_(i,i-1) := E_i$, and for $j < i-1$ we let
  $
    D_(i,j)(z, alpha_1, dots, alpha_j) quad <==> quad Pr_(alpha_(j+1) <- FF) lr([ D_(i,j+1)(z, alpha_1, dots, alpha_(j+1)) ]) ≥ p_i.
  $
  By definition, if $j < i-1$ and $D_(i,j)(z, alpha_1, dots, alpha_j)$ does not hold, then
  $
    lr(|{alpha_(j+1) in FF mid(|) D_(i,j+1)(z, alpha_1, dots, alpha_(j+1)) "holds"}|) ≤ ceil(p_i dot |FF|) - 1.
  $<e:beep_few>
  We claim that
  $
    Pr_(z <- cal(Z)) lr([ D_(i,0)(z) ]) ≤ (epsilon^(sans("DEEP"))_i) / (p_i^(i-1)).
  $<e:beep_markov>
  To prove the claim, let $q_j$ be the probability that $D_(i,j)(z, alpha_1, dots, alpha_j)$ holds when $z$ and $alpha_1, dots, alpha_j$ are uniformly sampled. By @e:beep_Ej, $q_(i-1) ≤ epsilon^(sans("DEEP"))_i$. For $j < i-1$, whenever $D_(i,j)(z, alpha_1, dots, alpha_j)$ holds, the probability over $alpha_(j+1)$ that $D_(i,j+1)(z, alpha_1, dots, alpha_(j+1))$ holds is at least $p_i$, and so $q_(j+1) ≥ p_i dot q_j$. Hence $q_0 ≤ q_(i-1) \/ p_i^(i-1)$, which proves the claim.

  #paragraph[The event $G$.] We say that $kswit in FF^(k dot codedim)$ is #emph[close to $f$] if $hamming(f, Enc_(interleavedcode(k))(kswit)) ≤ delta_0$. Since $interleavedcode(k) = cal(C)_0$ is $(delta_0, L_0)$-list decodable, at most $L_0$ messages are close to $f$. We let $G(z)$ be the event that two distinct messages that are close to $f$ take the same value under $φ^((0))_z$. Two distinct messages $kswit_1, kswit_2$ take the same value under $φ^((0))_z$ if and only if $φ^((0))_z (kswit_1 - kswit_2) = vb(0)$, which occurs with probability at most $epsilon_0$ over $z$. By a union bound over the pairs of messages that are close to $f$,
  $
    Pr_(z <- cal(Z)) lr([ G(z) ]) ≤ (L_0^2 dot epsilon_0) / 2 = kappa_(sans("pin")).
  $<e:beep_pin>
  If $G(z)$ does not hold, then for every $vb(b)_0 in FF^(numsamples_0)$ at most one message is close to $f$ and takes the value $vb(b)_0$ under $φ^((0))_z$.

  #paragraph[Round 1.] Let $sans("msg")_1$ be the first prover message. For every first verifier challenge $z in cal(Z)$, we let
  $
  kstate(inp, oracle, sans("msg")_1, z, kswit) = 1 " " <==>  " " D_(i,0)(z) "holds for some" i in [r], " or " G(z) "holds, or" \
  (inp,oracle,kswit) in cal(R)_(hat(cal(C)))^(hat(delta)).
  $<e:beep_state_sample>
  In the basic form of @c:BEEP, we omit the disjunct “$G(z)$ holds” from
@e:beep_state_sample. We define an extractor $rbrextractor$ for transcripts of the form $tr=(sans("msg")_1, z)$ as $rbrextractor(inp, oracle, sans("msg")_1, z, kswit)= kswit$. We now bound the following probability:
  $
    s_1:=Pr_(z <- cal(Z)) lr([ exists kswit "such that" cases(delim: #none,
    and kstate(inp, oracle, sans("msg")_1, rbrextractor(inp, oracle, sans("msg")_1,z, kswit)) = 0,
    and kstate(inp, oracle, sans("msg")_1, z, kswit) = 1,
    ) ])
  $<e:beep_soundness_prob_1>
  We show that @e:beep_soundness_prob_1 is at most $kappa_(sans("pin")) + kappa_(sans("sample"))$ as defined in the statement of the present @t:beep_soundness (and at most $kappa_(sans("sample"))$ in the basic form of @c:BEEP). Indeed, assume $kstate(inp, oracle, sans("msg")_1,  kswit) = 0$. Then by definition we have $(inp,oracle, kswit) in.not cal(R)_(hat(cal(C)))^(hat(delta))$.  The only way we can have  $kstate(inp, oracle, sans("msg")_1, z, kswit) = 1$ then is if $D_(i,0)(z)$ holds for some $i in [r]$ or $G(z)$ holds. By @e:beep_markov and a union bound, the former occurs with probability at most $kappa_(sans("sample"))$ over $z$, and by @e:beep_pin the latter occurs with probability at most $kappa_(sans("pin"))$. It follows that $s_1 ≤ kappa_(sans("pin")) + kappa_(sans("sample"))$. In the basic form of @c:BEEP we simply have  $s_1 ≤ kappa_(sans("sample"))$.

  #paragraph[Round 2.]  Let $z in cal(Z)$, let $sans("msg")_2 = vb(b)_0 in FF^(numsamples_0)$ be the message of the prover in Round 2, and let $tr = (sans("msg")_1, z, sans("msg")_2)$. For every $vb(x) in [hat(blockclength)]^Q$, we define
  $
  kstate(inp, oracle, tr, vb(x), kswit) = 1 " " <==>  " " D_(i,0)(z) "holds for some" i in [r], " or " G(z) "holds, or" \
  lr((cases(delim:#none,
  & hamming(f, Enc_(interleavedcode(k))(kswit)) ≤ delta_0,
  and & φ^((0))_z (kswit) = vb(b)_0,
  and & langle kswit\, hat(vb(v))_i rangle = hat(mu)_i "for all" i in [hat(numconstraints)],
  and & (M_(hat(cal(C))))_(x_i) dot kswit = hat(g)(x_i) "for all" i in [Q]
  )))
  $<e:beep_state_query>
  The last two lines say that $kswit$ satisfies the claims of @e:codeswitch_lin_claims. We define the extractor for transcripts of the form $(tr, vb(x))$ as the identity map, i.e. $rbrextractor(inp, oracle, tr, vb(x), kswit) = kswit$, and we bound the probability
  $
    s_2 := Pr_(vb(x) <- [hat(blockclength)]^Q) lr([ exists kswit "such that" cases(delim: #none,
    and kstate(inp, oracle, tr, kswit) = 0,
    and kstate(inp, oracle, tr, vb(x), kswit) = 1,
    ) ]).
  $
  We show that $s_2 ≤ kappa_(sans("query"))$. Recall that $kstate(inp, oracle, tr, kswit) = kstate(inp, oracle, sans("msg")_1, z, kswit)$, which is given by @e:beep_state_sample. If $D_(i,0)(z)$ holds for some $i in [r]$ or $G(z)$ holds, then $kstate(inp, oracle, tr, kswit) = 1$ for all $kswit$, and so $s_2 = 0$. Hence we assume that $kstate(inp, oracle, tr, kswit)=0$. Then at most one message $tilde(kswit)$ is close to $f$ and satisfies $φ^((0))_z (tilde(kswit)) = vb(b)_0$, and it is determined by $tr$. If there is no such message, then $kstate(inp, oracle, tr, vb(x), kswit) = 0$ for all $vb(x)$ and all $kswit$, and $s_2 = 0$. Otherwise, $kstate(inp, oracle, tr, vb(x), kswit) = 1$ implies $kswit = tilde(kswit)$.

  Assume that $kstate(inp, oracle, tr, tilde(kswit)) = 0$ and $kstate(inp, oracle, tr, vb(x), tilde(kswit)) = 1$. By the former, $(inp, oracle, tilde(kswit)) in.not cal(R)_(hat(cal(C)))^(hat(delta))$. By the latter, $tilde(kswit)$ satisfies the claims of @e:codeswitch_lin_claims. The first $hat(numconstraints)$ of them are the linear constraints of $inp$, and so $hamming(hat(g), Enc_(hat(cal(C)))(tilde(kswit))) > hat(delta)$. The other $Q$ claims say that $Enc_(hat(cal(C)))(tilde(kswit))$ agrees with $hat(g)$ at the positions $x_1, dots, x_Q$. These positions are uniform and independent, and $tilde(kswit)$ does not depend on them. Hence this occurs with probability less than $(1 - hat(delta))^Q = kappa_(sans("query"))$.

  #paragraph[Round 3.] Let $tr$ be a transcript that ends with the message $sans("msg")_3$ of the prover in Round 3. That is, $tr = (sans("msg")_1, z, sans("msg")_2, vb(x), sans("msg")_3)$ with $sans("msg")_3$ empty if Round 2 takes place, and $tr = (sans("msg")_1, z, sans("msg")_3)$ with $sans("msg")_3 = vb(b)_0$ otherwise, in which case $Q = 0$. Together with $inp$, $oracle$ and a challenge $vb(gamma) in FF^(hat(numconstraints) + Q)$, the transcript $tr$ determines $vb(v)_0$ and $mu_0$ as in Round 3 of @c:BEEP. For every $vb(gamma)$, we let
  $
  kstate(inp, oracle, tr, vb(gamma), kswit) = 1 " " <==>  " " D_(i,0)(z) "holds for some" i in [r], " or " \
  lr((cases(delim:#none,
  & hamming(f, Enc_(interleavedcode(k))(kswit)) ≤ delta_0,
  and & φ^((0))_z (kswit) = vb(b)_0,
  and & langle kswit\, vb(v)_0 rangle = mu_0
  )))
  $<e:codeswitch_state>
  Note that we still ask that $φ^((0))_z (kswit) = vb(b)_0$, since this claim is not batched. We define the extractor for transcripts of the form $(tr, vb(gamma))$ as the identity map, and we bound the probability
  $
    s_3 := Pr_(vb(gamma) <- FF^(hat(numconstraints) + Q)) lr([ exists kswit "such that" cases(delim: #none,
    and kstate(inp, oracle, tr, kswit) = 0,
    and kstate(inp, oracle, tr, vb(gamma), kswit) = 1,
    ) ]).
  $
  We show that $s_3 ≤ kappa_(sans("batch"))$. Here $kstate(inp, oracle, tr, kswit)$ is given by @e:beep_state_query if Round 2 takes place, and by @e:beep_state_sample otherwise. In both cases, if $D_(i,0)(z)$ holds for some $i in [r]$ or $G(z)$ holds, then this state is $1$ for all $kswit$, and so $s_3 = 0$. Hence we assume that $D_(i,0)(z)$ and $G(z)$ do not hold. As in Round 2, at most one message $tilde(kswit)$ is close to $f$ and satisfies $φ^((0))_z (tilde(kswit)) = vb(b)_0$, and $kstate(inp, oracle, tr, vb(gamma), kswit) = 1$ implies $kswit = tilde(kswit)$.

  Let $vb(d) in FF^(hat(numconstraints) + Q)$ be the vector of the differences between the two sides of the linear claims of @e:codeswitch_lin_claims, with $tilde(kswit)$ in place of $vb(g)$. The vector $vb(d)$ is determined by $tr$, and we have $langle tilde(kswit), vb(v)_0 rangle - mu_0 = vb(gamma) dot vb(d)$. Assume that $kstate(inp, oracle, tr, tilde(kswit)) = 0$. We claim that $vb(d) != vb(0)$. If Round 2 takes place, the claim is true due to  @e:beep_state_query. Otherwise, by @e:beep_state_sample we have $(inp, oracle, tilde(kswit)) in.not cal(R)_(interleavedcode(k))^(delta_0)$. Since $tilde(kswit)$ is close to $f = hat(g)$, $tilde(kswit)$ does not satisfy some linear constraint of $inp$, and these constraints are the claims of @e:codeswitch_lin_claims when $Q = 0$. Hence $vb(d) != vb(0)$, proving our laim. It follows that $vb(gamma) dot vb(d) = 0$ with probability $1\/|FF| = kappa_(sans("batch"))$ over $vb(gamma)$.

  Note that this error has no list size, since the state can only change for $tilde(kswit)$ in this round.

  #paragraph[Round $j+3$, for $j in [r]$.] Let $sans("msg")_1$ be the first prover message; $z in cal(Z)$ a verifier first challenge; $sans("msg")_2, vb(x), sans("msg")_3, vb(gamma)$ the messages and challenges of Rounds 2 and 3 (without those of a round that is skipped); $sans("msg")_4, dots, sans("msg")_(j+3)$ the next prover messages and $alpha_1, dots, alpha_(j-1) in FF$ the next verifier challenges, where $sans("msg")_(i+3) = (vb(b)_(i,1), vb(b)_(i,2), h_i (X)) in FF^(numsamples_i) times FF^(numsamples_i) times FF^(<3)[X]$ for each $i in [j]$, except that in the basic form of @c:BEEP $sans("msg")_4$ also contains the reply $vb(b)_0 in FF^(numsamples_0)$ to $z$. Let $tr=(sans("msg")_1, z, sans("msg")_2\, vb(x)\, sans("msg")_3\, vb(gamma)\, sans("msg")_4\, alpha_1\, dots\, alpha_(j-1)\, sans("msg")_(j+3))$.

  Together with $inp$, $oracle$ and a next verifier challenge $alpha_j in FF$, the transcript $tr$ determines the following values, which we denote as in @c:BEEP. We let $(mu_0, vb(v)_0, f_0) $ be as in Round 3 of @c:BEEP and, for $i = 1, dots, j$,
  $
    mu_i &:= h_i (alpha_i), quad quad &
    vb(b)_i &:= (1-alpha_i) dot vb(b)_(i,1) + alpha_i dot vb(b)_(i,2),\
    f_i &:= (1-alpha_i) dot f_(i-1,1*) + alpha_i dot f_(i-1,2*), quad quad &
    vb(v)_i &:= (1-alpha_i) dot vb(v)_(i-1,1*) + alpha_i dot vb(v)_(i-1,2*),
  $
  where $f_(i-1,1*), f_(i-1,2*)$ are the two halves of $f_(i-1)$, and $vb(v)_(i-1,1*), vb(v)_(i-1,2*) in FF^(codedim_i)$ are the two halves of $vb(v)_(i-1)$. The verifier's checks of Round $i+3$ are the two equalities of @e:beep_checks, i.e. $h_i (0) + h_i (1) = mu_(i-1)$ and $psi_(i,z)(vb(b)_(i,1), vb(b)_(i,2)) = vb(b)_(i-1)$.

  For every next verifier challenge $alpha_j in FF$, we let
  $
  kstate(inp, oracle, tr, alpha_j, kswit) = 1 " " <==>  " " D_(i,j)(z, alpha_1, dots, alpha_j) "holds for some" i in {j+1, dots, r} " or " \
  lr((cases(delim:#none,
  & kswit  in FF^(codedim_j),
  and & "the verifier's checks of Rounds" 4\, dots\, j+3 "pass",
  and & langle kswit\, vb(v)_j  rangle = mu_j,
  and &  φ^((j))_z kswit =  vb(b)_j,
  and & hamming(f_j, Enc_(cal(C)_j)(kswit)) ≤ delta_j
  )))
  $<e:beep_state>
    When $j = r$ the transcript $(tr, alpha_r)$ is full, and we have already defined $kstate$ on full transcripts. We claim that @e:beep_state is the same definition in this case, i.e. we claim that, for $j=r$, the right-hand side of @e:beep_state holds if and only if the verifier accepts and outputs $(inp', oracle')$ with $(inp', oracle'; kswit) in cal(R)_(cal(C))^delta$. Indeed, since there is no $i in {r+1, dots, r}$, only the conditions in the parenthesis from @e:beep_state can hold. These conditions hold if and only if the verifier's checks pass and $(inp', oracle'; kswit) in cal(R)_(cal(C))^delta$, where $oracle' := f_r$ and $inp'$ is as in the output of @c:BEEP, i.e. its linear constraints are $langle kswit, vb(v)_r rangle = mu_r$ and $φ^((r))_z kswit = vb(b)_r$ (recall that $cal(C)_r = cal(C)$ and $delta_r = delta$). The claim follows.


  We define an extractor $rbrextractor$ for transcripts of the form $(tr, alpha_j)$ as follows.  The extractor proceeds under the assumption that $Delta(f_j, Enc_(cal(C)_j)(kswit))≤delta_j$. If that is not the case, the extractor may fail and output $bot$.  The extractor computes $Enc_(cal(C)_j)(kswit)$ and finds the maximal set $S_alpha subset [blockclength]$ where $Enc_(cal(C)_j)(kswit)$ and $f_j$ agree. If $|S_alpha| < (1-delta_j) dot blockclength$, the extractor outputs $bot$.


  Next, the extractor computes $kswit_(1*), kswit_(2*) in FF^(codedim_j)$ such that  $Enc_(cal(C)_j)(kswit_(a*))$ agrees with $f_(j-1\,a*)$ on all but $s$ positions of $S_alpha$ for both $a=1,2$, with the following procedure: it goes through the sets $S' subset S_alpha$ with $|S'| = |S_alpha| - s$ in a fixed order, and for each of them it sets up the following system of linear equations  on variables $(kswit_(1*), kswit_(2*))$:
  $
  &(Enc_(cal(C)_j)(vb(w)_(a*)))_(S') =  (f_(j-1,a*))_(S') " for " a=1\,2\,\
  &(1-alpha_j) dot kswit_(1*) + alpha_j dot kswit_(2*) = kswit\,\
  &φ^((j))_z (kswit_(a*)) = vb(b)_(j,a) " for " a = 1\,2\,\
  &lr(⟨ (1-X) dot kswit_(1*) + X dot kswit_(2*)\, thick (1-X) dot vb(v)_(j-1,1*) + X dot vb(v)_(j-1,2*) ⟩) = h_j (X)
  $<e:beep_system>   and finds a solution  $(vb(w)_(1*),vb(w)_(2*))$ to it. If the system does not have a solution for any of the sets $S'$, the extractor outputs $bot$, and otherwise it outputs the first solution that it finds, call it $kswit' := (vb(w)_(1*),vb(w)_(2*)) in FF^(codedim_(j-1))$. The last line of @e:beep_system is an equality of polynomials of degree at most $2$, which is equivalent to three linear equations over $FF$, one for each coefficient. The last two equalities of  @e:beep_system  say that the pair $(Enc_(cal(C)_j)(kswit_(1*)), Enc_(cal(C)_j)(kswit_(2*)))$ belongs to the constrained code $cal(C)_(j,ctt)^(equiv 2)$  with $ctt := (z, vb(v)_(j-1,1*), vb(v)_(j-1,2*), vb(b)_(j,1), vb(b)_(j,2), h_j)$ (@d:constrained_code).

  We claim that @e:beep_system has a solution for a set $S'$ if and only if $f_(j-1\,1*), f_(j-1\,2*)$ agree on $S'$ with a pair of codewords from  $cal(C)_(j,ctt)^(equiv 2)$. Indeed, the direct implication is clear. Conversely, assume $f_(j-1\,1*)$ and $f_(j-1\,2*)$ agree with codewords $c_1, c_2 in cal(C)_(j,ctt)^(equiv 2)$  with $c_(a) = Enc_(cal(C)_j)(kswit_(a*))$, $a=1,2$ for some $kswit_(a*) in FF^(codedim_j)$. Then the first line of @e:beep_system holds, and so do its last two lines. Now $kswit = (1-alpha_j) dot kswit_(1*) + alpha_j dot kswit_(2*)$ because $Enc_(cal(C)_j)(kswit)$ agrees with $f_j$ on $S'$, and so $Enc_(cal(C)_j)(kswit - ((1-alpha_j) dot kswit_(1*) + alpha_j dot kswit_(2*)))$ is zero on $S'$ and  $|S'| ≥ (1-delta_j) dot blockclength - s = (1-delta_(j-1)) dot blockclength > (1-Delta(cal(C))) dot blockclength$  by assumption, forcing $kswit = (1-alpha_j) dot kswit_(1*) + alpha_j dot kswit_(2*)$ by definition of minimum distance of the code $cal(C)_j$, whose relative minimum distance is $Delta(cal(C))$. This proves the claim.

  We now bound the following probability:
  $
    s_(j+3):=Pr_(alpha_j <- FF) lr([ exists kswit "such that" cases(delim: #none,
    and kstate(inp, oracle, tr,rbrextractor(inp, oracle, tr, alpha_j, kswit)) = 0,
    and kstate(inp, oracle, tr, alpha_j, kswit) = 1,
    ) ])
  $<e:beep_soundness_prob_2>
  We show that $s_(j+3)$ is at most $kappa_(sans("fold"),j)$ as defined in the statement of the present @t:beep_soundness.

  First, if $D_(i,j-1)(z, alpha_1, dots, alpha_(j-1))$ holds for some $i in {j, dots, r}$, then $kstate(inp, oracle, tr, kswit)=1$ for all $kswit$, and so there is nothing to prove since $s_(j+3)=0$ in that case. Hence we assume that none of these events holds from now on.

  Consider the set $A_ctt^((j))$ of  DEEP-MCA-bad challenges with respect to $ctt$ and the words $f_(j-1,1*), f_(j-1,2*)$ (@d:bad_challenge).   Since the first entry of $ctt$ is $z$ and $D_(j,j-1) = E_j$ does not hold, by @e:beep_Ej_def the cardinality of  $A_ctt^((j))$  is at most $t_j - 1$. Note that the weights $vb(v)_0$, and with them the weights of $ctt$, depend on the queries and on $vb(gamma)$, which are sampled after $z$. The proof allows this, since the events $E_j$ are defined with a maximum over all the constraints with first entry $z$, see @e:beep_Ej_def.

  We further define a subset of challenges  $B subset FF$ as follows. We let $B$ be the set of all $alpha in FF$ such that $D_(i,j)(z, alpha_1, dots, alpha_(j-1), alpha)$ holds for some $i in {j+1, dots, r}$. By @e:beep_few, $|B| ≤ sum_(i=j+1)^(r) (ceil(p_i dot |FF|) - 1)$.

  We show that if $alpha_j in.not  A_ctt^((j)) union B$, then $kstate(inp,oracle, tr, alpha_j, kswit)=1$ implies that $kstate(inp,oracle, tr, rbrextractor(inp,oracle,tr, alpha_j,kswit))=1$. Once this claim is proved, it follows that
  $
  s_(j+3) ≤ (| A_ctt^((j)) | + |B|)/(|FF|) ≤ (t_j - 1)/(|FF|) + sum_(i=j+1)^(r) (ceil(p_i dot |FF|) - 1)/(|FF|) = kappa_(sans("fold"),j).
  $

  To prove the claim, assume $alpha_j in.not  A_ctt^((j)) union B$ and $kstate(inp,oracle, tr, alpha_j, kswit)=1$. Since $alpha_j in.not B$, the conditions in the parenthesis of @e:beep_state hold. Then $f_j$ and  $Enc_(cal(C)_j)(kswit)$ agree on the set $S_alpha subset [blockclength]$ computed by the extractor, with $|S_alpha| ≥ (1-delta_j) dot blockclength$. Since $alpha_j in.not A_ctt^((j))$, $alpha_j$ is not DEEP-MCA-bad with respect to $ctt$ and the words $f_(j-1,1*), f_(j-1,2*)$. Now, $(alpha_j, Enc_(cal(C)_j)(kswit))$ is consistent with $ctt$ because $φ^((j))_z (Enc_(cal(C)_j)(kswit)) = φ^((j))_z (kswit) = (1-alpha_j) dot vb(b)_(j\,1) + alpha_j dot vb(b)_(j\,2)$ and $langle kswit, vb(v)_j rangle = mu_j = h_j (alpha_j)$ due to  $kstate(inp,oracle, tr, alpha_j, kswit)=1$. Hence, $Enc_(cal(C)_j)(kswit)$ is not an $alpha_j$-pretender with respect to $f_(j-1,1*), f_(j-1,2*)$ and $cal(C)_(j,ctt)^(equiv 2)$ (otherwise $alpha_j$ would be DEEP-MCA-bad, see @d:bad_challenge). This means that $f_(j-1\,1*), f_(j-1\,2*)$ have correlated agreement with $cal(C)_(j,ctt)^(equiv 2)$ over $S_alpha$ up to $s$ positions, i.e. they agree with a pair  $(c_1, c_2) in cal(C)_(j,ctt)^(equiv 2)$   on a set $S' subset S_alpha$ with $|S'| = |S_alpha| - s$. By our previous claim, the system of equations @e:beep_system has a solution for this set $S'$, and so the extractor outputs a solution $kswit'=(kswit_(1*), kswit_(2*))in FF^(codedim_(j-1))$ for some set $S''$, possibly different than $S'$.
  
  Now, $kstate(inp,oracle, tr, kswit')=1$ if and only if either 1) one of the events $D_(i,j-1)$  holds for some $i≥j$; or 2) $kswit'$ satisfies  the conditions in the parenthesis of @e:beep_state for $j-1$ if $j ≥ 2$ (or those of @e:codeswitch_state if $j = 1$, or $(inp, oracle, kswit') in cal(R)_(interleavedcode(k))^(delta_0)$ if $j = 1$ and @c:BEEP is in its basic form).  We assumed that $D_(i,j-1)$ does not occur for $i≥ j$, and so we now have to show that 2) holds. The verifier's checks of Rounds $4, dots, j +2$ pass because $kswit$ satisfies the conditions of @e:beep_state. Hence we must prove that $langle kswit', vb(v)_(j-1) rangle = mu_(j-1)$ and $hamming(f_(j-1), Enc_(cal(C)_(j-1))(kswit')) ≤ delta_(j-1)$, and also that $φ^((j-1))_z kswit' = vb(b)_(j-1)$ when $j ≥ 2$ or @c:BEEP is not in its basic form. We have $hamming(f_(j-1), Enc_(cal(C)_(j-1))(kswit')) ≤ delta_(j-1)$ because $f_(j-1\,1*), f_(j-1\,2*)$ agree with $Enc_(cal(C)_j)(kswit_(1*)), Enc_(cal(C)_j)(kswit_(2*))$ on $S''$, and $|S''| = |S_alpha| - s ≥ (1-delta_(j-1)) dot blockclength$. We now prove $langle kswit', vb(v)_(j-1) rangle = mu_(j-1)$. By the last line of @e:beep_system evaluated at $0$ and at $1$, and since $h_j (0) + h_j (1) = mu_(j-1)$ is one of the verifier's checks of Round $j+3$, we obtain
  $
  mu_(j-1) = h_j (0) + h_j (1) = langle kswit_(1*), vb(v)_(j-1\,1*) rangle  + langle kswit_(2*)\, vb(v)_(j-1\,2*) rangle =  langle kswit', vb(v)_(j-1) rangle,
  $
  as needed. For $j = 1$ in the basic form of @c:BEEP there is nothing else to prove, since these two conditions are $(inp, oracle, kswit') in cal(R)_(interleavedcode(k))^(delta_0)$. Finally, let $j ≥ 2$, or $j = 1$ with @c:BEEP not in its basic form. By @e:chain_link, the third line of @e:beep_system and the link check of Round $j+3$, we have
  $
    φ^((j-1))_z (kswit') = psi_(j,z) lr(( φ^((j))_z (kswit_(1*)), thick φ^((j))_z (kswit_(2*)) )) = psi_(j,z)(vb(b)_(j,1), vb(b)_(j,2)) = vb(b)_(j-1).
  $
  This completes the proof of our claim and of the first part of the theorem.

\
 Note that the extractor is either the identity map or, at each fold round, it computes one encoding and solves at most $binom(blockclength, s)$ systems of linear equations, one for each set $S'$. It does not use a decoder for the codes $cal(C)_j$.
  
\
 We now prove the second part of the theorem. In the proof above we now let $E_j$ be the event that the maximum in @e:beep_Ej_def is at least $t_j + 2 dot L_(j-1)$, i.e. that some constraint with first entry $z$ has at least $t_j + 2 dot L_(j-1)$ DEEP-MCA-bad challenges. The second part of @t:main_thm for the code $cal(C)_j$ bounds the probability of $E_j$ occurring  by the new  error $epsilon^(sans("DEEP"))_j$. Here we use that $cal(C)_j^(equiv 2) = cal(C)_(j-1)$, which is $(delta_(j-1), L_(j-1))$-list decodable, and that $delta_j + s\/blockclength = delta_(j-1) ≤ delta_0 < hamming(cal(C))$, where $hamming(cal(C))$ is also the relative minimum distance of $cal(C)_j$. The proof now is exactly the same, replacing $t_j$ with $t_j + 2 dot L_(j-1)$.
  ]





== Example instantiations<s:BEEP_numbers>

We end this section with example concrete numbers for the construction above. In @tab:intro_numbers of @s:IOPP_intro we already provide some of these and refer. We expand upon those.

 For RS codes specifically, we compare our numerical results  with earlier analyses, and with the affine version of BEEP of Section @s:affine. We emphasize that our results can be instantiated beyond the Johnson bound, as long as one is willing to compensate the possible blowouts in list decodability sizes, by using zero evaders with smaller errors (i.e. by sampling more DEEP evaluation points). We illustrate this in @tab:fold_capacity, with a hypothetical code.

 We use a field $FF$  with #foldnum("field") elements, and we let $cal(C)$ be a linear code of dimension $codedim = #foldnum("ell")$ and rate $rho = #foldnum("rate")$, so that $blockclength = #foldnum("n")$. We take the multilinear zero evader chain of @ex:chains, whose zero evaders have error $(v \/ |FF|)^numsamples$ on messages with $2^v$ entries. We do not use an agreement loss, i.e. we set $s = 0$, and we take the thresholds $p_j = 1\/|FF|$ of @r:beep_thresholds. In what follows we say that a round "has $b$ bits of error" if its error is $2^(-b)$.

#paragraph[The thresholds $t_j$ and the number of sample points $numsamples$.] By a #emph[fold round] we mean a "fold and sumcheck" #albert[This terminology should be used throughout (in earlier sections too)] round of @c:BEEP. Its error is $kappa_(sans("fold"),j)$ in @t:beep_soundness, which with our thresholds $p_j$ is $(t_j - 1)\/|FF|$. We take $t_j = #foldnum("fold:threshold") + 1$ for all the folds, so that each fold round has error exactly $#foldnum("fold:threshold") \/ |FF| = #foldnum("fold:error").$ When an MCA error is available and we wish to use the  errors of the second part of @t:beep_soundness we take $t_j = #foldnum("fold:threshold") - 2 dot L + 1$, so that the error of a fold round, which is then $(t_j - 1 + 2 dot L)\/|FF|$, is still $2^(-108)$. In all our examples these thresholds satisfy $t_j ≥ N_j + 1$, as @t:beep_soundness requires (here $N_j = delta dot blockclength + 1$).

In both cases we let $numsamples$ be the least number of DEEP sample points for which the error $kappa_(sans("pin")) + kappa_(sans("sample"))$ of Round 1 in @t:beep_soundness is at most #foldnum("target"). We call it the #emph[sampling error]. We let $Q$ denote the number of queries required to make the error $(1- delta)^Q$ below $2^(-128)$.

We consider proximity parameters $delta$ close to the Johnson bound (@tab:fold_numbers) and close to capacity (@tab:fold_capacity).





#paragraph[Proximity up to the Johnson bound.]  In @tab:fold_numbers, we take a slack parameter $eta > 0$ and we let $delta$ be a proximity parameter such that $delta dot blockclength$ is an integer and $delta < 1 - sqrt(1 - hamming(cal(C))) - eta$, i.e. $delta$ is below the Johnson bound of $cal(C)$ by the additive term $eta$. In this case, $cal(C)$ and its interleavings are $(delta, L)$-list decodable with $L = floor(1 \/ (2 dot eta dot sqrt(1 - hamming(cal(C)))))$ (see Section @s:linear_codes).

The first part of @tab:fold_numbers describes the list size and number of queries $Q$ for such a code. In the  second part, the rows BEEP, BEEP with MCA, and Affine BEEP, describe the error (in bits) of a folding round in @c:BEEP taking $k=2$.  The rows BEEP and Affine BEEP apply to an arbitrary linear code, while BEEP with MCA applies to Reed-Solomon codes and uses the second part of @t:beep_soundness. The rows DEEP, MCA, and Affine MCA describe analogous errors for the works @deep@DKT26@CWYZ26.  "Affine MCA" has no entry when the hypothesis $blockclength dot eta^2 ≥ 4\/rho$ does not hold. Affine BEEP uses the error from @t:affine_main_0.

The third and last part of @tab:fold_numbers  shows the number of DEEP samples required to make the sampling error $kappa_(sans("pin")) + kappa_(sans("sample"))$  be below $2^(-128)$.


#[
#show figure.caption: set align(left)
// the rules of the two tables, the line that names a group of rows, the name of a row of a group, and the header of a column
#let thickrule = table.hline(stroke: 0.8pt)
#let thinrule = table.hline(stroke: 0.5pt)
#let faintrule = table.hline(stroke: 0.25pt + gray)
#let group(span: 6, body) = table.cell(colspan: span, inset: (top: 5.5pt, bottom: 2.5pt), emph(body))
#let row(body) = pad(left: 1em, body)
#let slack(c) = [$eta =$ #c]
#figure(
  {
    set text(size: 10pt, hyphenate: false)
    set par(justify: false)
      table(
        columns: (auto,) * 6,
        column-gutter: 1fr,
        stroke: none,
        align: (x, y) => if x == 0 { left + horizon } else { center + horizon },
        inset: (x: 3pt, y: 3.6pt),
        thickrule,
        [slack to the Johnson bound], ..foldcells("eta").map(slack),
        thinrule,
        [list size $L$], ..foldcells("list"),
        [number of queries $Q$], ..foldcells("queries"),
        thinrule,
        group[Error of the fold round, in bits],
        row[DEEP @deep (sampling and folding together)], ..foldcells("deep"),
        row[MCA @DKT26[Thm 4.4]], ..foldcells("mca"),
        row[Affine MCA @CWYZ26[Thm 1.1]], ..foldcells("affine-mca"),
        faintrule,
        row[BEEP, @t:beep_soundness (first part)], ..foldcells("beep-fold"),
        row[BEEP with MCA, @t:beep_soundness (second part)], ..foldcells("mca-fold"),
        row[Affine BEEP, @t:affine_main_0], ..foldcells("affine-fold"),
        thinrule,
        group[Number of sample points $numsamples$, for a sampling error of at most #foldnum("target")],
        row[BEEP], ..foldcells("beep-points"),
        row[BEEP with MCA], ..foldcells("mca-points"),
        row[Affine BEEP], ..foldcells("affine-points"),
        thickrule,
      )
  },
  caption: [
    Example numbers appearing in @c:BEEP when using a code $cal(C)$ of $codedim = #foldnum("ell")$ and rate $rho = #foldnum("rate")$ over a field with #foldnum("field") elements, for $delta$ at distance $eta$ from the Johnson bound, and for a fold of $k = 2$ rows. Errors are in bits. See above for more details.
  ],
) <tab:fold_numbers>
]


#paragraph[Proximity up to capacity.] In @tab:fold_capacity we let $delta$ be at distance $eta$ from capacity, i.e. we take $delta = 1 - rho - eta$ for some $eta >0$. We assume that $hamming(cal(C)) > delta$ and that $cal(C)$ and its interleavings $interleavedcode(k)$ are $(delta, L)$-list decodable with $L = #foldnum("hyp:list")$. We stress that this code is hypothetical, and that a code with these properties may not exist. The numbers we provide here are only meant to give an idea of how our results may look beyond the Johnson bound when codes have list sizes that are only "mildly exponential". We pose as open problem finding efficiently encodable codes with this list decodability profile.

The first part of @tab:fold_capacity shows the number of queries $Q$ and the fold error in @c:BEEP, which by our choice of $t_j$. As with @tab:fold_numbers, second part shows the  $m$ of DEEP sample points the verifier needs to send, to make the sampling error $kappa_(sans("pin")) + kappa_(sans("sample"))$ be below $2^(-128)$. We describe $m$ for the cases when the number of rows $k$ is either $2$ or #foldnum("hyp:k"). For @revisited, we  indicate the  minimum $m$ required so that the folding error in @revisited is  at most #foldnum("fold:error"), as ours,  and so that the prior errors are at most $2^(-128)$.


The third part of @tab:fold_capacity indicates the total number of evaluations at DEEP samples sent by the prover in @c:BEEP.  Concretely,  the prover sends $(1 + log k) dot numsamples$ evaluations, i.e. $numsamples$ after the samples and $numsamples$ in each fold round (we use the optimization from @r:one_vector to avoid having to send $2 dot numsamples$ at each fold round). 





Regarding the reported number of evaluations for @revisited. The results in @revisited are not immediately compatible with a sumcheck-based construction such as @c:BEEP (indeed @revisited does not provide any IOPP). This is because the main result of @revisited folds the $k$ rows of an interleaved code at once via a random linear combination of the rows, where each row but the first is multiplied by an independent uniformly random challenge. Even if it were, for each row, $m$ evaluations need to be provided, and hence the total number of evaluations required would be #box[$m dot k$], while as we discussed ours is $m dot (log k +1)$ (where $m$ is the number of sample points of each approach).  The numbers for @revisited all use their technique  of having two batches of DEEP samples.  We plan to incorporate this technique to our work in a future update.


#[
#show figure.caption: set align(left)
// the rules of the two tables, the line that names a group of rows, the name of a row of a group, and the header of a column
#let thickrule = table.hline(stroke: 0.8pt)
#let thinrule = table.hline(stroke: 0.5pt)
#let faintrule = table.hline(stroke: 0.25pt + gray)
#let group(span: 6, body) = table.cell(colspan: span, inset: (top: 5.5pt, bottom: 2.5pt), emph(body))
#let row(body) = pad(left: 1em, body)
#let slack(c) = [$eta =$ #c]
#figure(
  {
    set text(size: 10pt, hyphenate: false)
    set par(justify: false)
      table(
        columns: (auto,) * (1 + foldcells("eta", part: "b").len()),
        column-gutter: 1fr,
        stroke: none,
        align: (x, y) => if x == 0 { left + horizon } else { center + horizon },
        inset: (x: 3pt, y: 3.6pt),
        thickrule,
        [slack to capacity], ..foldcells("eta", part: "b").map(slack),
        thinrule,
        [number of queries $Q$], ..foldcells("queries", part: "b"),
        [error of a fold round, in bits (@t:beep_soundness)], ..foldcells("fold", part: "b"),
        thinrule,
        group(span: 1 + foldcells("eta", part: "b").len())[Number of sample points $numsamples$ for a fold of $k$ rows, for a sampling error of at most #foldnum("target")],
        row[$k = 2$], ..foldcells("points", part: "b"),
        faintrule,
        row[$k = #foldnum("hyp:k")$], ..foldcells("once", part: "b"),
        faintrule,
        row[any $k$, @revisited[Thm 3.1]], ..foldcells("fty", part: "b"),
        thinrule,
        group(span: 1 + foldcells("eta", part: "b").len())[Total number of evaluations that the prover sends:  $m dot (log(k)+1)$ for our results and $k dot m$ in @revisited.],
        row[$k = 2$], ..foldcells("evals-points", part: "b"),
        row[$k = 2$, @revisited[Lemma 3.3]], ..foldcells("evals-fty-two", part: "b"),
        faintrule,
        row[$k = #foldnum("hyp:k")$], ..foldcells("evals-once", part: "b"),
        row[$k = #foldnum("hyp:k")$, @revisited[Thm 3.1]], ..foldcells("evals-fty-k", part: "b"),
        thickrule,
      )
  },
  caption: [
    Example numbers for a hypothetical linear code of dimension $codedim = #foldnum("ell")$ and rate $rho = #foldnum("rate")$ over a field with #foldnum("field") elements that, like its interleavings, has list size #foldnum("hyp:list") for $delta$ at distance $eta$ from capacity. See above for more details.
  ],
) <tab:fold_capacity>
]



#paragraph[Which configuration to use.] In @c:BEEP the samples are made once for the $r = log k$ folds of the $k$ rows. To fold more than $k$ rows we can compose several executions of the construction, each with its own samples.#footnote[When performing this composition, the new oracle in Round 1 and subsequent queries at Round 2 can be skipped, see @c:BEEP.] We now discuss which $k$ to use, i.e. how many folds to make with the same samples. We measure the cost by the number of evaluations that the prover sends.

Let $numsamples$ be the number of sample points we would make if $k = 2$ (so as to have $kappa_(sans("sample"))< 2^(-lambda).$). For  $k = 2^r$ and the parameter choice $p_j=1\/|FF|$ (which is preferred when $|FF|≤2^(lambda)$, cf. @r:beep_thresholds), the construction needs about #box[$numsamples + r - 1$] sample points, since then the error of the DEEP sampling round is $kappa_(sans("sample")) = sum_(i in [r]) epsilon^(sans("DEEP"))_i dot |FF|^(i-1)$ (again, see @r:beep_thresholds). Hence each additional fold costs about one more DEEP sample point. Because of this, the prover sends about #box[$(1 + r) dot (numsamples + r - 1)$] evaluations, i.e. about #box[$numsamples + r + (numsamples - 1)\/r$] evaluations for each fold. This is smallest when $r$ is about $sqrt(numsamples - 1)$. Concretely:

1. For proximity parameters up to the Johnson bound, $numsamples$ is small, and hence so is the best $k$. For example when  $numsamples = #foldnum("points")$  the best choice is $k = #foldnum("guide:best")$, and  for $numsamples = #foldnum("points:mca")$  (the one we would use if $cal(X)$ is an RS code and $delta$ is below the Johnson bound), the best choice is $k = #foldnum("guide:mca:best")$. For further examples, with $m=4$, folding #foldnum("guide:rows") rows takes #foldnum("guide:k4") evaluations with $k = 4$, against #foldnum("guide:k2") with $k = 2$ and #foldnum("guide:k16") with $k = #foldnum("guide:rows")$. When $m=2$ folding takes #foldnum("guide:mca:k2") evaluations with $k = 2$ (depending on the slack), against #foldnum("guide:mca:k16") with $k = #foldnum("guide:rows")$.

2. For larger proximity parameters and list sizes, $numsamples$ is larger, and hence so is the best $k$. For example for  $numsamples = #foldnum("hyp:points")$ (see @tab:fold_capacity)  the best choice is about $k = #foldnum("guide:hyp:best")$. Folding #foldnum("hyp:k") rows, as in @tab:fold_capacity, takes #foldnum("guide:hyp:once") evaluations in one execution of @c:BEEP, i.e. with $k = #foldnum("hyp:k")$, against #foldnum("guide:hyp:half") with one execution of @c:BEEP with $k = #foldnum("guide:hyp:half:k")$ followed by one with $k = 2$. It takes  #foldnum("guide:hyp:k2") when performing $16$ executions with $k = 2$.

All these numbers were computed with the script `paper/scripts/fold_numbers.py` in our repository.

= BEEP with affine folding for Reed-Solomon codes<s:affine>

#let Cplus = $cal(C)^+$
#let chal = $FF^(sans("lin"))[X]$
#let RS(e) = $sans("RS")_(#e)$
#let ratlines = $cal(L)^(1)[chal arrow FF(X)]$
#let emul = $dot.o$
#let Cpair = $cal(C)_theta^(equiv 2)$


As we mentioned, in the context of Reed-Solomon codes, in @polygero and @CWYZ26, the authors propose, instead of sampling challenges $alpha$ in $FF$, to sample low degree polynomials. @CWYZ26 specifically samples $alpha$ in the set of linear polynomials $chal$, so that $alpha=alpha(X)= sigma + tau dot X$ for some random $sigma, tau in FF$. We refer to  Section @s:contributions for more details on @polygero@CWYZ26.

In this section we adapt the results from Section @s:better_pretenders to the same setting as @CWYZ26, i.e. we sample folding challenges $alpha$ in $chal$ instead of in $FF$. As a result,  the fraction of folding challenges that are DEEP-MCA-bad goes from $(delta dot blockclength + 1)\/|FF|$ (@t:main_thm, without agreement loss) to $2\/|FF|$ (@t:affine_main_0).These techniques apply specifically to Reed-Solomon codes, and not to any linear codes as those of Sections @s:better_pretenders and @s:BEEP_fold.

In  @r:affine_pairs we briefly outline how an IOPP using @t:affine_main_0 would look like, following  @CWYZ26[Section 5].
We only mention one point to keep in mind when using @t:affine_main_0. In particular, we address one technical subtlety of @CWYZ26 and our result. This is that both results consider Correlated Agreement with a set of pairs of codewords $Cpair$, which is slightly larger than the interleaved code $interleavedcode(2)$ of the Reed-Solomon code $cal(C)$ at hand.  @r:affine_pairs discusses how to obtain Correlated Agreement with $interleavedcode(2)$, which is a technique presented in @CWYZ26[Section 5].

== Affine pretender codewords and consistency


Fix $blockclength$ distinct elements $x_1, dots, x_blockclength in FF$. For an integer $e$ with $1 ≤ e ≤ blockclength$, we let $RS(e) subset FF^blockclength$ be the Reed-Solomon code of dimension $e$ with evaluation domain ${x_1, dots, x_blockclength}$, i.e.
$
RS(e) := {(p(x_1), dots, p(x_blockclength)) | p in FF[X], thick deg(p) < e}.
$
We identify each codeword of $RS(e)$ with its polynomial of degree less than $e$. This way, given a codeword $c$ and $x in FF$, we write $c(x)$ for the value of this polynomial at $x$.

We fix a code dimension $codedim ≥ 1$ and we let
$
cal(C) := RS(codedim), quad quad Cplus := RS(codedim + 1).
$
Given a polynomial $p in FF[X]$ and a word $u in FF^blockclength$, we write $p dot u$ for the word
$
(p(x_1) dot u_1, dots, p(x_blockclength) dot u_blockclength) in FF^blockclength
$<e:poly_times_word>



 Let $chal := {sigma + tau dot X | sigma, tau in FF} subset FF[X]$ be the set of linear polynomials on $FF$. As in Section @s:better_pretenders, fix two linear maps $theta_i (Y):= a_i + d_i dot Y$, $i=1,2$, with[Section] @s:better_pretenders, $a_1 dot d_2 != a_2 dot d_1$. Given two words $u_1, u_2in FF^blockclength$ and a folding challenge $alpha in chal$, we define the $alpha$-fold of $u_1, u_2$ as the word (recall our notation convention from @e:poly_times_word)
$
theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2 in FF^blockclength.
$
Note that  if $c_1, c_2 in cal(C)$, then the folded word $theta_1(alpha) dot c_1 + theta_2(alpha) dot c_2$ belongs to $Cplus$ for all $alpha in chal$.

For technical reasons, we will need to work with pairs of codewords $c_1, c_2 in Cplus$ whose fold belongs to $Cplus$ for all $alpha in chal$ #albert-postponable[Explain why. Overall, I need a good intutive explanation of the role of the degree differences in the affine fold]. These are precisely those in
$
Cpair := {(c_1, c_2) in Cplus times Cplus | d_1 dot c_1 + d_2 dot c_2 in cal(C)}.
$
In @CWYZ26, $Cpair$ is the set $Cplus times cal(C)$, which corresponds to the specific setting $lmap_1(alpha)=1$, $lmap_2(alpha)=alpha$, which is the one considered in @CWYZ26.

\
Let $u_1, u_2 in FF^blockclength$ be two words and let $delta in (0,1)$. Given $S subset [blockclength]$, we say that $(u_1, u_2)$ has #emph[Correlated Agreement with $Cpair$ over $S$ up to one position] if there exist a pair $(c_1, c_2) in Cpair$ and a set $S' subset S$ with $|S'| ≥ |S| - 1$ such that $u_1$ agrees with $c_1$ on $S'$ and $u_2$ agrees with $c_2$ on $S'$. This is the notion of Section @s:better_pretenders with agreement loss $s = 1$, for pairs from $Cpair$ instead of pairs of codewords of $cal(C)$.

#definition[Pretender codeword][
  Let $u_1, u_2 in FF^blockclength$ be two words and let $alpha in chal$. We say that a codeword $c in Cplus$ is an #emph[$alpha$-pretender] (with respect to $u_1, u_2$) if $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$ and $c$ agree on a set $S subset [blockclength]$ of size $|S| ≥ (1-delta) dot blockclength$ such that $(u_1, u_2)$ does not have Correlated Agreement with $Cpair$ over $S$ up to one position. We say that $alpha$ is #emph[MCA-bad] (with respect to $u_1, u_2$) if there exists an $alpha$-pretender.
]<d:affine_pretender>



#let evalmap = $vb(phi)$
#let samples = $vb(z)$


Let $numsamples≥ 1$ be a parameter. Given $samples=(z_1, dots, z_numsamples) in FF^numsamples$, let $evalmap_vb(z): FF[X] -> FF^numsamples$ consist of evaluating a polynomial at the entries of $samples$, i.e.
$
evalmap_samples (p) := (p(z_1), dots, p(z_numsamples)) in FF^numsamples.
$
This will be our zero evader, and is precisely the univariate evader from Section @s:zero_evaders  applied to the coefficients of $p$.

Given $vb(b), vb(b)' in FF^numsamples$ we write $vb(b) emul vb(b)' in FF^numsamples$ for the  entrywise product of $vb(b)$ and $vb(b)'$. For any two $p,p' in FF[X]$ we have $evalmap_samples (p dot p') = evalmap_vb(z) (p) emul evalmap_vb(z) (p')$.

#definition[Consistency of MCA-bad elements $alpha in chal$ with $samples in FF^numsamples$][
  Let $alpha in chal$ and $c in Cplus$. Given $vb(z) in FF^numsamples$ and $vb(b)_1, vb(b)_2 in FF^numsamples$, we say that $(alpha, c)$ is _consistent_ with $(vb(z), vb(b)_1, vb(b)_2)$ if
  $
    evalmap_vb(z) (c) = evalmap_vb(z) (theta_1(alpha)) emul vb(b)_1 + evalmap_vb(z) (theta_2(alpha)) emul vb(b)_2.
  $
  When $alpha$ is MCA-bad and there exists an $alpha$-pretender $c in Cplus$ such that $(alpha, c)$ is consistent with $(vb(z), vb(b)_1, vb(b)_2)$, we say that $alpha$ is a _DEEP-MCA-bad challenge_ with respect to $vb(z), vb(b)_1, vb(b)_2$ and $u_1, u_2$.
]<d:affine_consistency>

The DEEP-MCA-bad challenges of this section are the affine analogue of the folding challenges $alpha$ of Section @s:better_pretenders that have an $alpha$-pretender $c$ with respect to $u_1, u_2$ and $interleavedcode(2)$ such that $(alpha, c)$ is consistent (see @d:bad_challenge). The DEEP-MCA-bad challenges of that definition have instead a consistent pretender with respect to a constrained code. In this section we do not consider linear constraints, nor the constrained codes of @d:constrained_code. We leave that, and the subsequent construction of an IOPP with affine folds, as possible future work.

For intuition, for an honest prover $vb(b)_1, vb(b)_2$ will be  values $evalmap_vb(z) (c_1), evalmap_vb(z) (c_2)$, where $(c_1, c_2) in interleavedcode(2)$  are $delta$-close to $u_1$ and $u_2$.


== The affine version of @t:main_thm
We now state and prove the affine version of @t:main_thm. We refer to @r:using_main_thm and to @r:affine_pairs below for explanations on how to use it inside a code-based PCS (see also Section @s:IOR).

#theorem[For most $vb(z) in FF^numsamples$, there are few DEEP-MCA-bad challenges $alpha in chal$][
  Let $delta in (0,1)$ and let $L$ be such that $Cplus$ is $(delta, L)$-list decodable. Let $u_1, u_2 in FF^blockclength$ be two words.

  For each $vb(z) in FF^numsamples$ and $vb(b)_1, vb(b)_2 in FF^numsamples$, let $A_(vb(z), vb(b)_1, vb(b)_2) subset chal$ be the set of DEEP-MCA-bad challenges with respect to $vb(z), vb(b)_1, vb(b)_2, u_1, u_2$. Let $vb(b)_1^*, vb(b)_2^*$ be such that $|A_(vb(z), vb(b)_1^*, vb(b)_2^*)|$ is maximal for fixed $vb(z), u_1, u_2$, and denote $A_vb(z) := A_(vb(z), vb(b)_1^*, vb(b)_2^*)$. Let
  $
    N := max lr(( |FF|, thick ((delta dot blockclength + 2) dot (delta dot blockclength + 1)) / 2 )).
  $
  Then for any integer $t ≥ N + 1$,
  $
    Pr_(vb(z) <- FF^numsamples)[ abs(A_vb(z)) ≥ t] ≤ ((|FF|^2 dot L)^3 dot ((codedim + 1) \/ |FF|)^numsamples) / (t dot (t-1) dot (t - N)).
  $<e:affine_bound_0>
]<t:affine_main_0>

Assuming $N=|FF|$ and taking $t =2N$ we obtain
 $
    Pr_(vb(z) <- FF^numsamples)[ abs(A_vb(z)) ≥ t] ≤ frac((|FF| dot L)^3,3)dot lr(( frac(codedim+1,|FF|) ))^numsamples
  $
We proceed to prove @t:affine_main_0. The proof is almost a word-by-word adaptation of that of @t:main_thm to the new definitions introduced above. The main difference is in @l:few_bad_points_on_line, which states that a parameterized line contains few pretenders. In its affine version, this is a generalization of @CWYZ26[Lemma 4.4] with a slightly better bound, and arbitrary folding weights $lmap_1(alpha), lmap_2(alpha)$ and proximity parameter $delta$. We include a proof for completeness.

 We start with a new definition of parameterized lines. Below, $FF(X)$ denotes the set of all rational functions over $FF$, on the variable $X$.

#definition[Parameterized lines for the affine fold][
  We let $ratlines$ be the set of all maps $lmap: chal arrow FF(X)$ of the form $lmap(alpha) = F_lmap + alpha dot G_lmap$ for some $F_lmap, G_lmap in FF(X)$. Given $lmap in ratlines$, we let $im(lmap) = {(alpha, lmap(alpha)) | alpha in chal} subset chal times FF(X)$, and we call $im(lmap)$ a #emph[parameterized line].
]




#lemma[A parameterized line contains few pretenders, for the affine fold; analogue of @l:few_bad_points_on_line; slight generalization of @CWYZ26[Lemma 4.4]][
  Let $u_1,u_2 in FF^blockclength$ be two words, and let $lmap in ratlines$. Let $A_(lmap)^(sans("pret")) subset chal$ be the set of all  $alpha in chal$ such that $lmap(alpha) in Cplus$ and $lmap(alpha)$ is an $alpha$-pretender with respect to $u_1,u_2$. Then
  $
    |A_(lmap)^(sans("pret"))| ≤ max lr(( |FF|, thick ((delta dot blockclength + 2) dot (delta dot blockclength + 1)) / 2 )) = N.
  $
]<l:few_bad_points_on_line_0>
#proof[
  Fix $lmap = F_lmap + G_lmap dot Y in ratlines$. Recall that $theta_i (Y):= a_i + d_i dot Y$, $i=1,2$, with $a_1 dot d_2 != a_2 dot d_1$. As in the proof of @l:few_bad_points_on_line, since $a_1 dot d_2 != a_2 dot d_1$ there exist $F_1, F_2 in FF(X)$ such that $lmap(Y) = theta_1(Y) dot F_1 + theta_2(Y) dot F_2$ as polynomials on $Y$ (it suffices to solve the system of equations over the field $KK:=FF(X)$ obtained by equating the coefficients of the linear polynomials on $Y$ on both sides).


  Let $V subset chal$ be the set of all  $alpha in chal$ such that $lmap(alpha) in Cplus$. Note that $chal$ is a linear space of dimension two over $FF$. We claim that either $V = chal$ or $|V| ≤ |FF|$. If $V$ is empty there is nothing to prove, so assume that $V$ contains some $alpha_0$. Let $W subset chal$ be the set of all $beta in chal$ such that $beta dot G_lmap in Cplus$. Since $Cplus$ is an $FF$-vector space, $W$ is an $FF$-vector subspace of $chal$. Now, since $lmap(alpha_0) in Cplus$, an element $alpha in chal$ belongs to $V$ if and only if $(alpha - alpha_0) dot G_lmap in Cplus$, i.e. if and only if $alpha - alpha_0 in W$. It follows that $V = {alpha_0 + beta | beta in W}$, and so $|V| = |W|$. But  $W$ is an $FF$-vector space of dimension $≤2$, hence either $|V| ≤ |FF|$ or , or  $V = chal$.

  By definition $A_lmap^(sans("pret")) subset V$. Hence if $V != chal$, we have $|A_lmap^(sans("pret"))| ≤ |FF|$ and we are done. Hence assume $V=chal$. We claim that  $(F_1, F_2) in Cpair$. Indeed, since $V=chal$, we have $(theta(0), theta(1) - theta(0), theta(X) - theta(0)) = (F_lmap, G_lmap, X dot G_lmap) in Cplus^3$, meaning $F_lmap in Cplus$ and $G_lmap in cal(C)$.  We know that the following equality of polynomials holds
  $
  lmap(Y) = theta_1(Y) dot F_1 + theta_2(Y) dot F_2 = (a_1 dot F_1+ a_2 dot F_2) +  (d_1 dot F_1 + d_2 dot F_2) dot Y
  = F_lmap + Y dot G_lmap
  $
  and so $a_1 dot F_1 + a_2 dot F_2 = F_lmap in Cplus$ and $d_1 dot F_1 + d_2 dot F_2 = G_lmap in cal(C)$. Since $a_1 dot d_2 != a_2 dot d_1$, solving this system we obtain that $F_1$ and $F_2$ are linear combinations of $F_lmap$ and $G_lmap$ with coefficients in $FF$, and so $F_1, F_2 in Cplus$. Hence  $(F_1, F_2) in Cpair$, as claimed.

  Similarly as in @l:few_bad_points_on_line, define $
    D := {i in [blockclength] | u_1(i) != F_1(x_i) " or " u_2(i) != F_2(x_i)} subset [blockclength].
  $

  Looking ahead, from here on the proof is analogous to that of @l:few_bad_points_on_line, except that the sets $S_alpha inter D$ (for $alpha in A_lmap^(sans("pret"))$) contain at least $2$ elements instead of $1$ (as in that proof with an agreement loss of one position, instead of none), and, for $alpha != alpha'$, these sets pairwise intersect on at most one element, instead of being pairwise disjoint.

   Let $alpha in A_lmap^(sans("pret"))$. Since $lmap(alpha)$ is an $alpha$-pretender, there is a set $S_alpha subset [blockclength]$ where $lmap(alpha)$ and $theta_1(alpha) dot u_1 + theta_2(alpha) dot u_2$ agree, with $|S_alpha| ≥ (1-delta) dot blockclength$ and such that $(u_1, u_2)$ does not have Correlated Agreement with $Cpair$ over $S_alpha$ up to one position. We argue that $|S_alpha inter D| ≥ 2$. Indeed, assume towards contradiction that $|S_alpha inter D| ≤ 1$, and let $S_alpha ' := S_alpha \\ D$. Then $S_alpha ' subset S_alpha$ is a set of size $≥ |S_alpha| -1$ over which $u_1,u_2$ agree with $F_1, F_2$, respectively (by definition of $D$). Since $(F_1, F_2) in Cpair$, this means that $(u_1, u_2)$ has Correlated Agreement with $Cpair$ over $S_alpha$ up to one position, a contradiction. Hence $|S_alpha inter D| ≥ 2$ for all $alpha in A_lmap^(sans("pret"))$.

 We now claim that for every two distinct  $alpha, alpha' in A_lmap^(sans("pret"))$ the set $(S_alpha inter D) inter (S_(alpha') inter D)$ has at most one element. Indeed, let $i in [blockclength]$ be an element of such set. Then #albert-postponable[Isn't it weird how $u_i$'s are indexed with $[blockclength]$?]
  $
    theta_1(alpha(x_i)) dot u_1(i) + theta_2(alpha(x_i)) dot u_2(i) =   theta_1(alpha(x_i)) dot F_1(x_i) + theta_2(alpha(x_i)) dot F_2(x_i),
  $
  and similarly for $alpha'$. Since $i in D$, the vector $(u_1(i) - F_1(x_i), u_2(i) - F_2(x_i))$ is nonzero, and so the vectors $(theta_1(alpha(x_i)), theta_2(alpha(x_i)))$ and $(theta_1(alpha'(x_i)), theta_2(alpha'(x_i)))$ are linearly dependent. Hence the determinant of $((a_1 + alpha(X) dot d_1, a_2 + alpha(X) dot d_2), (a_1 + alpha'(X) dot d_1, a_2 + alpha'(X) dot d_2))$ vanishes at $x_i$.  This determinant equals $(alpha(X)-alpha'(X)) dot (a_2 dot d_1 - d_2 dot a_1)$. Since we assumed $a_2 dot d_1 != d_2 dot a_1$, we have $alpha(x_i) = alpha'(x_i)$. Since $alpha!= alpha'$ are polynomials of degree at most one, there is at most one $i in D$ satisfying  $alpha(x_i) = alpha'(x_i)$.  This proves the claim.


  Because of the claim, every subset of $D$ with two elements is contained in $S_alpha$ for at most one $alpha in A_lmap^(sans("pret"))$. By the same argument as in the proof of @l:few_bad_points_on_line we have $|S_alpha inter D| ≥ |D| - delta dot blockclength$. Let $g := max(2, |D| - delta dot blockclength)$ so that $|S_alpha inter D|≥ g$ for all $alpha in A_lmap^(sans("pret"))$. Now,  double counting the set $E= {(alpha, {i,j}) | alpha in A_lmap^(sans("pret")),  {i,j} subset S_alpha inter D, thick i!=j}$,
  $
   |A_lmap^(sans("pret"))| dot (g dot (g-1)) / 2 ≤ |E| ≤  (|D| dot (|D| - 1)) / 2
  $
  where the second inequality uses that every subset of $D$ with two elements is contained in at most one $S_alpha$. Now
  if $|D| ≤ delta dot blockclength + 2$ then $g = 2$ and we are done. Otherwise $g = |D| - delta dot blockclength$ and
  $
    |A_lmap^(sans("pret"))| ≤ frac(|D|, |D| - delta dot blockclength) dot frac(|D| - 1, |D| - delta dot blockclength - 1) < frac(delta dot blockclength + 2, 2) dot (delta dot blockclength + 1),
  $
  completing the proof.
]
Equipped with @l:few_bad_points_on_line_0, we now prove @t:affine_main_0 by adapting word by word the proof of @t:main_thm to the affine folding setting.

\
#proof[Proof of @t:affine_main_0][
  We follow the proof of the first part of @t:main_thm, with the DEEP-MCA-bad challenges of @d:affine_consistency in place of those of @d:bad_challenge, instantiated with $cal(C)$ a Reed-Solomon code, taking challenges $alpha in chal$ instead of in $FF$, and using the parameterized lines $ratlines$ instead of $linfuns$. We go through the proof and explain in what ways it is the same as that of @t:main_thm and, when it is not, we explain how to modify the proof to our setting.

  First, let $(alpha_i, v_i)_(i in [3]) in (chal times Cplus)^3$ with $alpha_1, alpha_2, alpha_3$ pairwise distinct, and let
  $
    U((alpha_i, v_i)_(i in [3])) := (alpha_3 - alpha_1) dot (v_2 - v_1) - (alpha_2 - alpha_1) dot (v_3 - v_1).
  $
   $U((alpha_i, v_i)_(i in [3]))$ is a polynomial of degree at most $codedim + 1$ (unlike in @t:main_thm where it has degree $≤ codedim$). The analogue of @l:colinear holds: $(alpha_i, v_i)_(i in [3])$ belongs to the same parameterized line from $ratlines$ if and only if $U((alpha_i, v_i)_(i in [3])) = 0$ as a polynomial. The proof goes through exactly as in @l:colinear,  where now operations take place in $FF(X)$ rather than in $FF$.

  The analogue of @l:colinear_zero holds as well. Concretely,  let $vb(z) in FF^numsamples$ and assume that $(alpha_i, v_i)$ is consistent with $(vb(z), vb(b)_1, vb(b)_2)$ for all $i in [3]$. Then we claim that
  $
    evalmap_vb(z) (U((alpha_i, v_i)_(i in [3]))) = vb(0).
  $
  Indeed, following the proof of @l:colinear_zero, let $vb(b)' := d_1 dot vb(b)_1 + d_2 dot vb(b)_2$. By the consistency assumption, $evalmap_z (v_i) - evalmap_z (v_1) = (evalmap_z (alpha_i) - evalmap_z (alpha_1)) emul vb(b)'$ for both $i = 2, 3$. Now the proof follows as in @l:colinear_zero, using the linearity of $evalmap_vb(z)$ and the definition of $U((alpha_i, v_i)_(i in [3]))$.

  Next, let $T_vb(z)$ be defined in the exact same way as the set $T_z$ in Section @s:better_pretenders, using  triples of tuples $(alpha, c) in chal times Cplus$ such that $c$ is an $alpha$-pretender, instead of the tuples of the set $P$ of that section, and, of course, using the affine versions of the definitions of $alpha$-pretenders and consistency. Then the same proof as that of  the first inequality of @l:third_moment_bound yields
  $
    |A_vb(z)| dot (|A_vb(z)| - 1) dot (|A_vb(z)| - N) ≤ |T_vb(z)|.
  $
  It suffices to use @l:few_bad_points_on_line_0 with the bound $|A_lmap^(sans("pret"))|≤ N$ instead of the bound $|A_lmap^(sans("pret"))|≤ delta dot blockclength +1$ given by @l:few_bad_points_on_line without agreement loss. That is, for each $alpha in A_vb(z)$ we fix an $alpha$-pretender $c_alpha$ such that $(alpha, c_alpha)$ is consistent with $(vb(z), vb(b)_1^*, vb(b)_2^*)$, and @l:few_bad_points_on_line_0 takes the place of @l:pretenders_on_line: every parameterized line contains at most $N$ of the tuples $(alpha, c_alpha)$.

  Finally, let $P subset chal times Cplus$ be the set of all tuples $(alpha, c)$ such that $c$ is an $alpha$-pretender. Since $Cplus$ is $(delta, L)$-list decodable, $|P| ≤ |chal| dot L = |FF|^2 dot L$. Let $(alpha_i, c_i)_(i in [3]) in P^3$ be such that $U((alpha_i, c_i)_(i in [3])) != 0$. Then since $U((alpha_i, c_i)_(i in [3]))$ is a polynomial of degree at most $codedim+1$ (note that in @t:main_thm it would be of degree at most $codedim$), there are at most $(codedim + 1)^numsamples$ elements $vb(z) in FF^numsamples$ such that the triple belongs to $T_vb(z)$. Using now the same double counting arugment as in the proof of @t:main_thm,
  $
   t dot (t-1) dot (t -N) dot |cal(Z)_t| ≤ sum_(vb(z) in cal(Z)_t) |T_(vb(z))|  ≤ sum_(vb(z) in FF^numsamples) |T_vb(z)| ≤ (|FF|^2 dot L)^3 dot (codedim + 1)^numsamples,
  $
  where $cal(Z)_t$ is the set of tuples $vb(z) in FF^numsamples$ such that $|A_vb(z)| ≥ t$. Again, this completes the proof since $Pr_(vb(z) <- FF^numsamples)[ |A_vb(z)| ≥ t| ] = |cal(Z)_t|\/|FF|^numsamples$.
]



#remark[Correlated Agreement with $interleavedcode(2)$ instead of $Cpair$][
In @d:affine_pretender we ask for Correlated Agreement with $Cpair$, and not with $interleavedcode(2)$, i.e. with pairs of codewords of $cal(C)$ as in Section @s:better_pretenders. The set $Cpair$ strictly contains $interleavedcode(2)$, and so, when a codeword $c in Cplus$ agrees with the $alpha$-fold of two words $u_1, u_2$ on a subset of $[blockclength]$ of size at least $(1-delta) dot blockclength$, and $c$ is not an $alpha$-pretender, we obtain a pair from $Cpair$ that is close to $(u_1, u_2)$, and this pair need not belong to $interleavedcode(2)$. Here and below, we say that a pair of codewords $(c_1, c_2)$ is #emph[close] to a pair of words $(w_1, w_2)$ if there is a subset of $[blockclength]$ of size at least $(1-delta) dot blockclength - 1$  where $w_1$ agrees with $c_1$ and $w_2$ agrees with $c_2$.

  In a bigger protocol, for example when aiming to build an IOR from $cal(R)_(interleavedcode(2))$ to $cal(R)_cal(C)$ using affine folds, one would instead prefer to obtain a pair from $interleavedcode(2)$ instead of $Cpair$. This can be ensured  using the methods described in @CWYZ26[Section 5]. To do so, one can have an initial communication round where the verifier samples an additional challenge $xi in FF$, and replaces the words $u_1$ and $u_2$ by $u'_1:=u_1$  and $u'_2:=u_2 + xi dot u_1$, and then proceeds to perform the DEEP sampling and the affine folding with these two words instead of $u_1$ and $u_2$. One also performs analogous linear changes on the witness and any linear constraints placed on the witness.

  The reason this works is the following. Let $Lambda$ be the set of all pairs of codewords of $Cplus$ that are close to the original words $(u_1, u_2)$. Note that $Lambda$ does not depend on $xi$, since $u_1, u_2$ are fixed before $xi$ is sampled. On the other hand, the pairs of codewords of $Cplus$ that are close to the new words $(u'_1, u'_2)$ are the pairs $(c_1, c_2 + xi dot c_1)$ with $(c_1, c_2) in Lambda$.

  Now let $(c_1, c_2) in Lambda$. If $(c_1, c_2)$ belongs to $interleavedcode(2)$, then so does $(c_1, c_2 + xi dot c_1)$, for all $xi in FF$. Otherwise we claim that $(c_1, c_2 + xi dot c_1)$ belongs to $Cpair$ for at most one $xi in FF$. Indeed, let $s_1, s_2 in FF$ be the  coefficients of the monomial $X^codedim$ of $c_1$ and $c_2$, which are not both zero. By definition of $Cpair$, the pair $(c_1, c_2 + xi dot c_1)$ belongs to $Cpair$ if and only if $d_1 dot s_1 + d_2 dot (s_2 + xi dot s_1) = 0$. Here we assume that $d_2 != 0$ (this is the case for the folding maps $(theta_1, theta_2)=(1, alpha)$ and $(1-alpha, alpha)$). Then this equation has at most one solution $xi$, proving the claim.

  Hence there are at most $|Lambda|$ elements $xi in FF$ for which some pair from $Cpair$ that is close to the new words does not belong to $interleavedcode(2)$. . For the rest of $xi in FF$, every pair $(c'_1, c'_2)$ from $Cpair$ that is close to $(u'_1, u'_2)$ belongs to $interleavedcode(2)$. From such a pair we obtain $(c'_1, c'_2 - xi dot c'_1) in interleavedcode(2)$, which is close to $(u_1, u_2)$. Note that $|Lambda|$ is bounded by the list size of  $(Cplus)^(equiv 2)$ at distance $delta + 1\/blockclength$.
]<r:affine_pairs>



#bibliography("bibliography.bib", style: "ieee-alpha.csl")

#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])

// A new appendix goes below this line.
