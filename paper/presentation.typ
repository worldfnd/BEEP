#import "@preview/polylux:0.4.0": *
#import "@preview/rectangles-polylux:0.1.0": *
#import "environments.typ": *
#import "@preview/commute:0.3.0": node, arr, commutative-diagram

#show: rectangles-theme.with(
  aspect-ratio: "16-9", // "4-3" and "16-9" are supported.
  title: [Finding the limits of BEEP (WIP)],
  subtitle: [Generalized Batched Checked Folding],
  authors: ("Remco Bloemen", "Albert Garreta"),
  date: datetime.today().display(),
  short-title: [Limits of BEEP], // The title that is displayed in the footer. Defaults to `[#title – #subtitle]`.
  short-authors: none, // The authors that are displayed in the footer. Defaults to authors, possibly connected with commas.
  accent-fill-color: rgb("#008ccc"), // The color of the slide decoration.
  accent-text-color: none, // The color of the text on the decoration. Defaults to black or white, depending on `accent-fill-color`.
  text-size: 20pt,
)

#let check = math.sans("check")
#let fold = math.sans("fold")
#let update = math.sans("update")

#let relation =     $
        ℛ_(𝒞 φ)^((e)) ≔ {vec(
            𝕩 &= (z, 𝐛) &&∈ 𝒵_check × 𝔽^m,
            𝕪 &= 𝐮 &&∈ K^n,
            𝕨 &= (𝐜, S) &&∈ 𝒞 × 𝒫([n])
        ) mid(|) cases(delim: #none,
            abs(S) &≥ n - e,
            𝐜_S &= 𝐮_S,
            φ_z 𝐜 &= 𝐛
        )}
    $

#title-slide()

#slide(title: [Single Fold Protocol], new-section: [Single Fold Protocol])[
    #grid(columns: (auto, 1fr), [
        #align(center)[#commutative-diagram(
            node((0, 0), $𝒞$),
            node((0, 2), $𝒞'$),
            node((2, 0), $𝔽^m × 𝔽^r$),
            node((2, 2), $𝔽^(m')$),
            arr($𝒞$, $𝒞'$, $ψ_s$, label-pos: left),
            arr($𝒞$, $𝔽^m × 𝔽^r$, $(φ_z, A_z)$, label-pos: right),
            arr($𝒞'$, $𝔽^(m')$, $φ'_z$, label-pos: right),
            arr($𝔽^m × 𝔽^r$, $𝔽^m'$, $R_(z s)$, label-pos: left),
        )]
    ],[
        Columnwise input code $𝒞 ⊆ K^(b × n)$.\
        Folded output code $𝒞' ⊆ K^n$ for $K = 𝔽^h$. \
        Folding map $ψ_s: (K^b)^n → K^n$ for $s ∈ 𝒵_fold$. \
        Input check $φ_z: 𝒞 → 𝔽^m$ for $z ∈ 𝒵_check$. \
        Output check $φ'_z: 𝒞' → 𝔽^m'$ for $z ∈ 𝒵_check$. \
        Update maps $A_z$, $R_(z s)$, e.g.:
        \
        $
            f(X) &= f_0(X) + X^ℓ f_1(X) \
            b &= φ_z (f) = f(z) \
            a &= A_z (f) = f_1(z) \
            f' &= (1 - s) f_0 + s f_1 \
            b' &= R_(z s) (b, a) = (1 -s)(b - z^ℓ a) + s a = φ'_z (f')
        $
    ])
]

#slide(title: [Relation and Reduction])[
    #relation

    #set enum(spacing: 1em)
    1. The prover sends $𝐚 ∈ 𝔽^r$. Honestly, $𝐚 = A_z (𝐜)$.
    2. The verifier challenges with $s ← 𝒵_fold$.
    3. Prover and verifier set $𝐮' = ψ_s 𝐮$ and $𝐛' = R_(z s) (𝐛, 𝐚)$. Honestly, $𝐜' = ψ_s 𝐜$ and $S' = S$.

    \
    Bad seed $s ∈ A_(z 𝐛 𝐚) ⊆ 𝒵_fold$ admits $(𝐜', S')$ with no matching $(𝐜, S)$.\
    Goal: bound $Pr_(z ← 𝒵_check)[max_(𝐛 𝐚) |A_(z 𝐛 𝐚)| ≥ t]$.
]

#slide(title: [Counting Contradictory $b+1$ tuples], new-section: [Proof])[
    _Good columns_: $G ⊆ [n]$ such that for $i ∈ G$ matrix $(ψ_(s_1 i), …, ψ_(s_b i))$ is invertible.

    Define $M(z)$ the count of ordered $(b+1)$-tuples $(s_j, 𝐜'_j)$ such that
    1. $𝐜'_j$ is close to $ψ_(s_j) 𝐮$,
    2. the first $b$ tuples constrain a unique partial explanation $tilde(𝐜) ∈ K^(b × G)$ by $(ψ_(s_j) tilde(𝐜))_G = (𝐜'_j)_G$,
    3. the $b+1$-st tuple contradicts it: $(ψ_(s_(b+1))) tilde(𝐜))_G ≠ (𝐜'_j)_G$,
    4. all pairs pass $R_(z s_j)(𝐛, 𝐚) = φ'_z (𝐜'_j)$ for some $𝐛, 𝐚$.

    $
        Pr_(z ← 𝒵_check)[max_(𝐛 𝐚) |A_(z 𝐛 𝐚)| ≥ t] · "LB"(t) ≤ limits(𝔼)_(z ← 𝒵_check)[M(z)] ≤ "UB".
    $
]

#slide(title: "Upper Bound")[
    At most $L'$ values $𝐜'_j$ close to $ψ_(s_j) 𝐮$ so at most $(abs(𝒵_fold))_(b+1) (L')^(b+1)$ candidate tuples.

    For any contradictory tuple there is an $i ∈ G$ where contradiction occurs. The $b+1$ column equations $ψ_(s_j i) 𝐯 = 𝐜'_(j, i)$ have _full rank $b$_ yet _no solution_ $𝐯 ∈ K^b$. Bound the error that this passes $R_(z s_j)(𝐛, 𝐚) = φ'_z (𝐜'_j)$ for some $𝐛, 𝐚$ over $z ← 𝒵_check$ by $ε^check$.

    Summing over all candidate tuples yields:
    $
        limits(𝔼)_(z ← 𝒵_check)[M(z)] ≤ (abs(𝒵_fold))_(b+1) (L')^(b+1) ε^check.
    $
]

#slide(title: "Lower Bound")[
    Fix $z$ with $a = abs(A_(z 𝐛 𝐚))$ bad seeds. Most $b$-tuples fix $tilde(𝐜)$ on $≥ n - k + 1$ good columns $G$ (with error $ε^fold_(k, d)$). Few bad seeds _agree_ with $tilde(𝐜)$:
    $
        tilde(𝐜) &∉ 𝒞_G &&&&↦ abs(𝒵_fold) ε^fold_* &&quad "(scalar evasion, " k"-max)" \
        tilde(𝐜) &= 𝐜_G, &quad φ_z 𝐜 &≠ 𝐛 &quad&↦ abs(𝒵_fold) ε^update &&quad "(update error)" \
        tilde(𝐜) &= 𝐜_G, &med φ_z 𝐜 &= 𝐛 &&↦ (e + 1)_k / (l + 1)_k abs(𝒵_fold) ε^fold_(k, 1) &&quad "(loss " l ≥ k - 1 ")"
    $
    With $β$ their max, $≥ a - β$ bad seeds _contradict_ $tilde(𝐜)$:
    $
        M(z) ≥ (a - β) product_(d ∈ [b]) (a - max(b - d, abs(𝒵_fold) ε^fold_(k, d))).
    $
]

#slide(title: "Imposed Structure", new-section: "Main Theorem")[
    #grid(columns: (auto, auto), column-gutter: 1.5em, align: horizon, [
        #align(center)[#commutative-diagram(
            node((0, 0), $𝒞$),
            node((0, 2), $𝒞'$),
            node((2, 0), $𝔽^m × 𝔽^r$),
            node((2, 2), $𝔽^(m')$),
            arr($𝒞$, $𝒞'$, $ψ_s$, label-pos: left),
            arr($𝒞$, $𝒞'$, $ε^fold_(k, d), ε^fold_*$, label-pos: right),
            arr($𝒞$, $𝔽^m × 𝔽^r$, $(φ_z, A_z)$, label-pos: right),
            arr($𝒞'$, $𝔽^(m')$, $φ'_z$, label-pos: right),
            arr($𝒞'$, $𝔽^(m')$, $ε^check$, label-pos: left),
            arr($𝔽^m × 𝔽^r$, $𝔽^(m')$, $R_(z s)$, label-pos: left),
            arr($𝔽^m × 𝔽^r$, $𝔽^(m')$, $ε^update$, label-pos: right),
        )]
    ], [
        #grid(columns: 2, column-gutter: 0.5em, align: horizon, row-gutter: 1.5em,
            $ε^fold_(k, d)$, [$d$ independent vectors in $k$ columns vanish.],
            $ε^fold_*$, [non-trivial $sum_i (ψ_s 𝐮)_i$ vanishes.],
            $ε^check$, [full-rank inconsistent $(b+1)$-tuple evades check.],
            $ε^update$, [nonzero $(𝐛, 𝐚)$ vanishes under $R_(z s)$.],
        )
    ])
]

#slide(title: "Main Theorem")[
    Let $e = e' + l$, and $1 ≤ k ≤ min(l + 1, Δ(𝒞) n, Δ(𝒞') n)$, for any $β < t ≤ abs(𝒵_fold)$, and some minor technical hypotheses,\

    $
        Pr_(z ← 𝒵_check)[ max_(𝐛, 𝐚) abs(A_(z 𝐛 𝐚)) ≥ t ] ≤
        ((abs(𝒵_fold))_(b + 1) (L')^(b + 1) ε^check) /
        ((t - β) product_(d ∈ [b]) (t - max(b - d, abs(𝒵_fold) ε^fold_(k, d)))).
    $

    \
    _MCA refinement_: replace $(abs(𝒵_fold))_(b + 1)$ by $(N_"MCA")_(b + 1)$ and shift $t$ on the LHS to $t + L abs(𝒵_fold) ε^update$.
]
