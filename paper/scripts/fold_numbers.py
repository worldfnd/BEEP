#!/usr/bin/env python3
"""The numbers of the table "tab:fold_numbers" of the BEEP paper and of its section ("Example instantiations", at
the end of the section on the BEEP IOR).

[AI-drafted (claude-fable-5-2), 2026-12-08, at the author's request; revised on 2026-12-16, also at the author's
request: the part of the table on folds of k rows below the Johnson bound is removed, and part (b) of the table
is now for a hypothetical code beyond the Johnson bound; later that day, the text no longer assumes an MDS code,
and `other_codes` checks what it says about codes that are not MDS; then, in part (b), the row with new samples at
every fold was removed, and rows were added with the bound of the paper "DEEP Revisited" (FTY26 below) and with
the total number of evaluations that the prover sends; on 2026-12-17, also at the author's request, the numbers
of the paragraph "Which configuration to use" of the section and the checks of what it says (`guideline`);
later that day (claude-opus-5-5), the fold of k rows of part (b) has k = 32, the best k of that paragraph for
the code of part (b), in place of k = 16 (HYP_LOG_K), and the paragraph keeps a fold of 16 rows for the code of
part (a) (GUIDE_LOG_ROWS); on 2026-12-20 (claude-opus-5-5), also at the author's request, the numbers of the
table of the introduction ("tab:intro_numbers", see below), and later that day (round aiedit53) the numbers of
FTY26 with k = 2 in every execution, which the introduction shows in place of its best configuration, and then
(round aiedit54) the two batches of samples of Remark "r:two_batches_ior" for any k; on 2026-12-21
(claude-fable-5-2, round aiedit55) the table of the introduction got fewer rows, and later that day the two remarks
on two batches of samples left the paper, with no change to the numbers; later that day (claude-opus-5-5), also at the
author's request, the introduction takes the univariate zero evaders, with new keys for its table (see "The
introduction with the univariate zero evaders" below); research, unaudited; please review]

    python3 scripts/fold_numbers.py            (from the folder `paper`; writes tables/fold_numbers.json)
    python3 scripts/fold_numbers.py --print    (also prints the tables and every number)

No number of the table or of its section is typed by hand: main.typ reads `tables/fold_numbers.json` through
`foldnum("key")` and `foldcells("name")` (one row of part (a) of the table for each name, and one row of part (b)
with `part: "b"`). Nothing here is measured: every number is a formula of main.typ, evaluated in exact integer
and rational arithmetic. The only exception is the minimum over eps of the original DEEP error, which is found
with 80-digit decimals.

Setting of the section. A field F with q = 2^QBITS elements and a linear code C of dimension ell = 2^LOG_ELL and
rate rho = 2^-LOG_INV_RATE, with block length n. For a slack eta, delta is a proximity parameter with delta n an
integer and delta < 1 - sqrt(1 - Delta(C)) - eta. Then C and all its interleavings are (delta, L)-list decodable
with L = floor(1 / (2 eta sqrt(1 - Delta(C)))) (the Johnson bound as the section "Linear codes" of main.typ
states it). The code need not be MDS.

Setting of part (a). C is a Reed-Solomon code, so that 1 - Delta(C) = (ell - 1)/n = rho - 1/n. The agreement is
A = ceil((sqrt(rho) + eta) n) and delta = 1 - A/n, so that delta n = n - A is an integer and
delta <= 1 - sqrt(rho) - eta < 1 - sqrt(1 - Delta(C)) - eta, as the setting of the section asks (the script
checks this in integers, and that the Johnson bound at agreement A, in integers, is not larger than L).

Other linear codes (the paragraph of main.typ after the text on part (a) says this, and `other_codes` checks it
for some distances). Let C' be a linear code with the same ell and n that is not MDS, i.e. with distance
n - ell + 1 - s for a defect s >= 1. Then 1 - Delta(C') = (ell - 1 + s)/n >= rho, so every delta' as in the
setting of the section has (1 - delta') n > (sqrt(rho) + eta) n, i.e. delta' <= delta, and its list size L' is at
most L. Because of this the thresholds t_j of the rows "BEEP" are still at least N_j + 1, their fold rounds have
the same error, and the sampling error with the same number of points is at most that of part (a). The number of
queries is at least that of part (a).

Setting of part (b). The same field, ell, rho and n, and a hypothetical code C: its minimum distance is larger
than delta, and C and all its interleavings are (delta, 2^HYP_LOG_LIST)-list decodable, where delta is now at
distance eta from capacity, i.e. the agreement is A = ceil((rho + eta) n) and delta = 1 - A/n <= 1 - rho - eta.
The list size is an assumption and not a bound: we do not know whether such a code exists, and part (b) only
illustrates how the numbers look beyond the Johnson bound. The script checks that this delta is beyond the
Johnson bound of an MDS code, and that delta n <= n - ell, which a code with Delta(C) > delta needs by the
Singleton bound. No MCA error is used in part (b).

The slacks of part (b). Every code with q^ell codewords of length n has a ball of radius delta n that contains at
least q^ell Vol(delta n) / q^n codewords (the average over the centers), where Vol is the size of a ball, and
this is about C(n, delta n) / q^(A - ell). For delta at distance eta from capacity and eta below 1/log2(q),
roughly, this is far above 2^HYP_LOG_LIST, so no code is as the hypothetical one: more than 2^754000 codewords
for eta = 0.005 and more than 2^1828000 for eta = 0.001. Because of this part (b) has the slacks HYP_ETAS only.
The script checks, with the exact bounds of `counting_bounds`, that for them the average is below 1 (so this
argument does not rule the code out), and that for the slack of HYP_EXCLUDED it is above the bound of
HYP_EXCLUDED.

In both parts the zero evaders are those of the multilinear chain (Example "ex:chains"): on messages with 2^v
entries, m points have error (v/q)^m. There is no agreement loss (s = 0), so N = delta n + 1 in Theorem
"t:beep_soundness", and the thresholds are p_j = 1/q.

Formulas (labels of main.typ). A stage folds k = 2^r rows of C; fold j (1 <= j <= r) folds the two halves of a
word of C_(j-1) = C^(k / 2^(j-1)), whose messages have 2^(r - j + 1 + d) entries, d = LOG_ELL.

  sampling error of fold j   eps_j = (M L)^3 ((r - j + d)/q)^m / (t (t - 1) (t - N))
                             M = q                    (Theorem "t:beep_soundness")
                             M = eps_MCA q            (second part of that theorem), eps_MCA q the count of DKT26
  samples made once          kappa_pin + kappa_sample = L^2 ((r + d)/q)^m / 2 + sum_j eps_j q^(j-1)
                             (Theorem "t:beep_soundness" with p_j = 1/q), m (r + 1) values of zero evaders
  new samples at every fold  kappa_pin + kappa_sample = L^2 ((r - j + 1 + d)/q)^m / 2 + eps_j for fold j
                             (one execution of Construction "c:BEEP" for each fold, with k = 2 and the
                             code C_j, and with no new oracle after the first one), 2 m values per fold. This is
                             not in the table since the fourth round of 2026-12-16; the paragraph "Which
                             configuration to use" compares it with the samples made once (see below)
  two batches of samples     for a fold of two rows (Remark "r:two_batches", with sigma = SIGMA): the first batch
                             has error L^2 (d/q)^(m_1) / (2 sigma), and the second one has error
                             ((1 + sigma) q)^3 (d/q)^(m_2) / (t (t - 1) (t - N)); the prover replies to each batch
                             with one value for each of the two rows and each point, i.e. 2 (m_1 + m_2) values
  values of zero evaders     the values that the prover needs to send, which the table calls evaluations: the m
                             values of its reply to the samples and m values in each fold round. A fold round has
                             two vectors of m values, and the link check ("e:beep_checks") determines m of them
                             from the other m and from the previous vector (the remark after Construction
                             "c:BEEP"). For two rows this is two values for each point
  fold round                 (t - 1)/q, and (t - 1 + 2 L)/q with the MCA error
  batching round             1/q
  queries                    the least Q with (1 - delta)^Q <= 2^-LAMBDA

Other ways of making the samples (checked for part (b); they are not in the table). The r folds are split into
consecutive groups, and each group has its own samples. A group of B folds that starts after a folds is
Construction "c:BEEP" with 2^B in place of k and the code C_(a + B) in place of C (with no new oracle
when a > 0). Its chain of zero evaders is the multilinear one in which the i-th fold of the group uses only the
first m_i sample points, with m_1 <= ... <= m_B, and the zero evader of the term with L^2 uses m_1:

  a group of B folds         kappa_pin + kappa_sample = L^2 ((r - a + d)/q)^(m_1) / 2 + sum_i eps_(a + i) q^(i-1), where
                             eps_(a + i) is the sampling error of fold a + i with m_i points;
                             m_1 + ... + m_B + m_B values of zero evaders

With m_i = m for all i, one group of r folds is "samples made once" above, and r groups of one fold are "new
samples at every fold" (both checked). The section does not speak of these splits any more. For the fold of
2^HYP_LOG_K rows of part (b), the `info` of the JSON has every split, computed in two ways: with the same number
of points in all the folds of a group (`uniform_splits`), and with the best m_1 <= ... <= m_B of every group,
found by exhaustive search (`least_group`, `schedules`).

The paragraph "Which configuration to use" (since 2026-12-17). To fold more than k rows one composes executions
of Construction "c:BEEP", each with its own samples; after the first one no new oracle is sent. The
paragraph is about which k = 2^r to take, i.e. for how many folds the same samples are used. Let m be the number
of points for k = 2. The paragraph says: for k = 2^r the construction needs about m + r - 1 points (each
additional fold costs about one more), so the prover sends about (1 + r)(m + r - 1) values, i.e. about
m + r + (m - 1)/r for each fold, which is smallest when r is about sqrt(m - 1). It then says which k is best in
the settings of the two tables. Its first point gives the values that a fold of 2^GUIDE_LOG_ROWS rows takes with
k = 4, with k = 2 and with k = 2^GUIDE_LOG_ROWS in the setting of part (a); its second point, the values that a
fold of 2^HYP_LOG_K rows takes with k = 2^HYP_LOG_K (which has to be the best k, as in part (b) of the table),
with k = 2^(HYP_LOG_K - 1) followed by k = 2, and with k = 2 in the setting of part (b). `guideline` computes, for every slack of the two tables, without the MCA error and with it:

  the construction with k = 2^r   for r = 1, ..., GUIDE_MAX_LOG_K: the least m with kappa_pin + kappa_sample <= 2^-LAMBDA and the
                             values for each fold, (r + 1) m / r. For r up to the largest of GUIDE_LOG_KS, m has
                             to be m + r - 1 or m + r for the m of k = 2. The r with the fewest values for each
                             fold has to be unique, below GUIDE_MAX_LOG_K, and within one of sqrt(m - 1)
  a fold of 2^R rows         for R in GUIDE_LOG_KS: every split of the R folds into consecutive executions
                             (`rows_splits`). When the best r divides R, the split into executions with k = 2^r
                             has to take the fewest values, and when R is at most the best r, one execution has to

An execution of B folds that follows a folds is the construction with 2^B in place of k and the code
C^(2^(R - a - B)) in place of C, with the same m points in all its folds (the multilinear chain of the paper).
Without the MCA error these are the splits of `uniform_splits` (checked).

With the MCA error, a fold of two words of the interleaving C^(w) needs an MCA error of C^(w). The script uses w
times the count of C, by a union bound over the rows (`rows_count`; the text says so in a footnote). This needs
no agreement loss, which is the setting of the section.

The threshold t. The least one is N + 1 = delta n + 2. The table takes the t for which a fold round has error
exactly 2^g / q, i.e. t - 1 = 2^g, and t - 1 + 2 L = 2^g with the MCA error, where g is the least integer that
allows this in all the columns of the two parts of the table (the same g everywhere, so that all the fold rounds
have the same error). A larger threshold makes the sampling error smaller, and this choice costs at most
FOLD_SLACK bits in the fold rounds (checked). The number of points m is then the least one for which
kappa_pin + kappa_sample <= 2^-LAMBDA.

The analyses that part (a) compares with, and the affine version of BEEP:

  MCA    the count of exceptional challenges of Dao-Kominers-Thaler (ePrint 2026/2056, version of November 2,
         2026), Theorem 4.4, divided by q. It is computed twice (in integers, and from the statement of the
         theorem with 80-digit decimals and exact fractions), as in scripts/tables128.py, and it is checked
         to be below the closed form (8/3) n t^3 n / D of the theorem, which is equation "e:mca_error" of
         main.typ.
  DEEP   equation "e:original_deep_error" of main.typ (Theorem 3 of the DEEP paper): the minimum over eps of
         max{2 L (ell/q + eps)^(1/3), 4 / (eps^2 q)}, a bound on the probability over the sample and the
         folding challenge together.
  affine MCA   Theorem 1.1 of Chiesa-Weissenberg-Yogev-Zheng (ePrint 2026/2863) as main.typ states it (Table
         "tab:mca_comparison"): 4/(eta q) + 2^14 n^2 / (rho^3 eta^10 q^2) at delta = 1 - sqrt(rho) - eta, when
         n eta^2 >= 4/rho; no entry when this hypothesis fails.
  affine BEEP  Theorem "t:affine_main_0" of main.typ with N = q and t = 2 q, as in the display after it: fewer
         than t of the q^2 affine challenges are bad, except with probability
         (q^2 L+)^3 ((ell + 1)/q)^m / (t (t - 1) (t - N)), where L+ is the list size of the Reed-Solomon code
         of dimension ell + 1 (the same Johnson formula) and the m points are those of the univariate evader.

The example at the end of Remark "r:two_batches" of main.typ is typed by hand there (4 points against 2 + 4,
11 against 6 + 4 with a list size of 2^300, and 28 against 18 + 4 with 2^1000, for the code of part (a) with
eta = 0.01). The script computes these numbers and fails if they differ (`REMARK_TWO_BATCHES`).

The two batches of samples for any k (Remark "r:two_batches_ior" of main.typ, since round aiedit54 of 2026-12-20).
In an execution of Construction "c:BEEP" with k = 2^B rows, the first batch is the chain of the construction, made
once in Round 1, and fold i has its own second batch, sampled after the prover has sent the values of the first
batch for that fold; the claims of the second batch of fold i are batched into the linear claim at fold i + 1. With
the thresholds p_j = 1/q, sigma = SIGMA and the multilinear zero evaders (the word of the execution has messages of
2^(v_0) entries and its fold i words of 2^(v_i) entries):

  round of the first batch    L^2 (v_0/q)^m / 2 + sum_(i in [B]) q^(i-1) L^2 (v_i/q)^m / (2 sigma)
                              + sum_(i in [B - 1]) q^i L^2 (v_i/q)^m / 2
  second batch of fold i      ((1 + sigma) q)^3 (v_i/q)^(m'_i) / (t (t - 1) (t - N))
  batching at fold i >= 2     1/q
  values                      (B + 1) m + 2 sum_i m'_i, and m + sum_i m'_i points

(`two_batches_rows`; the first term is kappa_pin, which the rows of the section count in every execution). For
k = 2 these are the points of "r:two_batches" (checked). Part (b) of the table has the rows batches-k and
evals-batches-k for k = 2^HYP_LOG_K (keys hyp:two:first, hyp:two:second, hyp:two:points, hyp:two:values). The text
says, and the script checks: for the code of part (b), one execution with k = 2^HYP_LOG_K has the fewest values and
the fewest points among all the splits with two batches in every execution, and the fewest values also when some
executions have one batch and the others two; it takes fewer values than with one batch and more points; fewer
values and fewer points than FTY26 with k = 2 in every execution, which takes the fewest values of FTY26; with k = 2
in every execution, the two batches take the points and values of FTY26 with k = 2; for the code of part (a), two
batches lower neither the values nor the points of an execution.

Since round aiedit55 (2026-12-21) the table of the introduction has fewer rows. For the fold of 2^HYP_LOG_K rows it
shows the construction in its best configuration (intro:values, intro:mca:values, hyp:once:values, and the points
intro:best:total, intro:mca:best:total, intro:hyp:best:total) and FTY26 with k = 2 in every execution. Albert removed
the rows of FTY26 with all the rows at once that morning ("Concurrent work" still quotes their values), and the
sentence that quoted the points of a fold of two rows and of one execution with k = 2^HYP_LOG_K. The other keys of
the introduction are kept, although main.typ no longer reads some of them.

Since the second round of 2026-12-21 the paper has no remark on two batches of samples in our construction: the
one for a fold of two words ("r:two_batches") and the one for any k ("r:two_batches_ior") are gone, and the authors
plan to bring them back in a later version. Its Section "Example instantiations" is again the text of 2026-12-19,
without the two rows that used "r:two_batches". This script still computes and checks what the removed text said:
the rows batches and evals-batches, the key hyp:sigma and the example that "r:two_batches" quoted (REMARK_TWO_BATCHES);
the keys hyp:two:* and the rows batches-k and evals-batches-k (two batches for any k); and the keys
intro:fty:best:*, intro:hyp:fty:best:* and the rows fty-best-points and evals-fty-best (FTY26 in its best
configuration). main.typ reads none of these at the moment, and the sentences of this docstring and of the comments
below that say where the paper shows them, or that a remark of main.typ states them, describe the text of
2026-12-20. The rows of FTY26 itself, which makes its samples in two batches, are still in the tables.

The combination step of Frolov-Thaler-Yogev-Zheng, in the rows of part (b) that cite it (FTY26: "DEEP Revisited: Proximity
Gaps up to List-Decoding Radius via Out-of-Domain Samples", ePrint 2026/3053, version of November 25, 2026). In
it k rows are combined with k - 1 independent random coefficients. Each row has its own message of 2^d entries,
the samples are points of F^d, and they are made in two batches of t_1 and t_2 points; the prover replies to the
first batch before the second one is sampled. For a code that is (delta, L)-list decodable, and theta = d/q:

  each batch                 error 2^-lam, for any lam > 0 (Markov's inequality in each of the two)
  round of the coefficients  first + delta n/(q^2 - 1) + 2^(lam/3) K theta^(t_2/3), where
                             K = (3 q^2 - 1)/(q^2 - 1) (1 + 2^(lam/2) L theta^(t_1/2))
                             (Theorem 3.1 of FTY26, and equation (11) of its Appendix A). With an agreement loss
                             of h > 0 positions the first term is delta n/(h q). With no agreement loss it is
                             delta n/q (Appendix A of FTY26: the zero-loss bound of its equation (6)), and the
                             bound is then for an agreement of at least (1 - delta) n + 1 positions, i.e. one more
                             than in main.typ
  values                     one value for each row and each sample point: k (t_1 + t_2)

This bound does not depend on k. The table takes lam = LAMBDA, so that each batch has error 2^-LAMBDA, as the
round with the samples in the other rows of part (b), and no agreement loss. It shows the t_1 + t_2 with the least
sum for which the bound for the round of the coefficients is at most the error of a fold round of the table.
Several pairs may have the least sum, and the table shows the one with the largest first batch (for it K < 4, as
in the table of the Appendix A of FTY26; checked). The inequality is decided exactly (`fty_holds`). As a check of this reading
of the theorem, the script reproduces the examples of FTY26: the three rows of the table of its Appendix A, and
the 24 + 4 points of its Section 1.1 (`FTY_EXAMPLES`, `fty_examples`). It also checks that one more position of
agreement does not change the number of queries, so that the row of the queries holds for these rows as well.

The table of the introduction ("tab:intro_numbers", since 2026-12-20). A fold of 2^HYP_LOG_K rows in the
settings of the two parts. For the code of part (a): the fewest values over all the splits of the folds into
executions (`rows_splits`, as in the paragraph "Which configuration to use"), without the MCA error and with it
(keys intro:values and intro:mca:values), and the points of the construction with the best k of `guideline` (keys
intro:best:points and intro:mca:best:points) with its values (1 + log k) m (intro:best:values, intro:mca:best:values,
intro:hyp:best:values), and the values with k = 2 in every execution (intro:k2:values, intro:mca:k2:values,
intro:hyp:k2:values, the last one checked against guide:hyp:k2); since about 16:10 that day, the total number of
sample points of these configurations (intro:k2:points, intro:mca:k2:points, intro:hyp:k2:points; and of the best
configuration, i.e. the one with the fewest values and then the fewest points: intro:best:total,
intro:mca:best:total, intro:hyp:best:total), and FTY26 in its best configuration: consecutive combinations of
2^B words, each with its own two batches of samples (intro:fty:best:points, intro:fty:best:values,
intro:hyp:fty:best:points, intro:hyp:fty:best:values, the numbers of rows of its combinations
intro:fty:best:split, and the rows fty-best-points and evals-fty-best of part (b) of the table). Since round
aiedit53 (about 16:50 that day), also FTY26 with k = 2 in every execution (intro:fty:k2:points, intro:fty:k2:values,
intro:hyp:fty:k2:points, intro:hyp:fty:k2:values), which the introduction shows in place of its best
configuration. Section "Concurrent work" says that it takes fewer values than with all the rows at once and as
few as in the best configuration (its points do not depend on k), more values and more points than BEEP in its
best configuration (with the MCA error or without it), and that BEEP with k = 2 in every execution and the two
batches of "r:two_batches" takes the same points and values for the code of part (b); all this is checked. The words of
a combination after the first one are words of an interleaving of C, which FTY26 treats as a linear code with
the same list size (as the section does for BEEP); the largest slack of part (b) is hyp:eta:max. For the code of part
(b): the values of part (b) with k = 2^HYP_LOG_K,
which have to be the fewest over all the splits (checked). Section "Concurrent work" (the sentence after that
table until round aiedit53) gives the points and the
values k (t_1 + t_2) of FTY26 for the same rows and errors: for the code of part (b) those of part (b), and for the
code of part (a) the least t_1 + t_2 with the list size L of the section, which is not a power of two
(`list_size` of `fty_holds`; keys intro:fty:points and intro:fty:values). For the code of part (a) the pair with
the largest first batch has K >= 4 for some slacks. Theorem 3.1 of FTY26 does not ask for K < 4 (the K < 4 of its
Appendix A is a property of its examples), so K is not checked there.

The introduction with the univariate zero evaders (since 2026-12-21). At Albert's request the introduction takes the
univariate zero evaders again, as before the evening of 2026-12-20, and its table ("tab:intro_numbers") and Section
"Concurrent work" read the keys intro:uni:*; the multilinear keys intro:* above stay, and Section "Example
instantiations" keeps the multilinear chain. On messages with 2^v entries, m univariate points have error
((2^v - 1)/q)^m in place of (v/q)^m (`evader_degree`; `deep_error`, `rows_group` and `rows_splits` take the evader as
an argument, multilinear by default). For the fold of 2^HYP_LOG_K rows the keys give the best configuration of the
construction (the fewest values, and then the fewest points, over all the splits into executions): for the code of
part (a) without the MCA error (intro:uni:values, intro:uni:best:total) and with it (intro:uni:mca:values,
intro:uni:mca:best:total), and for the code of part (b) (intro:uni:hyp:values, intro:uni:hyp:best:total). FTY26
takes univariate samples as well, so that the comparison is with the same zero evaders: theta = (2^mu - 1)/q in place
of mu/q (its analysis uses mu/q only through its bound (1), the Schwartz-Zippel lemma for its samples), with k = 2 in
every execution (intro:uni:fty:k2:values, intro:uni:fty:k2:points, intro:uni:hyp:fty:k2:values,
intro:uni:hyp:fty:k2:points) and with all the rows at once (intro:uni:fty:values, intro:uni:hyp:fty:values). The
script checks what the text says: with all the rows at once FTY26 takes more values than the construction; with
k = 2 in every execution it takes fewer values than with all the rows at once and more than the construction (also
with the MCA error), and more points than both. The introduction names the best configurations in words, and the
script checks them: the splits with the fewest values and then the fewest points are those of INTRO_UNI_BEST_SPLITS,
and with the MCA error every such split has three to five executions, each with k = 2 or k = 4. The keys uni:points,
uni:points:mca and uni:hyp:points are the points of a fold of two rows with the univariate chain; Example
"ex:univariate_chain" compares the first and the last with points and hyp:points (checked: between 1 and 5 more
points). The `info` of the JSON has all of this under "introduction_univariate".

FTY26 for two words (since the afternoon of 2026-12-21). A combination of two words (k = 2) takes the bound of FTY26
for two words over F_q, its Lemmas 3.2 and 3.3 with no agreement loss (the bound (6) of Lemma 3.3 with eta = 0;
`fty_two_holds`): delta n/q + 2^(lam/3) (1 + 2^(lam/2) L theta^(t_1/2)) theta^(t_2/3), i.e. the bound of Theorem 3.1
without the factor (3 q^2 - 1)/(q^2 - 1) of K and without the term delta n/(q^2 - 1), which come from its reduction
of many words to two words over F_(q^2). This applies to the row "k = 2" of FTY26 in part (b) (checked: the same
points as with Theorem 3.1, so that the row of the points of FTY26 holds for k = 2 too) and to every execution with
k = 2 in `fty_costs`; a combination of more words keeps Theorem 3.1. No number that main.typ reads changes: with the
univariate samples of the introduction, and for the code of part (b), both bounds need the same points. Of the
multilinear keys of the introduction, which main.typ does not read, intro:fty:k2:points and intro:fty:k2:values
become 25 and 50 (at eta = 0.001 Theorem 3.1 needs 6 points per execution, the bound for two words 5), and at that
slack the best configuration of FTY26 becomes k = 2 in every execution, so that intro:fty:best:split lists two
configurations and intro:fty:best:points and intro:fty:best:values change with it. New keys: the
points of FTY26 with all the rows at once with univariate samples (intro:uni:fty:points, intro:uni:hyp:fty:points),
which Section "Concurrent work" quotes; they are fewer than the points of the construction (checked). The
introduction also says that near capacity FTY26 needs fewer sample points than the construction (k = 2 and k = 2^r),
and so fewer evaluations for k = 2 (checked in part (b)).

Rounding. Bits of security (-log2 of an error) are rounded down to one decimal, and the rounding is checked in
integers (the error is at most 2^-b for the printed b, and it is more than 2^-(b + 0.1)).

Standard library only; runs on Python 3.9.
"""
import json
import sys
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import ceil, isqrt, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent

QBITS = 128                                           # log2 of the size of the field
LOG_ELL = 20                                          # log2 of the dimension of the code
LOG_INV_RATE = 1                                      # the rate is 2^-LOG_INV_RATE
LAMBDA = 128                                          # target of the round with the DEEP samples and of the queries
ETAS = ("0.05", "0.02", "0.01", "0.005", "0.001")     # the columns of part (a) of the table
HYP_ETAS = ("0.05", "0.02", "0.01")                   # the columns of part (b): slacks to capacity (see `counting_bits`)
HYP_EXCLUDED = ("0.005", 700000)                      # part (b): for this slack every code has a ball with more than
                                                      # 2^700000 codewords, so it is not a column (the section said
                                                      # so until the paragraph was removed on 2026-12-16)
HYP_LOG_LIST = 1000                                   # part (b): the hypothetical code has list size 2^HYP_LOG_LIST
HYP_LOG_K = 5                                         # part (b): the fold of k = 2^HYP_LOG_K rows (4 until the evening of 2026-12-17)
SIGMA = 1                                             # part (b): the parameter sigma of Remark "r:two_batches"
MAX_POINTS = 64
FOLD_SLACK = 1.1                                      # bits that the fold rounds may lose against the least threshold
GROUP_SEARCH = 3                                      # a fold of a group is tried with up to this many points above its lower bound
GUIDE_LOG_KS = (2, 3, 4, 5, 6)                        # the paragraph "Which configuration to use" is checked for folds of 2^R rows, R in GUIDE_LOG_KS
GUIDE_MAX_LOG_K = 8                                   # and the best k of that paragraph is searched among 2, 4, ..., 2^GUIDE_MAX_LOG_K
GUIDE_LOG_ROWS = 4                                    # its first point (part (a)) is on a fold of 2^GUIDE_LOG_ROWS rows, with k = 4, 2, 2^GUIDE_LOG_ROWS
# The introduction names in words the best configurations of its fold of 2^HYP_LOG_K rows with the univariate zero
# evaders (since 2026-12-21): the splits of the folds into executions (the number of folds of each execution, in
# order) with the fewest values and then the fewest points, for the code of part (a) without the MCA error (at every
# slack) and for the code of part (b). The script fails if these sets change.
INTRO_UNI_BEST_SPLITS = {"plain": {(2, 3), (3, 2)}, "hyp": {(5,)}}
# The example at the end of Remark "r:two_batches" of main.typ, which is typed by hand there, for the code of part
# (a) with slack REMARK_ETA: for each list size (None: the Johnson list size; otherwise its log2), the points for
# the bound "e:beep_bound" alone, and the points of the first and of the second batch.
REMARK_ETA = "0.01"
REMARK_TWO_BATCHES = {None: (4, 2, 4), 300: (11, 6, 4), 1000: (28, 18, 4)}
# The table of Appendix A of FTY26, for a code with n = 2^16, messages of 2^14 entries and list size 2^748 at
# agreement 31785: (log2 q, lost positions h, (t_1, t_2), lam, bits of the total error, bits of the error of the
# round of the coefficients). The total error is the error of that round plus 2 * 2^-lam.
FTY_EXAMPLES = ((128, 0, (13, 4), 112, 110, 112), (128, 512, (14, 4), 122, 120, 121), (160, 0, (11, 4), 122, 120, 122))


def fail(msg):
    print(f"ERROR: {msg}", file=sys.stderr)
    sys.exit(1)


# ------------------------------------------------------------------ exact helpers
def frac(x):
    """A decimal such as 0.02, read exactly."""
    return x if isinstance(x, Fraction) else Fraction(str(x))


def agreement(n, log_inv_rate, eta):
    """ceil((sqrt(rho) + eta) n) for rho = 2^-log_inv_rate, exactly: the least integer a with a >= eta n and
    (a - eta n)^2 >= rho n^2."""
    eta = frac(eta)
    a = int((2.0 ** (-log_inv_rate / 2) + float(eta)) * n)
    ok = lambda v: v >= eta * n and (v - eta * n) ** 2 * 2 ** log_inv_rate >= n * n
    while ok(a - 1):
        a -= 1
    while not ok(a):
        a += 1
    return a


def johnson(n, dim, eta):
    """floor(1 / (2 eta sqrt(1 - Delta))) for a code of length n and distance n - dim + 1, i.e. with
    1 - Delta = (dim - 1)/n, exactly: the largest L with (2 eta L)^2 (dim - 1) <= n."""
    eta = frac(eta)
    L = int(1 / (2 * float(eta) * ((dim - 1) / n) ** 0.5))
    ok = lambda v: (2 * eta * v) ** 2 * (dim - 1) <= n
    while not ok(L):
        L -= 1
    while ok(L + 1):
        L += 1
    return max(L, 1)


def johnson_at_agreement(n, dim, a):
    """The Johnson bound at agreement a for a code of length n and distance n - dim + 1, over any alphabet:
    floor(n (a - dim + 1) / (a^2 - n (dim - 1))), or None if a^2 <= n (dim - 1)."""
    den = a * a - n * (dim - 1)
    return (n * (a - dim + 1)) // den if den > 0 else None


def dkt_count(n, dim, a):
    """The count of DKT26, Theorem 4.4, in integers (as `dkt_count` of scripts/tables128.py): D = dim - 1, m the
    least integer >= 3 with 4 m^2 a^2 >= (2m+1)^2 D n, B_jet the largest integer with 4 D B_jet^2 < (2m+1)^2 n,
    B_Z the largest one with 12 D B_Z < (2m+1)^2 n, and
    (2 B_jet - 1) B_Z + ceil((n - D)(B_jet + B_Z Psi)/(a - D)) + (n - D - 1) B_jet,
    Psi = 1 + (2D - 1)(2 B_jet - 1) + 2 (B_jet - 2D - 1)_+. Returns (count, m)."""
    D = dim - 1
    if not (1 <= D <= n - 2 and a <= n and a * a > n * D):
        fail(f"no bound of DKT26 for n = {n}, dimension {dim}, agreement {a}")
    mm = 3
    while 4 * mm * mm * a * a < (2 * mm + 1) ** 2 * D * n:
        mm += 1
    t2n = (2 * mm + 1) ** 2 * n
    b_jet = isqrt((t2n - 1) // (4 * D))
    b_z = (t2n - 1) // (12 * D)
    psi = 1 + (2 * D - 1) * (2 * b_jet - 1) + 2 * max(b_jet - 2 * D - 1, 0)
    off = -((-(n - D) * (b_jet + b_z * psi)) // (a - D))
    return (2 * b_jet - 1) * b_z + off + (n - D - 1) * b_jet, mm


def dkt_count_statement(n, dim, a):
    """The same count from the statement of the theorem: the real quantities with 80-digit decimals, the count
    as an exact fraction, rounded up. Returns (count, m, closed), with `closed` the closed form
    (8/3) n t^3 n / D that the theorem states as a strict upper bound (equation "e:mca_error" of main.typ)."""
    getcontext().prec = 80
    ceil_dec = lambda x: int(x.to_integral_value(rounding=ROUND_CEILING))
    D = dim - 1
    rho_minus = Decimal(D) / Decimal(n)
    s = rho_minus.sqrt()
    eta0 = Decimal(a) / Decimal(n) - s
    mm = max(ceil_dec(s / (2 * eta0)), 3)
    t = Decimal(mm) + Decimal(1) / 2
    b_jet = ceil_dec(t / s) - 1
    b_z = ceil_dec(t * t / (3 * rho_minus)) - 1
    psi = 1 + (2 * D - 1) * (2 * b_jet - 1) + 2 * max(b_jet - 2 * D - 1, 0)
    count = (2 * b_jet - 1) * b_z + Fraction(n - D, a - D) * (b_jet + b_z * psi) + (n - D - 1) * b_jet
    closed = Fraction(8, 3) * n * Fraction(2 * mm + 1, 2) ** 3 * Fraction(n, D)
    if not count < closed:
        fail(f"the count of DKT26 is not below its closed form (n = {n}, dimension {dim}, agreement {a})")
    return ceil(count), mm, closed


def bits_down(x):
    """-log2 of the rational 0 < x <= 1, rounded down to one decimal: the largest k/10 with x <= 2^-(k/10),
    i.e. with x^10 <= 2^-k, found and checked in integers. Returns k/10 as a string with one decimal."""
    x = Fraction(x)
    if not 0 < x <= 1:
        fail(f"not an error: {float(x)}")
    num, den = x.numerator ** 10, x.denominator ** 10
    k = int(10 * (log2(x.denominator) - log2(x.numerator)))
    while num << k > den:
        k -= 1
    while num << (k + 1) <= den:
        k += 1
    if not (num << k <= den < num << (k + 1)):
        fail("rounding of bits")
    return f"{k // 10}.{k % 10}"


def bits_float(x):
    x = Fraction(x)
    return log2(x.denominator) - log2(x.numerator)


def original_deep_bits(L, ell, qbits):
    """-log2 of min over 0 < eps < 1/3 of max{2 L (ell/q + eps)^(1/3), 4 / (eps^2 q)}, rounded down to one
    decimal. The first term increases with eps and the second one decreases, so the minimum is where they
    cross (if they do in the interval). 80-digit decimals; the distance to a rounding boundary is checked."""
    getcontext().prec = 80
    q = Decimal(2) ** qbits
    third = Decimal(1) / Decimal(3)
    first = lambda e: 2 * L * (Decimal(ell) / q + e) ** third
    second = lambda e: 4 / (e * e * q)
    lo, hi = Decimal(2) ** (-2 * qbits), third
    if first(lo) > second(lo) or first(hi) < second(hi):
        fail("the two terms of the original DEEP error do not cross")
    for _ in range(600):          # geometric bisection on eps
        mid = (lo * hi).sqrt()
        if first(mid) < second(mid):
            lo = mid
        else:
            hi = mid
    value = max(first(hi), second(lo))
    bits = -(value.ln() / Decimal(2).ln())
    k = int((bits * 10).to_integral_value(rounding=ROUND_FLOOR))
    if min(bits * 10 - k, k + 1 - bits * 10) < Decimal("1e-9"):
        fail("the original DEEP error is too close to a rounding boundary")
    return f"{k // 10}.{k % 10}", float(bits), float(-(hi.ln() / Decimal(2).ln()))


def queries(n, a, lam):
    """The least Q with (a/n)^Q <= 2^-lam, exactly."""
    Q = max(1, int(lam / log2(n / a)) - 2)
    ok = lambda v: a ** v << lam <= n ** v
    while ok(Q - 1) and Q > 1:
        Q -= 1
    while not ok(Q):
        Q += 1
    return Q


# ------------------------------------------------------------------ the errors of main.typ
def setting(eta):
    q, ell = 1 << QBITS, 1 << LOG_ELL
    n = ell << LOG_INV_RATE
    a = agreement(n, LOG_INV_RATE, eta)
    L = johnson(n, ell, eta)
    exact = johnson_at_agreement(n, ell, a)
    if exact is None or exact > L:
        fail(f"eta = {eta}: the list size {L} is below the Johnson bound {exact} at agreement {a}")
    if not 1 <= n - a < n - ell + 1:
        fail(f"eta = {eta}: delta n = {n - a} is not in [1, n - ell]")      # delta_0 < Delta(C), and N = delta n + 1 >= 2
    if not (a - frac(eta) * n) ** 2 > (ell - 1) * n:                       # delta < 1 - sqrt(1 - Delta(C)) - eta, strictly
        fail(f"eta = {eta}: delta is not below the Johnson bound minus eta")
    if a ** 3 > n * n * (ell - 1):                                         # delta >= 1 - (1 - Delta(C))^(1/3)
        fail(f"eta = {eta}: delta is in the range of the bound of Zei26, which the text says is not the case")
    count, mm = dkt_count(n, ell, a)
    count2, mm2, closed = dkt_count_statement(n, ell, a)
    if (count, mm) != (count2, mm2):
        fail(f"eta = {eta}: the two computations of the count of DKT26 differ")
    return {"eta": eta, "q": q, "ell": ell, "n": n, "a": a, "L": L, "johnson_at_agreement": exact, "N": n - a + 1,
            "count": count, "dkt_m": mm, "closed": closed}


def other_codes(S, g, points, Q):
    """What the text says about a linear code with the same ell and n that is not MDS, checked for some defects
    s >= 1 (distance n - ell + 1 - s, so 1 - Delta = (ell - 1 + s)/n) and for the largest delta' with delta' n an
    integer and delta' < 1 - sqrt(1 - Delta) - eta: delta' and its Johnson list size are at most those of part
    (a), the threshold of the row "BEEP" is still at least N + 1, the sampling error with the points of part (a)
    is at most 2^-LAMBDA, and at least as many queries are needed. `points` and `Q` are those of part (a)."""
    eta, n, ell, q = frac(S["eta"]), S["n"], S["ell"], S["q"]
    seen = 0
    for s in (1, 2, 3, 10, 1000, 1 << 10, 1 << 15, 1 << 18, 1 << 19, 3 << 18):
        x = (ell - 1 + s) * n                                             # (1 - Delta) n^2
        # the least agreement a' with a' > eta n + sqrt(x): floor(eta n + sqrt(x)) + 1, in integers
        a = (eta.numerator * n + isqrt(eta.denominator ** 2 * x)) // eta.denominator + 1
        if not ((a - eta * n) ** 2 > x and (a - 1 - eta * n) ** 2 <= x):
            fail("other_codes: the agreement is not the least one above the Johnson bound plus eta")
        if n - a < 1:
            continue                                                      # no positive delta' for this distance
        seen += 1
        L = johnson(n, ell + s, eta)
        if not (a >= S["a"] and L <= S["L"]):
            fail(f"eta = {S['eta']}, defect {s}: delta or the list size is larger than in part (a); the text says: at most")
        S2 = dict(S, a=a, L=L, N=n - a + 1)
        M, t, fold = variant(S2, False, g)                                # fails if t < N + 1
        if fold != variant(S, False, g)[2] or sampling_once(S2, M, 1, points, t) > Fraction(1, 1 << LAMBDA):
            fail(f"eta = {S['eta']}, defect {s}: the threshold or the sample points of part (a) do not work; the text says they do")
        if queries(n, a, LAMBDA) < Q:
            fail(f"eta = {S['eta']}, defect {s}: fewer queries than in part (a); the text says: at least as many")
    if seen < 5:
        fail("other_codes: too few distances were checked")


def least_exponent(N, extra):
    """The least g with 2^g >= N + extra, i.e. for which some threshold t >= N + 1 has t - 1 + extra = 2^g."""
    return (N + extra - 1).bit_length()


def affine_mca_error(S):
    """Theorem 1.1 of CWYZ26 as main.typ states it: 4/(eta q) + 2^14 n^2/(rho^3 eta^10 q^2), when
    n eta^2 >= 4/rho. None when the hypothesis fails."""
    eta, n, q, rho = frac(S["eta"]), S["n"], S["q"], Fraction(1, 1 << LOG_INV_RATE)
    if n * eta * eta < 4 / rho:
        return None
    return 4 / (eta * q) + Fraction(2 ** 14 * n * n) / (rho ** 3 * eta ** 10 * q * q)


def affine_beep(S):
    """Theorem "t:affine_main_0" with N = q and t = 2 q: the fraction of bad affine challenges, the least
    number of points for which the sampling error is at most 2^-LAMBDA, and that error."""
    eta, n, q, ell, a = frac(S["eta"]), S["n"], S["q"], S["ell"], S["a"]
    dn = n - a
    if (dn + 2) * (dn + 1) > 2 * q or (dn + 2) ** 2 > q:
        fail("the field is too small for the affine theorem with N = q")
    if not (a - eta * n) ** 2 > ell * n:                     # delta < 1 - sqrt(1 - Delta(C+)) - eta, strictly
        fail(f"eta = {S['eta']}: delta is not below the Johnson bound of the code of dimension ell + 1 minus eta")
    L = johnson(n, ell + 1, eta)
    if L != S["L"]:
        fail(f"eta = {S['eta']}: the code of dimension ell + 1 has another list size ({L}) than the code ({S['L']}); "
             "the text says that they are the same")
    exact = johnson_at_agreement(n, ell + 1, a)
    if exact is None or exact > L:
        fail(f"eta = {S['eta']}: the list size {L} of the code of dimension ell + 1 is below its Johnson bound")
    t = 2 * q
    points, error = least_points(lambda m: Fraction((q * q * L) ** 3 * (ell + 1) ** m, q ** m * t * (t - 1) * (t - q)))
    return {"L": L, "fold": Fraction(t - 1, q * q), "m": points, "error": error}


def threshold(N, extra, g):
    """The threshold t with t - 1 + extra = 2^g."""
    t = (1 << g) - extra + 1
    if t < N + 1:
        fail("threshold below the least one")
    return t


def evader_degree(v, evader):
    """The error of one sample point of a zero evader on messages with 2^v entries is this number divided by q:
    v for the multilinear evader (Schwartz-Zippel for the multilinear extension, of total degree v), and 2^v - 1
    for the univariate one (the polynomial whose coefficients are the entries has at most 2^v - 1 roots; Lemma of
    Section "s:zero_evaders"). The tables of Section "Example instantiations" use the multilinear one, and the
    table of the introduction the univariate one (since 2026-12-21, see the head of this file)."""
    if evader == "multilinear":
        return v
    if evader == "univariate":
        return (1 << v) - 1
    fail(f"unknown zero evader {evader}")


def deep_error(S, M, v, m, t, evader="multilinear"):
    """(M L)^3 (v/q)^m / (t (t - 1) (t - N)), for a zero evader on messages with 2^v entries; with the univariate
    evader, ((2^v - 1)/q)^m in place of (v/q)^m (`evader_degree`)."""
    return Fraction((M * S["L"]) ** 3 * evader_degree(v, evader) ** m, S["q"] ** m * t * (t - 1) * (t - S["N"]))


def sampling_once(S, M, r, m, t):
    """kappa_pin + kappa_sample of Theorem "t:beep_soundness" for k = 2^r rows, with p_j = 1/q."""
    d, q, L = LOG_ELL, S["q"], S["L"]
    binding = Fraction(L * L * (r + d) ** m, 2 * q ** m)
    return binding + sum(deep_error(S, M, r - j + d, m, t) * q ** (j - 1) for j in range(1, r + 1))


def sampling_fold(S, M, r, j, m, t):
    """kappa_pin + kappa_sample of fold j when it has its own samples (Construction "c:BEEP" with k = 2 and the code
    C_j, with no new oracle when j > 1)."""
    d, q, L = LOG_ELL, S["q"], S["L"]
    binding = Fraction(L * L * (r - j + 1 + d) ** m, 2 * q ** m)
    return binding + deep_error(S, M, r - j + d, m, t)


def least_points(error):
    """The least m with error(m) <= 2^-LAMBDA, and that error."""
    target = Fraction(1, 1 << LAMBDA)
    for m in range(1, MAX_POINTS + 1):
        e = error(m)
        if e <= target:
            return m, e
    fail(f"more than {MAX_POINTS} points")


def variant(S, mca, g):
    """(M, t, error of a fold round) without the MCA error and with it. g = None: the least threshold."""
    M = S["count"] if mca else S["q"]
    extra = 2 * S["L"] if mca else 0
    t = S["N"] + 1 if g is None else threshold(S["N"], extra, g)
    return M, t, Fraction(t - 1 + extra, S["q"])


def stage(S, mca, r, g):
    """A stage with k = 2^r rows: the samples made once, and new samples for each fold."""
    M, t, fold = variant(S, mca, g)
    m_once, e_once = least_points(lambda m: sampling_once(S, M, r, m, t))
    folds = [least_points(lambda m, j=j: sampling_fold(S, M, r, j, m, t)) for j in range(1, r + 1)]
    return {"t": t, "fold": fold,
            "once": {"m": m_once, "error": e_once, "values": m_once * (r + 1)},
            "each": {"m": [m for m, _ in folds], "error": max(e for _, e in folds), "values": sum(2 * m for m, _ in folds)}}


# ------------------------------------------------------------------ the paragraph "Which configuration to use"
def rows_count(S, mca, width):
    """M of `deep_error` for a fold of two words of C^(width), the interleaving of C with `width` rows: q without
    an MCA error, and with it `width` times the count of C. Indeed, with no agreement loss: if a challenge is
    MCA-bad for two words u_1, u_2 of C^(width), then some codeword of C^(width) agrees with their fold on a set
    S, of the size that the definition asks, over which (u_1, u_2) does not have Correlated Agreement with
    C^(width). If the pair of the i-th rows of u_1, u_2 had Correlated Agreement with C over S for every i, the
    codewords of the rows would give it for (u_1, u_2). So it fails for some i, and the challenge is MCA-bad for
    that pair of rows, whose fold agrees on S with the i-th row of the codeword. A union bound over the rows
    gives at most width * count challenges."""
    return S["count"] * width if mca else S["q"]


def rows_group(S, mca, R, start, B, m, t, evader="multilinear"):
    """kappa_pin + kappa_sample of an execution of Construction "c:BEEP" with k = 2^B inside a fold of 2^R rows: the
    execution follows `start` folds, its code is C^(2^(R - start - B)), all its B folds use the same m points, and
    fold i of the execution has the count of the code C^(2^(R - start - i)) (`rows_count`). With start = 0 and
    B = R this is `sampling_once` when there is no MCA error. `evader`: the chain of zero evaders, multilinear (as in
    Section "Example instantiations") or univariate (Example "ex:univariate_chain"; see `evader_degree`)."""
    d, q, L = LOG_ELL, S["q"], S["L"]
    if not (0 <= start and 1 <= B <= R - start):
        fail(f"not an execution: it follows {start} folds and has {B} folds, of {R}")
    binding = Fraction(L * L * evader_degree(R - start + d, evader) ** m, 2 * q ** m)
    return binding + sum(deep_error(S, rows_count(S, mca, 1 << (R - start - i)), R - start - i + d, m, t, evader) * q ** (i - 1)
                         for i in range(1, B + 1))


def rows_splits(S, mca, R, g, evader="multilinear"):
    """Every way of folding 2^R rows with executions of the construction: for each split of the R folds into
    consecutive groups (`compositions`), the points of each execution (the least m with kappa_pin + kappa_sample <= 2^-LAMBDA),
    their sum, and the values that the prover sends, i.e. (B + 1) m for an execution of B folds with m points."""
    _, t, _ = variant(S, mca, g)
    group = {(start, B): least_points(lambda m, start=start, B=B: rows_group(S, mca, R, start, B, m, t, evader))
             for start in range(R) for B in range(1, R - start + 1)}
    out = {}
    for sizes in compositions(R):
        parts = [group[(sum(sizes[:u]), B)] for u, B in enumerate(sizes)]
        out[sizes] = {"points": [p for p, _ in parts], "total": sum(p for p, _ in parts),
                      "values": sum((B + 1) * p for (p, _), B in zip(parts, sizes)), "error": max(e for _, e in parts)}
    return out


def guideline(S, mca, g, what):
    """What the paragraph "Which configuration to use" says in general, checked for the code of S (see the head of
    this file). Returns the number m of points for k = 2, one row for the construction with k = 2^r for each r up
    to GUIDE_MAX_LOG_K, the r with the fewest values for each fold, and the splits of a fold of 2^R rows for R in
    GUIDE_LOG_KS."""
    M, t, _ = variant(S, mca, g)
    single = []
    for r in range(1, GUIDE_MAX_LOG_K + 1):
        points, error = least_points(lambda m, r=r: rows_group(S, mca, r, 0, r, m, t))
        single.append({"k": 1 << r, "points": points, "values": (r + 1) * points, "error": error})
        if not mca:
            same = stage(S, False, r, g)["once"]
            if (points, error, (r + 1) * points) != (same["m"], same["error"], same["values"]):
                fail(f"{what}, k = 2^{r}: `rows_group` and `stage` differ without the MCA error")
    m2 = single[0]["points"]
    plain = stage(S, mca, 1, g)["once"]
    if (m2, single[0]["error"]) != (plain["m"], plain["error"]):
        fail(f"{what}: the construction with k = 2 is not the one of the table")
    for r in range(1, max(GUIDE_LOG_KS) + 1):
        if single[r - 1]["points"] - m2 not in (r - 1, r):
            fail(f"{what}, k = 2^{r}: {single[r - 1]['points']} points, and {m2} for k = 2; the text says: about "
                 "m + r - 1 points")
    per_fold = [Fraction(row["values"], r) for r, row in enumerate(single, 1)]
    best = [r for r, x in enumerate(per_fold, 1) if x == min(per_fold)]
    if len(best) != 1 or best[0] == GUIDE_MAX_LOG_K:
        fail(f"{what}: the r with the fewest values for each fold is not unique, or it is the largest one that was "
             f"tried ({best})")
    best = best[0]
    if not (best - 1) ** 2 < m2 - 1 < (best + 1) ** 2:
        fail(f"{what}: the fewest values for each fold are with r = {best}, and m = {m2}; the text says: r is "
             "about sqrt(m - 1)")
    folds = []
    for R in GUIDE_LOG_KS:
        splits = rows_splits(S, mca, R, g)
        if not mca:
            uni = uniform_splits(S, M, R, t)
            if list(uni) != list(splits) or any(uni[x][key] != splits[x][key] for x in splits for key in ("points", "total", "values", "error")):
                fail(f"{what}, 2^{R} rows: `rows_splits` and `uniform_splits` differ without the MCA error")
        for sizes, sp in splits.items():
            if any(p - m2 not in (B - 1, B) for B, p in zip(sizes, sp["points"])):
                fail(f"{what}, 2^{R} rows, split {sizes}: {sp['points']} points, and {m2} for k = 2; the text says: "
                     "about m + r - 1 points for k = 2^r")
        least = min(sp["values"] for sp in splits.values())
        advised = (best,) * (R // best) if R % best == 0 else ((R,) if R < best else None)
        if advised is not None and splits[advised]["values"] != least:
            fail(f"{what}, 2^{R} rows: the split {advised} takes {splits[advised]['values']} values and the least "
                 f"number is {least}; the text says that k = 2^{best} is best")
        folds.append({"rows": 1 << R, "least_values": least,
                      "splits_with_the_least_values": [list(x) for x, sp in splits.items() if sp["values"] == least],
                      "splits": splits if R in (GUIDE_LOG_ROWS, HYP_LOG_K) else {}})        # every split only for the folds of the text
    return {"points": m2, "best_log_k": best, "single": single, "folds": folds}


# ------------------------------------------------------------------ other ways of making the samples: groups of folds with their own samples
def sampling_group(S, M, r, start, points, t):
    """kappa_pin + kappa_sample of a group of folds that has its own samples: the group starts after `start` of the r folds, it has
    len(points) folds, and its i-th fold uses the first points[i - 1] sample points. The zero evader phi^(0) of
    the chain of the group, which is the one in the term with L^2, uses points[0] of them (m_0 = m_1)."""
    d, q, L = LOG_ELL, S["q"], S["L"]
    points = list(points)
    if not points or points != sorted(points) or points[0] < 1 or start < 0 or start + len(points) > r:
        fail(f"not a group of folds: start {start}, points {points}, r = {r}")
    binding = Fraction(L * L * (r - start + d) ** points[0], 2 * q ** points[0])
    return binding + sum(deep_error(S, M, r - start - i + d, mi, t) * q ** (i - 1) for i, mi in enumerate(points, 1))


def group_values(points):
    """The values of zero evaders that the prover sends in a group: m_1 values after the samples, and then
    2 m_i - m_(i-1) values in the i-th fold (with m_0 = m_1), since the link check determines the rest."""
    return sum(points) + points[-1]


def least_group(S, M, r, start, B, t):
    """The numbers of points m_1 <= ... <= m_B of a group of B folds (see `sampling_group`) with the fewest values
    among those with kappa_pin + kappa_sample <= 2^-LAMBDA. On a tie: the fewest points m_B, and then the least vector.

    The search is exhaustive. Each term of kappa_pin + kappa_sample has to be at most 2^-LAMBDA, so fold i needs at least lo_i
    points, where lo_i is the least number for which this holds for its own term, made nondecreasing in i. All
    the nondecreasing vectors with lo_i <= m_i <= lo_i + GROUP_SEARCH are tried, in the order of their number of
    values. A vector outside this range has at least `group_values(lo) + GROUP_SEARCH + 1` values, and the
    result is checked to have fewer."""
    d, q = LOG_ELL, S["q"]
    target = Fraction(1, 1 << LAMBDA)
    lo = []
    for i in range(1, B + 1):
        own, _ = least_points(lambda mi, i=i: deep_error(S, M, r - start - i + d, mi, t) * q ** (i - 1))
        lo.append(max([own] + lo[-1:]))
    box = [p for p in product(*(range(x, x + GROUP_SEARCH + 1) for x in lo)) if list(p) == sorted(p)]
    for p in sorted(box, key=lambda p: (group_values(p), p[-1], p)):
        error = sampling_group(S, M, r, start, p, t)
        if error <= target:
            if group_values(p) >= group_values(lo) + GROUP_SEARCH + 1:
                fail("the search for the points of a group is not exhaustive; GROUP_SEARCH has to be larger")
            return {"points": list(p), "error": error, "values": group_values(p)}
    fail("no numbers of points for a group in the range of the search; GROUP_SEARCH has to be larger")


def compositions(r):
    """The splits of r folds into consecutive groups: the tuples of positive integers with sum r."""
    if r == 0:
        return [()]
    return [(first,) + rest for first in range(1, r + 1) for rest in compositions(r - first)]


def schedules(S, mca, r, g):
    """A stage with k = 2^r rows, for every split of its folds into consecutive groups that have their own
    samples, each group with the points of `least_group`. "nested": one group, i.e. the samples are made once
    and each fold uses only the points it needs. "each": r groups, i.e. new samples for each fold. "best": the
    split with the fewest values (on a tie: the fewest groups, and then the longest first groups)."""
    M, t, _ = variant(S, mca, g)
    group = {(start, B): least_group(S, M, r, start, B, t) for start in range(r) for B in range(1, r - start + 1)}

    def split(sizes):
        parts = [group[(sum(sizes[:u]), B)] for u, B in enumerate(sizes)]
        return {"groups": list(sizes), "points": [part["points"] for part in parts],
                "error": max(part["error"] for part in parts), "values": sum(part["values"] for part in parts)}

    splits = [split(sizes) for sizes in compositions(r)]
    best = min(splits, key=lambda sp: (sp["values"], len(sp["groups"]), [-B for B in sp["groups"]]))
    return {"nested": split((r,)), "each": split((1,) * r), "best": best, "splits": splits}


def uniform_group(S, M, r, start, B, t):
    """A group of B folds with its own samples (see `sampling_group`) in which all the folds use the same number of
    points, as in the table: the least such number with kappa_pin + kappa_sample <= 2^-LAMBDA, and the values that the prover
    sends (m values after the samples and m values in each fold)."""
    points, error = least_points(lambda mm: sampling_group(S, M, r, start, [mm] * B, t))
    return {"points": points, "error": error, "values": points * (B + 1)}


def uniform_splits(S, M, r, t):
    """Every split of the r folds into consecutive groups with their own samples, each group with the points of
    `uniform_group`: the points of the groups, their sum, and the values that the prover sends."""
    out = {}
    for sizes in compositions(r):
        parts = [uniform_group(S, M, r, sum(sizes[:u]), B, t) for u, B in enumerate(sizes)]
        out[sizes] = {"points": [part["points"] for part in parts], "total": sum(part["points"] for part in parts),
                      "values": sum(part["values"] for part in parts), "error": max(part["error"] for part in parts)}
    return out


# ------------------------------------------------------------------ part (b): a hypothetical code beyond the Johnson bound
def setting_capacity(eta):
    """Part (b): delta at distance eta from capacity, i.e. agreement A = ceil((rho + eta) n), for a hypothetical
    code with Delta(C) > delta such that the code and all its interleavings are (delta, 2^HYP_LOG_LIST)-list
    decodable. The list size is an assumption, not a bound, and there is no MCA error."""
    q, ell = 1 << QBITS, 1 << LOG_ELL
    n = ell << LOG_INV_RATE
    a = ell + ceil(frac(eta) * n)                                          # ceil((rho + eta) n): rho n = ell is an integer
    if not (frac(eta) > 0 and 1 <= n - a <= n - ell):
        fail(f"eta = {eta}: delta n = {n - a} is not in [1, n - ell]")      # N = delta n + 1 >= 2; Delta(C) > delta needs delta n <= n - ell
    if a * a >= n * (ell - 1):                                             # delta > 1 - sqrt(1 - Delta) for an MDS code
        fail(f"eta = {eta}: delta is not beyond the Johnson bound of an MDS code, which the text says it is")
    return {"eta": eta, "q": q, "ell": ell, "n": n, "a": a, "L": 1 << HYP_LOG_LIST, "N": n - a + 1}


def counting_bounds(S):
    """(lower, upper): exact bounds on log2 of the average number of codewords of a code with q^ell codewords in
    a ball of radius delta n = n - a, i.e. on log2 of q^ell Vol(n - a) / q^n, where Vol is the size of a ball.
    Some ball has at least the average, so 2^lower is a lower bound on the list size of every such code.

    lower: Vol(n - a) >= C(n, a) (q - 1)^(n - a) >= C(n, a) q^(n - a) / 2 (as (1 - 1/q)^n >= 1 - n/q >= 1/2), and
    C(n, a) >= 2^(n H(a/n)) / (n + 1) >= 2^(4 a (n - a) / n) / (n + 1), by H(p) >= 4 p (1 - p).
    upper: Vol(n - a) <= 2 C(n, a) q^(n - a) (each term of the sum that defines Vol is at most n / (q - 1) times
    the next one), and C(n, a) <= 2^n."""
    q, ell, n, a = S["q"], S["ell"], S["n"], S["a"]
    if not (2 * n <= q and n + 1 <= 1 << n.bit_length()):
        fail("the counting bounds need n <= q/2")
    shift = QBITS * (a - ell)
    return Fraction(4 * a * (n - a), n) - n.bit_length() - shift - 1, n - shift + 1


def bound_alone(S, v, t):
    """The least m for which the right-hand side of "e:beep_bound", (q L)^3 (v/q)^m / (t (t - 1) (t - N)), is at
    most 2^-LAMBDA, for a zero evader on messages with 2^v entries."""
    return least_points(lambda mm: deep_error(S, S["q"], v, mm, t))[0]


def two_batches(S, v, t, sigma):
    """Remark "r:two_batches" for a fold of two words whose messages have 2^v entries: the least m_1 with
    L^2 (v/q)^(m_1) / (2 sigma) <= 2^-LAMBDA, the least m_2 with
    ((1 + sigma) q)^3 (v/q)^(m_2) / (t (t - 1) (t - N)) <= 2^-LAMBDA, and the two errors."""
    q, L, sigma = S["q"], S["L"], Fraction(sigma)
    if sigma <= 0:
        fail("sigma has to be positive")
    first, e1 = least_points(lambda mm: Fraction(L * L * v ** mm, q ** mm) / (2 * sigma))
    second, e2 = least_points(lambda mm: ((1 + sigma) * q) ** 3 * Fraction(v ** mm, q ** mm) / (t * (t - 1) * (t - S["N"])))
    return {"first": first, "second": second, "errors": (e1, e2)}


def two_batches_rows(S, t, sigma, R, start, B):
    """Remark "r:two_batches_ior": an execution of Construction "c:BEEP" with k = 2^B rows and two batches of
    samples, inside a fold of 2^R rows, after `start` folds. Its word has messages of 2^(v_0) entries and the words of
    its fold i have 2^(v_i) entries, v_i = R - start - i + LOG_ELL. The first batch is the multilinear chain, made
    once, with the least m points for which
        L^2 (v_0/q)^m / 2 + sum_(i in [B]) q^(i-1) L^2 (v_i/q)^m / (2 sigma) + sum_(i in [B - 1]) q^i L^2 (v_i/q)^m / 2
    is at most 2^-LAMBDA (kappa_pin, the events E^1_i and the events G_i of the remark, with union bounds over the
    earlier folding challenges). The second batch of fold i has the least m'_i points for which
    ((1 + sigma) q)^3 (v_i/q)^(m'_i) / (t (t - 1) (t - N)) is at most 2^-LAMBDA. The prover sends (B + 1) m values
    of the first batch (one vector for each fold, as in Remark "r:one_vector") and 2 m'_i in fold i."""
    q, L, sigma = S["q"], S["L"], Fraction(sigma)
    if sigma <= 0 or not (0 <= start and 1 <= B <= R - start):
        fail(f"two batches for any k: sigma = {sigma}, an execution of {B} folds after {start} of {R}")
    v = [R - start - i + LOG_ELL for i in range(B + 1)]
    first, e1 = least_points(lambda mm: Fraction(L * L * v[0] ** mm, 2 * q ** mm)
                             + sum(Fraction(L * L * v[i] ** mm, q ** mm) * q ** (i - 1) / (2 * sigma) for i in range(1, B + 1))
                             + sum(Fraction(L * L * v[i] ** mm, 2 * q ** mm) * q ** i for i in range(1, B)))
    second = [least_points(lambda mm, i=i: ((1 + sigma) * q) ** 3 * Fraction(v[i] ** mm, q ** mm)
                           / (t * (t - 1) * (t - S["N"]))) for i in range(1, B + 1)]
    return {"first": first, "second": [p for p, _ in second], "points": first + sum(p for p, _ in second),
            "values": (B + 1) * first + 2 * sum(p for p, _ in second), "errors": (e1, max(e for _, e in second))}


# ------------------------------------------------------------------ the combination step of FTY26 (last row of part (b))
def fty_holds(q, mu, log_list, dn, lam, t1, t2, target, loss=0, list_size=None):
    """True if the bound of FTY26, Theorem 3.1, on the error of the round of the coefficients is at most `target`:

        first + dn/(q^2 - 1) + 2^(lam/3) K theta^(t2/3) <= target,
        K = c (1 + 2^(lam/2) L theta^(t1/2)),    c = (3 q^2 - 1)/(q^2 - 1),    theta = mu/q,    L = 2^log_list,

    where dn = delta n, and first = dn/q for loss = 0 and dn/(loss q) for a loss of `loss` > 0 positions. Exact:
    with B = target - first - dn/(q^2 - 1), S = 2^lam L^2 theta^t1 and R = B^3 / (c^3 2^lam theta^t2), the
    inequality is B > 0 and (1 + sqrt(S))^3 <= R. Since (1 + sqrt(S))^3 = 1 + 3 S + sqrt(S) (3 + S), this is
    R - 1 - 3 S >= 0 and S (3 + S)^2 <= (R - 1 - 3 S)^2. `lam` is an integer. With `list_size` given, L is
    `list_size` (any positive integer) and `log_list` is not used."""
    theta = Fraction(mu, q)
    first = Fraction(dn, q) if loss == 0 else Fraction(dn, loss * q)
    B = target - first - Fraction(dn, q * q - 1)
    if B <= 0:
        return False
    c = Fraction(3 * q * q - 1, q * q - 1)
    L2 = Fraction(4) ** log_list if list_size is None else Fraction(list_size * list_size)
    S = L2 * 2 ** lam * theta ** t1
    R = B ** 3 / (c ** 3 * 2 ** lam * theta ** t2)
    x = R - 1 - 3 * S
    return x >= 0 and S * (3 + S) ** 2 <= x * x


def fty_two_holds(q, mu, log_list, dn, lam, t1, t2, target, list_size=None):
    """True if the bound of FTY26 for two words over F_q, its Lemmas 3.2 and 3.3 with no agreement loss, on the
    error of the round of the coefficient is at most `target`:

        dn/q + 2^(lam/3) (1 + 2^(lam/2) L theta^(t1/2)) theta^(t2/3) <= target,    theta = mu/q,    L = 2^log_list.

    Lemma 3.3 with K = F_q and eta = 0: the first term of its bound (6) is (n - A + 1)/q = dn/q for the agreement
    A = n - dn + 1, and E|S_gamma| <= E|L_gamma| <= 1 + 2^(lam/2) L theta^(t1/2) by Lemma 3.2 (each of the two
    batches fails with probability 2^-lam). This is the bound of `fty_holds` without the factor
    c = (3 q^2 - 1)/(q^2 - 1) of K and without the term dn/(q^2 - 1), which come from the reduction of many words
    to two words over F_(q^2) in the proof of Theorem 3.1. Decided exactly as in `fty_holds` (with c = 1)."""
    theta = Fraction(mu, q)
    B = target - Fraction(dn, q)
    if B <= 0:
        return False
    L2 = Fraction(4) ** log_list if list_size is None else Fraction(list_size * list_size)
    S = L2 * 2 ** lam * theta ** t1
    R = B ** 3 / (2 ** lam * theta ** t2)
    x = R - 1 - 3 * S
    return x >= 0 and S * (3 + S) ** 2 <= x * x


def fty_small_K(q, mu, log_list, lam, t1):
    """True if K < 4 in `fty_holds`, i.e. if c (1 + sqrt(S)) < 4, i.e. if S < (4/c - 1)^2 (note that c < 4)."""
    c = Fraction(3 * q * q - 1, q * q - 1)
    S = Fraction(4) ** log_list * 2 ** lam * Fraction(mu, q) ** t1
    return c < 4 and S < (4 / c - 1) ** 2


def fty_points(q, mu, log_list, dn, lam, target, loss=0, list_size=None, two_words=False):
    """The pairs (t1, t2) with the least t1 + t2 for which `fty_holds`, from the largest first batch to the
    smallest. The bound decreases with t1 and with t2, so no pair with a smaller sum works. With `two_words` (a
    combination of two words, k = 2): the bound for two words `fty_two_holds` in place of Theorem 3.1."""
    if two_words and loss != 0:
        fail("FTY26: the bound for two words is only implemented with no agreement loss")
    for total in range(1, 2 * MAX_POINTS + 1):
        pairs = [(t1, total - t1) for t1 in range(total, -1, -1)
                 if (fty_two_holds(q, mu, log_list, dn, lam, t1, total - t1, target, list_size) if two_words
                     else fty_holds(q, mu, log_list, dn, lam, t1, total - t1, target, loss, list_size))]
        if pairs:
            return pairs
    fail("FTY26: the bound is not below the target for any number of points up to the maximum")


def fty_examples():
    """The examples of FTY26, as a check of `fty_holds`. For each row of the table of its Appendix A: K < 4, the
    error of the round of the coefficients is at most the stated power of two, and so is the total error. For the
    example of its Section 1.1 (n = 2^24, messages of 2^20 entries, the field with p^6 elements for
    p = 2^31 - 2^24 + 1, list size 2^2156, delta n = n - ceil(0.15 n), lam = 130, no agreement loss): the round of
    the coefficients has error at most 2^-130 with 24 + 4 points, and with no fewer points in total."""
    n, mu, agree, log_list = 1 << 16, 14, 31785, 748
    for qbits, h, (t1, t2), lam, total_bits, comb_bits in FTY_EXAMPLES:
        q, dn = 1 << qbits, n - agree
        if not (fty_small_K(q, mu, log_list, lam, t1)
                and fty_holds(q, mu, log_list, dn, lam, t1, t2, Fraction(1, 1 << comb_bits), h)
                and fty_holds(q, mu, log_list, dn, lam, t1, t2, Fraction(1, 1 << total_bits) - Fraction(2, 1 << lam), h)):
            fail(f"FTY26: the row (2^{qbits}, h = {h}, {t1} + {t2}) of the table of its Appendix A is not reproduced")
    q, n = (2 ** 31 - 2 ** 24 + 1) ** 6, 1 << 24
    pairs = fty_points(q, 20, 2156, n - ceil(Fraction(15, 100) * n), 130, Fraction(1, 1 << 130))
    if (24, 4) not in pairs or sum(pairs[0]) != 28:
        fail(f"FTY26: the 24 + 4 points of the example of its Section 1.1 are not reproduced: {pairs}")


# ------------------------------------------------------------------ formatting
def m(x):
    return f"${x}$"


def pow2(e):
    return f"$2^({e})$"


def one_of(values, what):
    values = sorted(set(values))
    if len(values) != 1:
        fail(f"{what} is not the same in all the rows: {values} (the text of the section assumes that it is)")
    return values[0]


def span(values):
    """One number, or the range of the numbers."""
    lo, hi = min(values), max(values)
    return m(lo) if lo == hi else f"${lo}$--${hi}$"


def listing(values):
    """The numbers as they are read in a sentence: "$a$, $b$ and $c$"."""
    cells = [m(v) for v in values]
    return cells[0] if len(cells) == 1 else ", ".join(cells[:-1]) + " and " + cells[-1]


def main():
    T, N, info = {}, {}, {"two_rows": [], "beyond_johnson": [], "two_batches_remark": []}
    q = 1 << QBITS

    # ---- the exponent of the fold rounds: the least one that all the columns of the two parts of the table allow
    settings = {eta: setting(eta) for eta in sorted(set(ETAS) | {REMARK_ETA})}
    hyp = {eta: setting_capacity(eta) for eta in HYP_ETAS}
    for eta, S in hyp.items():
        if not counting_bounds(S)[1] < 0:
            fail(f"eta = {eta}: the counting bound may not allow the hypothetical code of part (b)")
    excluded_eta, excluded_bits = HYP_EXCLUDED
    if not (excluded_bits >= HYP_LOG_LIST and counting_bounds(setting_capacity(excluded_eta))[0] > excluded_bits):
        fail(f"eta = {excluded_eta}: the counting bound is not above 2^{excluded_bits}, as HYP_EXCLUDED says")
    if not all(frac(eta) > frac(excluded_eta) for eta in HYP_ETAS):
        fail("part (b) has a slack that is not above the excluded one")
    g = max([least_exponent(S["N"], extra) for S in settings.values() for extra in (0, 2 * S["L"])]
            + [least_exponent(S["N"], 0) for S in hyp.values()])
    for S in settings.values():
        if QBITS - g < bits_float(Fraction(S["N"] + 2 * S["L"], q)) - FOLD_SLACK:
            fail(f"eta = {S['eta']}: the fold rounds lose more than {FOLD_SLACK} bits against the least threshold")
    for S in hyp.values():
        if QBITS - g < bits_float(Fraction(S["N"], q)) - FOLD_SLACK:
            fail(f"eta = {S['eta']}, part (b): the fold rounds lose more than {FOLD_SLACK} bits against the least threshold")

    # ---- part (a): a fold of two rows. One row of the table for each key, one column for each slack
    A = {key: [] for key in (
        "eta", "list", "queries", "deep", "mca", "affine-mca", "beep-fold", "beep-points", "beep-sampling",
        "mca-fold", "mca-points", "mca-sampling", "affine-fold", "affine-points", "affine-sampling")}
    pts, pts_mca, pts_affine, pow_mca, least_bits, batch_list, affine_out = [], [], [], [], [], [], []
    for eta in ETAS:
        S = settings[eta]
        plain, with_mca = stage(S, False, 1, g), stage(S, True, 1, g)
        for st in (plain, with_mca):
            if st["once"]["m"] != st["each"]["m"][0] or st["once"]["error"] != st["each"]["error"]:
                fail("for two rows the two variants are the same construction")
        deep_bits, deep_float, deep_eps = original_deep_bits(S["L"], S["ell"], QBITS)
        mca_error = Fraction(S["count"], q)
        Q = queries(S["n"], S["a"], LAMBDA)
        other_codes(S, g, plain["once"]["m"], Q)
        aff_mca, aff = affine_mca_error(S), affine_beep(S)
        if aff_mca is None:
            affine_out.append(eta)
        A["eta"].append(m(eta))
        A["list"].append(m(S["L"]))
        A["queries"].append(m(Q))
        A["deep"].append(m(deep_bits))
        A["mca"].append(m(bits_down(mca_error)))
        A["affine-mca"].append("---" if aff_mca is None else m(bits_down(aff_mca)))
        A["beep-fold"].append(m(bits_down(plain["fold"])))
        A["beep-points"].append(m(plain["once"]["m"]))
        A["beep-sampling"].append(m(bits_down(plain["once"]["error"])))
        A["mca-fold"].append(m(bits_down(with_mca["fold"])))
        A["mca-points"].append(m(with_mca["once"]["m"]))
        A["mca-sampling"].append(m(bits_down(with_mca["once"]["error"])))
        A["affine-fold"].append(m(bits_down(aff["fold"])))
        A["affine-points"].append(m(aff["m"]))
        A["affine-sampling"].append(m(bits_down(aff["error"])))
        pts.append(plain["once"]["m"])
        pts_mca.append(with_mca["once"]["m"])
        pts_affine.append(aff["m"])
        work = 0                                 # the least proof of work with (count / q) 2^-work <= 2^-LAMBDA
        while S["count"] > 1 << (QBITS - LAMBDA + work):
            work += 1
        pow_mca.append(work)
        least_bits.append(bits_down(Fraction(S["N"], q)))
        batch_list.append(bits_down(Fraction(S["L"], q)))
        least_plain, least_mca = stage(S, False, 1, None), stage(S, True, 1, None)
        N[f"mca:bits:{eta}"] = m(bits_down(mca_error))
        N[f"queries:{eta}"] = m(Q)
        N[f"list:{eta}"] = m(S["L"])
        info["two_rows"].append({
            "eta": eta, "n": S["n"], "agreement": S["a"], "delta_n": S["n"] - S["a"], "list": S["L"],
            "johnson_at_agreement": S["johnson_at_agreement"], "dkt_count": S["count"], "dkt_m": S["dkt_m"],
            "dkt_count_log2": log2(S["count"]), "dkt_closed_form_log2": bits_float(1 / S["closed"]),
            "queries": Q, "original_deep_bits": deep_float, "original_deep_log2_eps": -deep_eps,
            "threshold": plain["t"], "threshold_mca": with_mca["t"],
            "points": plain["once"]["m"], "sampling_bits": bits_float(plain["once"]["error"]),
            "points_mca": with_mca["once"]["m"], "sampling_bits_mca": bits_float(with_mca["once"]["error"]),
            "least_threshold": {"fold_bits": bits_float(Fraction(S["N"], q)),
                                "points": least_plain["once"]["m"], "points_mca": least_mca["once"]["m"]},
            "affine_mca_bits": None if aff_mca is None else bits_float(aff_mca),
            "affine": {"list": aff["L"], "fold_bits": bits_float(aff["fold"]), "points": aff["m"],
                       "sampling_bits": bits_float(aff["error"])},
        })
    T["a"] = A
    one_of(A["beep-fold"] + A["mca-fold"], "the bits of a fold round")
    if affine_out != [ETAS[-1]]:
        fail(f"the hypothesis of the affine MCA bound fails for {affine_out}; the text says: only for the last slack")

    # ---- what the text states about the least thresholds: one more point in the rows with the smallest eta
    # (the slacks are listed from the largest to the smallest), and in no other row
    for key in ("points", "points_mca"):
        more_points = [row["least_threshold"][key] - row[key] for row in info["two_rows"]]
        if any(x not in (0, 1) for x in more_points) or more_points != sorted(more_points) or more_points[-1] != 1:
            fail(f"the points at the least thresholds ({key}): {more_points} more than in the table")
    if [frac(e) for e in ETAS] != sorted((frac(e) for e in ETAS), reverse=True):
        fail("the slacks of part (a) have to be listed from the largest to the smallest")

    # ---- the example at the end of Remark "r:two_batches", which is typed by hand in main.typ: the code of part
    # (a) with slack REMARK_ETA, a fold of two rows, the threshold of the table and sigma = SIGMA
    S = settings[REMARK_ETA]
    _, t, _ = variant(S, False, g)
    for log_list, stated in REMARK_TWO_BATCHES.items():
        S2 = S if log_list is None else dict(S, L=1 << log_list)
        tb = two_batches(S2, LOG_ELL, t, SIGMA)
        found = (bound_alone(S2, LOG_ELL, t), tb["first"], tb["second"])
        if found != stated:
            size = "of the Johnson bound" if log_list is None else f"2^{log_list}"
            fail(f"Remark r:two_batches states the points {stated} for the list size {size}, and the script finds "
                 f"{found}; the text of the remark has to change")
        info["two_batches_remark"].append({"eta": REMARK_ETA, "list_log2": log2(S2["L"]), "points_one_batch": found[0],
                                           "points_first_batch": found[1], "points_second_batch": found[2]})

    # ---- part (b): the hypothetical code beyond the Johnson bound, without an MCA error. One row of the table for
    # each key, one column for each slack. A failure below means that the text of the section has to change
    r = HYP_LOG_K
    fty_examples()
    B = {key: [] for key in ("eta", "queries", "fold", "points", "batches", "once", "fty", "evals-points",
                             "evals-batches", "evals-fty-two", "evals-once", "evals-fty-k", "each",
                             "batches-k", "evals-batches-k")}
    hyp_pts, hyp_first, hyp_second, hyp_fty = [], [], [], []
    hyp_once, hyp_once_values, hyp_each, hyp_each_total, hyp_each_values = [], [], [], [], []
    hyp_two = []                                                       # round aiedit54
    rows_a = {row["eta"]: row for row in info["two_rows"]}
    for eta in HYP_ETAS:
        S, row_a = hyp[eta], rows_a[eta]                                 # row_a: the column of part (a) with the same slack
        M, t, fold = variant(S, False, g)
        two, many = stage(S, False, 1, g), stage(S, False, r, g)
        if two["once"]["m"] != two["each"]["m"][0] or two["once"]["error"] != two["each"]["error"]:
            fail("for two rows the two variants are the same construction")
        Q = queries(S["n"], S["a"], LAMBDA)
        if not Q < row_a["queries"]:
            fail(f"eta = {eta}: part (b) has {Q} queries and part (a) has {row_a['queries']}, with a smaller delta")
        if two["once"]["values"] != 2 * two["once"]["m"] or many["once"]["values"] != (r + 1) * many["once"]["m"]:
            fail("the evaluations of the samples made once are not (1 + log k) m")
        # the two batches of Remark "r:two_batches" for the fold of two rows. The remark compares them with the bound
        # "e:beep_bound" alone, and the table with kappa_pin + kappa_sample: the two have to need the same number of points
        tb = two_batches(S, LOG_ELL, t, SIGMA)
        if bound_alone(S, LOG_ELL, t) != two["once"]["m"]:
            fail(f"eta = {eta}, part (b): the bound e:beep_bound alone needs another number of points than kappa_pin + kappa_sample")
        # (round aiedit54) Remark "r:two_batches_ior": the fold of the 2^r rows in one execution with two batches of
        # samples. With k = 2 it has to take the points of "r:two_batches", although its first batch also pins the word
        tbk, tb2 = two_batches_rows(S, t, SIGMA, r, 0, r), two_batches_rows(S, t, SIGMA, 1, 0, 1)
        if (tb2["first"], tb2["second"]) != (tb["first"], [tb["second"]]):
            fail(f"eta = {eta}, part (b): with k = 2 the two batches of r:two_batches_ior are not those of r:two_batches")
        # the splits of the r folds into groups with their own samples, for the `info` of the JSON. The row "samples
        # made once" of the table is the split into one group
        uni = uniform_splits(S, M, r, t)
        once, each = uni[(r,)], uni[(1,) * r]
        if (once["points"], once["values"], once["error"]) != ([many["once"]["m"]], many["once"]["values"], many["once"]["error"]):
            fail("one group with the same points in all the folds is not the variant `samples made once`")
        if (each["points"], each["values"], each["error"]) != (many["each"]["m"], many["each"]["values"], many["each"]["error"]):
            fail("r groups of one fold are not the variant `new samples at every fold`")
        sch = schedules(S, False, r, g)
        # the combination step of FTY26 for the same code and the same errors: each batch has error 2^-LAMBDA, and
        # the round of the coefficients has at most the error of a fold round. No agreement loss, so the bound is
        # for the agreement a + 1. A failure of a check below means that the text of the section has to change
        dn = S["n"] - S["a"]
        if not q > 2 * dn:      # hypothesis (2) of FTY26: q > ceil(2 delta / (Delta(C) - delta)) - 2, and Delta(C) - delta >= 1/n
            fail(f"eta = {eta}, part (b): the field is too small for the hypothesis (2) of FTY26")
        fty = fty_points(q, LOG_ELL, HYP_LOG_LIST, dn, LAMBDA, fold)
        f1, f2 = fty[0]                                                    # the pair with the largest first batch
        if not fty_small_K(q, LOG_ELL, HYP_LOG_LIST, LAMBDA, f1):
            fail(f"eta = {eta}, part (b): K >= 4 for the first batch of {f1} points of FTY26")
        if queries(S["n"], S["a"] + 1, LAMBDA) != Q:
            fail(f"eta = {eta}, part (b): one more position of agreement changes the number of queries, so the row "
                 "of the queries does not hold for the rows of FTY26")
        B["eta"].append(m(eta))
        B["queries"].append(m(Q))
        B["fold"].append(m(bits_down(fold)))
        # the sample points
        B["points"].append(m(two["once"]["m"]))
        B["batches"].append(f"${tb['first']} + {tb['second']}$")
        B["once"].append(m(many["once"]["m"]))
        B["fty"].append(f"${f1} + {f2}$")
        hyp_fty.append((f1, f2))
        # the evaluations, i.e. the values that the prover sends: (1 + log k) m for our construction, two for
        # each point of the two batches of the remark (two rows), and one for each row and each point for FTY26
        B["evals-points"].append(m(two["once"]["values"]))
        B["evals-batches"].append(m(2 * (tb["first"] + tb["second"])))
        # the row "k = 2" of FTY26 takes its bound for two words (`fty_two_holds`); the table has one row with the
        # points of FTY26 (Theorem 3.1, for any k), so the bound for two words has to need as many points
        fty_two = fty_points(q, LOG_ELL, HYP_LOG_LIST, dn, LAMBDA, fold, two_words=True)
        if sum(fty_two[0]) != f1 + f2:
            fail(f"eta = {eta}, part (b): FTY26 for two words needs {fty_two[0]} points, and with Theorem 3.1 {f1} + {f2}")
        # the introduction says (since the afternoon of 2026-12-21) that near capacity FTY26 needs fewer sample points
        # than the construction, with k = 2 and with k = 2^r, and so fewer evaluations for k = 2
        if not (f1 + f2 < two["once"]["m"] and f1 + f2 < many["once"]["m"] and 2 * (f1 + f2) < two["once"]["values"]):
            fail(f"eta = {eta}, part (b): FTY26 does not need fewer points than the construction, as the introduction says")
        B["evals-fty-two"].append(m(2 * sum(fty_two[0])))
        B["evals-once"].append(m(many["once"]["values"]))
        second = one_of(tbk["second"], "the points of the second batches of r:two_batches_ior")   # the cell shows one number
        B["batches-k"].append(f"${tbk['first']} + {r} dot {second}$")
        B["evals-batches-k"].append(m(tbk["values"]))
        hyp_two.append(tbk)
        B["evals-fty-k"].append(m((f1 + f2) << r))
        # the points of "new samples at every fold": not a row of the table since the fourth round of 2026-12-16,
        # and still written so that a main.typ from before that round compiles with this JSON
        B["each"].append(m(sum(many["each"]["m"])))
        hyp_pts.append(two["once"]["m"])
        hyp_first.append(tb["first"])
        hyp_second.append(tb["second"])
        hyp_once.append(many["once"]["m"])
        hyp_once_values.append(many["once"]["values"])
        hyp_each += many["each"]["m"]
        hyp_each_total.append(sum(many["each"]["m"]))
        hyp_each_values.append(many["each"]["values"])
        info["beyond_johnson"].append({
            "eta": eta, "n": S["n"], "agreement": S["a"], "delta_n": S["n"] - S["a"], "list_log2": HYP_LOG_LIST,
            "queries": Q, "threshold": t, "fold_bits": bits_float(fold),
            "two_rows": {"points": two["once"]["m"], "sampling_bits": bits_float(two["once"]["error"]),
                         "two_batches": {"sigma": SIGMA, "points_first": tb["first"], "points_second": tb["second"],
                                         "bits_first": bits_float(tb["errors"][0]), "bits_second": bits_float(tb["errors"][1])}},
            "k_rows": {"k": 1 << r,
                       "once": {"points": many["once"]["m"], "values": many["once"]["values"], "sampling_bits": bits_float(many["once"]["error"])},
                       "each": {"points": many["each"]["m"], "values": many["each"]["values"], "sampling_bits": bits_float(many["each"]["error"])},
                       "splits": [{"groups": list(sizes), "points": sp["points"], "values": sp["values"]} for sizes, sp in uni.items()],
                       "once_with_only_the_points_needed": {"points": sch["nested"]["points"][0], "values": sch["nested"]["values"]}},
            "fty26": {"lambda": LAMBDA, "agreement": S["a"] + 1, "target_bits": bits_float(fold),
                      "pairs_with_the_least_sum": [list(p) for p in fty], "points_first": f1, "points_second": f2,
                      "pairs_with_the_least_sum_two_words": [list(p) for p in fty_two],
                      "values_for_two_rows": 2 * sum(fty_two[0]), "values_for_k_rows": (f1 + f2) << r},
        })
        info["beyond_johnson"][-1]["k_rows"]["two_batches"] = {
            "sigma": SIGMA, "points_first": tbk["first"], "points_second": tbk["second"], "points": tbk["points"],
            "values": tbk["values"], "bits_first": bits_float(tbk["errors"][0]), "bits_second": bits_float(tbk["errors"][1])}
    T["b"] = B
    one_of(A["beep-fold"] + A["mca-fold"] + B["fold"], "the bits of a fold round")
    N["hyp:list"] = pow2(HYP_LOG_LIST)
    N["hyp:eta:min"] = m(min(HYP_ETAS, key=frac))
    N["hyp:excluded:eta"] = m(excluded_eta)
    N["hyp:excluded:bits"] = pow2(excluded_bits)
    N["hyp:field-bits"] = m(QBITS)
    N["hyp:k"] = m(1 << r)
    N["hyp:folds"] = m(r)
    N["hyp:sigma"] = m(SIGMA)
    N["hyp:points"] = span(hyp_pts)
    N["hyp:batches:first"] = m(one_of(hyp_first, "the points of the first batch"))
    N["hyp:batches:second"] = m(one_of(hyp_second, "the points of the second batch"))
    N["hyp:once:points"] = span(hyp_once)
    N["hyp:once:values"] = span(hyp_once_values)
    N["hyp:each:points"] = span(hyp_each)
    N["hyp:each:total"] = span(hyp_each_total)
    N["hyp:each:values"] = span(hyp_each_values)
    fty_first, fty_second = one_of(hyp_fty, "the points of FTY26")
    N["hyp:fty:first"], N["hyp:fty:second"] = m(fty_first), m(fty_second)
    N["hyp:fty:total"] = m(fty_first + fty_second)
    N["hyp:fty:values"] = m((fty_first + fty_second) << r)
    N["hyp:two:first"] = m(one_of([x["first"] for x in hyp_two], "the first batch of r:two_batches_ior"))
    N["hyp:two:second"] = m(one_of([p for x in hyp_two for p in x["second"]], "the second batches of r:two_batches_ior"))
    N["hyp:two:points"] = span([x["points"] for x in hyp_two])
    N["hyp:two:values"] = span([x["values"] for x in hyp_two])

    # ---- the paragraph "Which configuration to use": which k = 2^r to take when executions of the construction
    # are composed, in the settings of the two tables. Its first point (part (a)): a fold of 2^r1 rows,
    # r1 = GUIDE_LOG_ROWS, with k = 4, with k = 2 and with k = 2^r1. Its second point (part (b)): a fold of 2^r rows,
    # r = HYP_LOG_K, with k = 2^r (the best k, the one of the table), with k = 2^(r - 1) followed by k = 2 (key
    # "half"), and with k = 2. A failure below means that the text of the paragraph has to change
    r1 = GUIDE_LOG_ROWS
    if r1 not in GUIDE_LOG_KS or r1 % 2 != 0 or r1 < 4 or r not in GUIDE_LOG_KS or r < 2:
        fail("a fold of the paragraph `Which configuration to use` is not among the checked ones, or the one of its "
             "first point cannot be made with k = 4")
    by_k_a = {2: (1,) * r1, 4: (2,) * (r1 // 2), 1 << r1: (r1,)}
    by_k_b = {2: (1,) * r, "half": (r - 1, 1), 1 << r: (r,)}
    info["guideline"] = []
    guide = {}

    def record(name, table, eta, mca, G, R, by_k):
        many = next(x for x in G["folds"] if x["rows"] == 1 << R)
        row = {"best_k": 1 << G["best_log_k"], "points": G["points"],
               "values": {k: many["splits"][sizes]["values"] for k, sizes in by_k.items()},
               "total": {k: many["splits"][sizes]["total"] for k, sizes in by_k.items()}}
        guide.setdefault(name, []).append(row)
        info["guideline"].append({
            "table": table, "eta": eta, "mca": mca, "points_for_k_2": G["points"], "best_k": row["best_k"],
            # one string for each k: "points, values, values for each fold"
            "construction_with_k": {str(x["k"]): f"{x['points']} points, {x['values']} values, {float(Fraction(x['values'], u)):.2f} for each fold"
                                    for u, x in enumerate(G["single"], 1)},
            # a split "2+2" is two executions of two folds each, i.e. k = 4 twice; its string: "points of each execution,
            # values". Every split is listed for the fold of 2^HYP_LOG_K rows only
            "folds": [dict({"rows": x["rows"], "least_values": x["least_values"],
                            "splits_with_the_least_values": ["+".join(map(str, sizes)) for sizes in x["splits_with_the_least_values"]]},
                           **({"splits": {"+".join(map(str, sizes)): f"{'+'.join(map(str, sp['points']))} points, {sp['values']} values"
                                          for sizes, sp in x["splits"].items()}} if x["splits"] else {}))
                      for x in G["folds"]]})
        return many

    for mca in (False, True):
        for eta, row_a in zip(ETAS, info["two_rows"]):
            what = f"eta = {eta}, {'with' if mca else 'without'} the MCA error"
            G = guideline(settings[eta], mca, g, what)
            if G["points"] != row_a["points_mca" if mca else "points"]:
                fail(f"{what}: the points for k = 2 are not those of the table")
            record("mca" if mca else "plain", "a", eta, mca, G, r1, by_k_a)
    for u, eta in enumerate(HYP_ETAS):
        what = f"eta = {eta}, part (b)"
        G = guideline(hyp[eta], False, g, what)
        many = record("hyp", "b", eta, False, G, r, by_k_b)
        once, each = many["splits"][by_k_b[1 << r]], many["splits"][by_k_b[2]]
        if G["points"] != hyp_pts[u] or (once["total"], once["values"], each["total"], each["values"]) != (
                hyp_once[u], hyp_once_values[u], hyp_each_total[u], hyp_each_values[u]):
            fail(f"{what}: the numbers of the paragraph `Which configuration to use` are not those of part (b)")

    def column(name, k, key="values"):
        return [row[key][k] for row in guide[name]]

    # first point, with the MCA error: k = 2 is best, and the text gives its values against those of k = 2^r1, as
    # two ranges
    if any(row["best_k"] != 2 for row in guide["mca"]) or not max(column("mca", 2)) < min(column("mca", 1 << r1)):
        fail("with the MCA error the text says that k = 2 is best, with `a against b` evaluations for k = 2 and k = 2^r1")
    if len(set(column("mca", 2))) == 1 or len(set(column("mca", 1 << r1))) == 1:
        fail("with the MCA error the values of a fold of 2^r1 rows do not depend on the slack; the text says that they do")
    N["guide:rows"] = m(1 << r1)
    N["guide:mca:best"] = m(2)
    N["guide:mca:k2"] = span(column("mca", 2))
    N["guide:mca:k16"] = span(column("mca", 1 << r1))
    # first point, without it: k = 4 is best, and the text gives one number for each of k = 4, k = 2 and k = 2^r1
    plain = [one_of(column("plain", k), f"the values of a fold of 2^r1 rows with k = {k}") for k in (4, 2, 1 << r1)]
    if any(row["best_k"] != 4 for row in guide["plain"]) or not plain[0] < plain[1] < plain[2]:
        fail("without the MCA error the text says that k = 4 is best, and it gives the values as k = 4, then k = 2, then k = 2^r1")
    N["guide:best"] = m(4)
    N["guide:k4"], N["guide:k2"], N["guide:k16"] = (m(x) for x in plain)
    # second point: the best k is the k = 2^r of part (b) of the table, and the text gives the values of k = 2^r,
    # then of k = 2^(r - 1) followed by k = 2, then of k = 2
    hyp_best = one_of([row["best_k"] for row in guide["hyp"]], "the best k of part (b)")
    if not (hyp_best == 1 << r and max(column("hyp", 1 << r)) < min(column("hyp", "half")) and max(column("hyp", "half")) < min(column("hyp", 2))):
        fail("in part (b) the text says that the k of the table is the best one, with the values of k = 2^r, then of "
             "k = 2^(r - 1) followed by k = 2, then of k = 2")
    N["guide:hyp:best"] = m(hyp_best)
    N["guide:hyp:once"] = span(column("hyp", 1 << r))
    N["guide:hyp:half"] = span(column("hyp", "half"))
    N["guide:hyp:half:k"] = m(1 << (r - 1))
    N["guide:hyp:k2"] = span(column("hyp", 2))
    if N["guide:hyp:once"] != N["hyp:once:values"] or N["guide:hyp:k2"] != N["hyp:each:values"]:
        fail("the numbers of part (b) in the paragraph `Which configuration to use` are not those of its text")

    # ---- the table of the introduction ("tab:intro_numbers"): a fold of 2^HYP_LOG_K rows in the settings of the two
    # parts, each with the split into executions that takes the fewest values, and FTY26 for the same rows and
    # errors in the sentence after it. A failure below means that the text of the introduction has to change
    intro_plain, intro_mca, intro_fty = [], [], []
    for eta in ETAS:
        S = settings[eta]
        intro_plain.append(min(sp["values"] for sp in rows_splits(S, False, r, g).values()))
        intro_mca.append(min(sp["values"] for sp in rows_splits(S, True, r, g).values()))
        _, _, fold = variant(S, False, g)
        dn = S["n"] - S["a"]
        if not q > 2 * dn:      # hypothesis (2) of FTY26, as in part (b)
            fail(f"eta = {eta}, introduction: the field is too small for the hypothesis (2) of FTY26")
        f1, f2 = fty_points(q, LOG_ELL, None, dn, LAMBDA, fold, list_size=S["L"])[0]
        intro_fty.append(f1 + f2)
    hyp_least = [min(sp["values"] for sp in rows_splits(hyp[eta], False, r, g).values()) for eta in HYP_ETAS]
    if hyp_least != hyp_once_values:
        fail("introduction: for the code of part (b) the fewest values are not those of one execution with k = 2^HYP_LOG_K")
    if not max(intro_mca) <= min(intro_plain) < max(intro_plain) + 1 <= min(intro_fty) << r:
        fail("introduction: with the MCA error the prover does not send the fewest values, or FTY26 does not need more")
    if not max(hyp_once_values) < (fty_first + fty_second) << r:
        fail("introduction: for the code of part (b) FTY26 does not need more values")
    N["intro:rows"] = m(1 << r)
    N["intro:list"] = span([row["list"] for row in info["two_rows"]])
    N["hyp:eta:max"] = m(max(HYP_ETAS, key=frac))
    best_points = {False: [], True: []}     # the points of the construction with the best k, as in `guideline`
    best_values = {False: [], True: []}     # and its values, (1 + log k) m (since the round of 2026-12-20, 15:45)
    k2_values = {False: [], True: []}       # a fold of 2^r rows with k = 2 in every execution (same round)
    for eta in ETAS:
        for mca in (False, True):
            G = guideline(settings[eta], mca, g, f"introduction, eta = {eta}")
            best = G["single"][G["best_log_k"] - 1]
            if best["values"] != (G["best_log_k"] + 1) * best["points"]:
                fail(f"introduction, eta = {eta}: the values of the best k are not (1 + log k) m")
            best_points[mca].append(best["points"])
            best_values[mca].append(best["values"])
            k2_values[mca].append(rows_splits(settings[eta], mca, r, g)[(1,) * r]["values"])
    hyp_best, hyp_k2 = [], []
    for eta in HYP_ETAS:
        G = guideline(hyp[eta], False, g, f"introduction, part (b), eta = {eta}")
        hyp_best.append(G["single"][G["best_log_k"] - 1]["values"])
        hyp_k2.append(rows_splits(hyp[eta], False, r, g)[(1,) * r]["values"])
    if not (min(k2_values[False]) >= max(intro_plain) and k2_values[True] == intro_mca and min(hyp_k2) > max(hyp_least)):
        fail("introduction: with k = 2 in every execution the prover sends fewer values than with the best split")
    N["intro:best:points"] = span(best_points[False])
    N["intro:mca:best:points"] = span(best_points[True])
    N["intro:best:values"] = span(best_values[False])
    N["intro:mca:best:values"] = span(best_values[True])
    N["intro:hyp:best:values"] = span(hyp_best)
    N["intro:k2:values"] = span(k2_values[False])
    N["intro:mca:k2:values"] = span(k2_values[True])
    N["intro:hyp:k2:values"] = span(hyp_k2)
    if N["intro:hyp:k2:values"] != N["guide:hyp:k2"]:
        fail("introduction: the fold of 2^r rows with k = 2 for the code of part (b) is not the one of the paragraph "
             "`Which configuration to use`")

    # ---- (round of 2026-12-20, about 16:10) the total number of sample points of each configuration of the fold of
    # 2^r rows, and FTY26 in its best configuration: consecutive combinations of 2^B words (B >= 1, the B's add up to
    # r), each with its own two batches of samples; a combination of 2^B words of C^(2^(r - a - B)) after a folds has
    # messages of 2^(LOG_ELL + r - a - B) entries, and the prover sends 2^B (t_1 + t_2) values. The best
    # configuration (of BEEP, and of FTY26) is the one with the fewest values, and among those the fewest points
    def fty_costs(S, part_b, fold, evader="multilinear"):
        # `evader`: the samples of FTY26 are multilinear (its bound (1), theta = mu/q); with univariate samples
        # (since 2026-12-21, for the introduction) theta = (2^mu - 1)/q, which `fty_holds` gets as its `mu`
        dn, costs = S["n"] - S["a"], {}

        def rec(done, split):
            if done == r:
                points = values = a = 0
                for B in split:
                    mu = evader_degree(LOG_ELL + (r - a - B), evader)
                    # an execution with k = 2 (B = 1) takes the bound for two words (`fty_two_holds`), one
                    # with k > 2 Theorem 3.1 (since the afternoon of 2026-12-21)
                    t1, t2 = (fty_points(q, mu, HYP_LOG_LIST, dn, LAMBDA, fold, two_words=B == 1) if part_b
                              else fty_points(q, mu, None, dn, LAMBDA, fold, list_size=S["L"], two_words=B == 1))[0]
                    points, values, a = points + t1 + t2, values + ((t1 + t2) << B), a + B
                costs[split] = (values, points)
                return
            for B in range(1, r - done + 1):
                rec(done + B, split + (B,))
        rec(0, ())
        return costs

    def beep_best(S, mca):
        splits = rows_splits(S, mca, r, g)
        return min((sp["values"], sum(sp["points"])) for sp in splits.values())

    k2_points = {False: [], True: []}
    best_total = {False: [], True: []}
    fty_best, fty_best_splits = {"a": [], "b": []}, set()
    fty_k2, fty_once = {"a": [], "b": []}, {"a": [], "b": []}          # (values, points), round aiedit53
    for part, group, etas in (("a", settings, ETAS), ("b", hyp, HYP_ETAS)):
        for eta in etas:
            S = group[eta]
            _, _, fold = variant(S, False, g)
            costs = fty_costs(S, part == "b", fold)
            once = costs[(r,)]
            want = ((intro_fty[ETAS.index(eta)] << r, intro_fty[ETAS.index(eta)]) if part == "a"
                    else ((fty_first + fty_second) << r, fty_first + fty_second))
            if once != want:
                fail(f"introduction, eta = {eta}: FTY26 with all the rows at once is not the one of the text: {once}")
            least = min(costs.values())
            fty_best[part].append(least)
            fty_k2[part].append(costs[(1,) * r])
            fty_once[part].append(once)
            fty_best_splits.add(tuple(sorted((s for s, c in costs.items() if c == least), reverse=True))[0])
            if part == "a":
                for mca in (False, True):
                    k2_points[mca].append(sum(rows_splits(S, mca, r, g)[(1,) * r]["points"]))
                    best_total[mca].append(beep_best(S, mca))
    hyp_k2_points = [sum(rows_splits(hyp[eta], False, r, g)[(1,) * r]["points"]) for eta in HYP_ETAS]
    hyp_best_total = [beep_best(hyp[eta], False) for eta in HYP_ETAS]
    # the configurations (the numbers of rows of the combinations) that are the best in some column. Since an
    # execution of FTY26 with k = 2 takes the bound for two words (afternoon of 2026-12-21), for the code of part (a)
    # the best one is k = 2 in every execution at the smallest slack and 4, 4 and 2 rows at the others, so it is no
    # longer the same in all the columns; main.typ reads none of the keys intro:fty:best:*, and
    # intro:fty:best:split lists every such configuration
    fty_splits = sorted((sorted((1 << B for B in s), reverse=True) for s in fty_best_splits), key=lambda s: (len(s), s))
    if [v for v, _ in best_total[False]] != intro_plain or [v for v, _ in best_total[True]] != intro_mca \
            or [v for v, _ in hyp_best_total] != hyp_once_values or [p for _, p in hyp_best_total] != hyp_once:
        fail("introduction: the best configuration of BEEP does not have the values of the table")
    if not all(b[0] < f[0] for b, f in zip(best_total[False], fty_best["a"])) or \
            not all(b[0] < f[0] for b, f in zip(hyp_best_total, fty_best["b"])):
        fail("introduction: FTY26 in its best configuration needs fewer values than BEEP in its best one")
    N["intro:k2:points"] = span(k2_points[False])
    N["intro:mca:k2:points"] = span(k2_points[True])
    N["intro:hyp:k2:points"] = span(hyp_k2_points)
    N["intro:best:total"] = span([p for _, p in best_total[False]])
    N["intro:mca:best:total"] = span([p for _, p in best_total[True]])
    N["intro:hyp:best:total"] = span([p for _, p in hyp_best_total])
    N["intro:fty:best:points"] = span([p for _, p in fty_best["a"]])
    N["intro:fty:best:values"] = span([v for v, _ in fty_best["a"]])
    N["intro:hyp:fty:best:points"] = span([p for _, p in fty_best["b"]])
    N["intro:hyp:fty:best:values"] = span([v for v, _ in fty_best["b"]])
    N["intro:fty:best:split"] = " or ".join(listing(s) for s in fty_splits)
    B["fty-best-points"] = [m(p) for _, p in fty_best["b"]]       # rows of part (b) of the table (since this round)
    B["evals-fty-best"] = [m(v) for v, _ in fty_best["b"]]
    intro_extra = ({"points_k2": k2_points[False], "points_k2_mca": k2_points[True],
                                 "points_best": [p for _, p in best_total[False]],
                                 "points_best_mca": [p for _, p in best_total[True]],
                                 "part_b_points_k2": hyp_k2_points, "part_b_points_best": [p for _, p in hyp_best_total],
                                 "fty26_best_split_rows": fty_splits,
                                 "fty26_best": {"a": fty_best["a"], "b": fty_best["b"]}})     # added to info below

    # ---- (round aiedit53) FTY26 with k = 2 in every execution, as Section "Concurrent work" describes it: since
    # its points do not depend on k, fewer values than with all the rows at once and as few as in its best
    # configuration, but more points than with all the rows at once; more values and more points than BEEP in its
    # best configuration, without the MCA error and with it; and for the code of part (b), the same points and
    # values as BEEP with k = 2 in every execution and the two batches of "r:two_batches" (sigma = SIGMA, words of
    # C^(16), ..., C, as in the row "k = 2, using r:two_batches" of part (b) of the table)
    for part, beep in (("a", best_total[False]), ("b", hyp_best_total)):
        for k2, once, least, ours in zip(fty_k2[part], fty_once[part], fty_best[part], beep):
            if not (k2[0] < once[0] and k2[0] == least[0] and k2[0] > ours[0] and k2[1] > once[1] and k2[1] > ours[1]):
                fail(f"introduction, part ({part}): FTY26 with k = 2 in every execution is not as the text says: "
                     f"{k2}, with all the rows at once {once}, best {least}, BEEP {ours}")
    if not all(k2[0] > v and k2[1] > p for k2, (v, p) in zip(fty_k2["a"], best_total[True])):
        fail("introduction: FTY26 with k = 2 in every execution does not need more than BEEP with the MCA error")
    two_k2 = []
    for eta in HYP_ETAS:
        S = hyp[eta]
        _, t, _ = variant(S, False, g)
        points = sum(tb["first"] + tb["second"] for tb in (two_batches(S, v, t, SIGMA)
                                                           for v in range(LOG_ELL + r - 1, LOG_ELL - 1, -1)))
        two_k2.append((2 * points, points))
    if two_k2 != fty_k2["b"]:
        fail(f"introduction, part (b): BEEP with k = 2 and two batches {two_k2} is not FTY26 with k = 2 {fty_k2['b']}")
    N["intro:fty:k2:points"] = span([p for _, p in fty_k2["a"]])
    N["intro:fty:k2:values"] = span([v for v, _ in fty_k2["a"]])
    N["intro:hyp:fty:k2:points"] = span([p for _, p in fty_k2["b"]])
    N["intro:hyp:fty:k2:values"] = span([v for v, _ in fty_k2["b"]])
    intro_extra.update({"fty26_k2": {"a": fty_k2["a"], "b": fty_k2["b"]}, "part_b_k2_two_batches": two_k2})

    # ---- (round aiedit54) the two batches of samples for any k, Remark "r:two_batches_ior". What the remark, the
    # introduction and Section "Concurrent work" say: for the code of part (b), one execution with k = 2^r has the
    # fewest values and the fewest points among all the splits with two batches in every execution; it takes fewer
    # values than with one batch, and more points; fewer values and fewer points than FTY26 with k = 2 in every
    # execution, whose values are the fewest of FTY26; with k = 2 in every execution it takes the points and values
    # of FTY26 with k = 2. For the code of part (a), two batches never lower the values of an execution, so no split
    # that uses them in some of its executions has fewer values than the best one with one batch
    def two_splits(S):
        _, t, _ = variant(S, False, g)
        part = {(start, B): two_batches_rows(S, t, SIGMA, r, start, B) for start in range(r) for B in range(1, r - start + 1)}
        return {sizes: (sum(part[(sum(sizes[:u]), B)]["values"] for u, B in enumerate(sizes)),
                        sum(part[(sum(sizes[:u]), B)]["points"] for u, B in enumerate(sizes)))
                for sizes in compositions(r)}, part
    def one_batch(S, part):
        _, t, _ = variant(S, False, g)
        return {key: least_points(lambda mm, key=key: rows_group(S, False, r, key[0], key[1], mm, t))[0] for key in part}
    two_best = []
    for eta, once_v, once_p, k2, least, x in zip(HYP_ETAS, hyp_once_values, hyp_once, fty_k2["b"], fty_best["b"], hyp_two):
        splits, part = two_splits(hyp[eta])
        best = splits[(r,)]
        if best != (x["values"], x["points"]) or any(v < best[0] or p < best[1] for v, p in splits.values()):
            fail(f"eta = {eta}, part (b): with two batches, one execution with k = 2^r is not the best split: {best}")
        if not (best[0] < once_v and best[1] > once_p and best[0] < k2[0] == least[0] and best[1] < k2[1]):
            fail(f"eta = {eta}, part (b): two batches for any k {best} against one batch ({once_v}, {once_p}) and "
                 f"FTY26 with k = 2 {k2} are not as the text says")
        if splits[(1,) * r] != k2:
            fail(f"eta = {eta}, part (b): with k = 2 in every execution, the two batches of r:two_batches_ior are not "
                 f"FTY26 with k = 2: {splits[(1,) * r]} and {k2}")
        # nor does a split with one batch in some executions and two in the others take fewer values
        one = one_batch(hyp[eta], part)
        for sizes in compositions(r):
            keys = [(sum(sizes[:u]), B) for u, B in enumerate(sizes)]
            for choice in product((False, True), repeat=len(keys)):
                if sum(part[key]["values"] if two else (key[1] + 1) * one[key] for key, two in zip(keys, choice)) < best[0]:
                    fail(f"eta = {eta}, part (b): a split with one or two batches in each execution takes fewer values "
                         f"than one execution with k = 2^r and two batches")
        two_best.append(best)
    for eta in ETAS:
        _, part = two_splits(settings[eta])
        one = one_batch(settings[eta], part)
        for (start, B), x in part.items():
            if x["values"] <= (B + 1) * one[(start, B)] or x["points"] < one[(start, B)]:
                fail(f"eta = {eta}: two batches lower the values or the points of an execution with k = 2^{B} after "
                     f"{start} folds")
    intro_extra.update({"part_b_two_batches_any_k": two_best})

    # ---- (round aiedit55, 2026-12-21) the number of points grows with k: one execution with k = 2^r needs more
    # points than a fold of two rows, for the code of part (b). The introduction quoted both numbers for a few
    # hours that morning, and says that the number of points grows with log k
    if not all(once > two for once, two in zip(hyp_once, hyp_pts)):
        fail("part (b): one execution with k = 2^r does not need more points than a fold of two rows")
    N["intro:values"] = span(intro_plain)
    N["intro:mca:values"] = span(intro_mca)
    N["intro:fty:points"] = span(intro_fty)
    N["intro:fty:values"] = span([x << r for x in intro_fty])
    info["introduction"] = {"rows": 1 << r, "etas": list(ETAS), "values": intro_plain, "values_mca": intro_mca,
                            "fty26_points": intro_fty, "fty26_values": [x << r for x in intro_fty],
                            "part_b_values": hyp_once_values}
    info["introduction"].update(intro_extra)

    # ---- (2026-12-21) the table of the introduction with the univariate zero evaders, which the introduction takes
    # since that day (see the head of this file); the multilinear keys intro:* above stay. For the fold of 2^r rows:
    # the best configuration of the construction (the fewest values, and then the fewest points), and FTY26 with
    # univariate samples too, so that both use the same zero evaders. Also the points of a fold of two rows with the
    # univariate chain, for Example "ex:univariate_chain". A failure below means that the text has to change
    uni_best = {"plain": [], "mca": [], "hyp": []}                      # (values, points) of the best configuration
    uni_splits = {"plain": [], "mca": [], "hyp": []}                    # its splits (folds of each execution)
    uni_two = {"plain": [], "mca": [], "hyp": []}                       # the points of a fold of two rows
    multi_two = {"plain": pts, "mca": pts_mca, "hyp": hyp_pts}          # the same with the multilinear chain (tables)
    for name, group, etas, mca in (("plain", settings, ETAS, False), ("mca", settings, ETAS, True),
                                   ("hyp", hyp, HYP_ETAS, False)):
        for u, eta in enumerate(etas):
            S = group[eta]
            splits = rows_splits(S, mca, r, g, "univariate")
            best = min((sp["values"], sp["total"]) for sp in splits.values())
            ties = {sizes for sizes, sp in splits.items() if (sp["values"], sp["total"]) == best}
            if name in INTRO_UNI_BEST_SPLITS and ties != INTRO_UNI_BEST_SPLITS[name]:
                fail(f"introduction, univariate, {name}, eta = {eta}: the best configurations are {sorted(ties)}, and the "
                     f"text names {sorted(INTRO_UNI_BEST_SPLITS[name])}")
            uni_best[name].append(best)
            uni_splits[name].append(sorted(ties))
            _, t, _ = variant(S, mca, g)
            if least_points(lambda mm: rows_group(S, mca, 1, 0, 1, mm, t))[0] != multi_two[name][u]:
                fail(f"introduction, univariate, {name}, eta = {eta}: `rows_group` for two rows is not the table")
            uni_two[name].append(least_points(lambda mm: rows_group(S, mca, 1, 0, 1, mm, t, "univariate"))[0])
    # the introduction says that, with the MCA error, the best configuration (which depends on eta) runs the
    # construction three to five times, each time with k = 2 or k = 4
    if not all(3 <= len(sizes) <= 5 and set(sizes) <= {1, 2} for ties in uni_splits["mca"] for sizes in ties):
        fail(f"introduction, univariate, with the MCA error: the best configurations are {uni_splits['mca']}; the text "
             "says: three to five executions, each with k = 2 or k = 4")
    # Example "ex:univariate_chain": a few more points than the multilinear chain for a fold of two rows
    for name in ("plain", "hyp"):
        if not all(1 <= x - y <= 5 for x, y in zip(uni_two[name], multi_two[name])):
            fail(f"univariate chain, {name}: the points of a fold of two rows {uni_two[name]} against "
                 f"{multi_two[name]}; the text says: a few more")
    # FTY26 with univariate samples: theta = (2^mu - 1)/q in place of mu/q (`fty_costs`)
    uni_fty_k2, uni_fty_once = {"a": [], "b": []}, {"a": [], "b": []}   # (values, points)
    for part, group, etas in (("a", settings, ETAS), ("b", hyp, HYP_ETAS)):
        for eta in etas:
            S = group[eta]
            _, _, fold = variant(S, False, g)
            costs = fty_costs(S, part == "b", fold, "univariate")
            uni_fty_k2[part].append(costs[(1,) * r])
            uni_fty_once[part].append(costs[(r,)])
    # Section "Concurrent work": with all the rows at once FTY26 takes more values than the construction but fewer
    # points (since the afternoon of 2026-12-21 the section quotes these points too); with k = 2 in every execution it
    # takes fewer values than with all the rows at once and more than the construction (with the MCA error too, for
    # the code of part (a)), and more points than both
    for part, ours in (("a", uni_best["plain"]), ("a", uni_best["mca"]), ("b", uni_best["hyp"])):
        for (k2v, k2p), (ov, op), (v, p) in zip(uni_fty_k2[part], uni_fty_once[part], ours):
            if not (ov > v and op < p and v < k2v < ov and k2p > op and k2p > p):
                fail(f"introduction, univariate, part ({part}): FTY26 with k = 2 ({k2v}, {k2p}) and with all the rows at "
                     f"once ({ov}, {op}) against the construction ({v}, {p}) are not as the text says")
    N["intro:uni:values"] = span([v for v, _ in uni_best["plain"]])
    N["intro:uni:mca:values"] = span([v for v, _ in uni_best["mca"]])
    N["intro:uni:hyp:values"] = span([v for v, _ in uni_best["hyp"]])
    N["intro:uni:best:total"] = span([p for _, p in uni_best["plain"]])
    N["intro:uni:mca:best:total"] = span([p for _, p in uni_best["mca"]])
    N["intro:uni:hyp:best:total"] = span([p for _, p in uni_best["hyp"]])
    N["intro:uni:fty:k2:values"] = span([v for v, _ in uni_fty_k2["a"]])
    N["intro:uni:fty:k2:points"] = span([p for _, p in uni_fty_k2["a"]])
    N["intro:uni:hyp:fty:k2:values"] = span([v for v, _ in uni_fty_k2["b"]])
    N["intro:uni:hyp:fty:k2:points"] = span([p for _, p in uni_fty_k2["b"]])
    N["intro:uni:fty:values"] = span([v for v, _ in uni_fty_once["a"]])
    N["intro:uni:hyp:fty:values"] = span([v for v, _ in uni_fty_once["b"]])
    N["intro:uni:fty:points"] = span([p for _, p in uni_fty_once["a"]])
    N["intro:uni:hyp:fty:points"] = span([p for _, p in uni_fty_once["b"]])
    N["uni:points"] = m(one_of(uni_two["plain"], "the number of points of a fold of two rows with the univariate chain"))
    N["uni:points:mca"] = span(uni_two["mca"])
    N["uni:hyp:points"] = span(uni_two["hyp"])
    info["introduction_univariate"] = {
        "rows": 1 << r, "etas": list(ETAS), "hyp_etas": list(HYP_ETAS),
        # (values, points) of the best configuration, and its splits (the folds of each execution, in order)
        "best": uni_best, "best_splits": {name: [[list(s) for s in x] for x in xs] for name, xs in uni_splits.items()},
        "two_rows_points": uni_two, "two_rows_points_multilinear": multi_two,
        "fty26_k2": uni_fty_k2, "fty26_all_at_once": uni_fty_once}

    # ---- the numbers of the text
    N["field"] = pow2(QBITS)
    N["ell"] = pow2(LOG_ELL)
    N["n"] = pow2(LOG_ELL + LOG_INV_RATE)
    N["rate"] = "$1\\/" + str(1 << LOG_INV_RATE) + "$"
    N["lambda"] = m(LAMBDA)
    N["target"] = pow2(-LAMBDA)
    N["eta:first"], N["eta:last"] = m(ETAS[0]), m(ETAS[-1])
    N["fold:threshold"] = pow2(g)
    N["fold:error"] = pow2(g - QBITS)
    N["fold:bits"] = m(QBITS - g)
    N["fold:pow"] = m(max(0, LAMBDA - (QBITS - g)))
    N["least:bits-min"], N["least:bits-max"] = m(min(least_bits, key=float)), m(max(least_bits, key=float))
    N["points"] = m(one_of(pts, "the number of points of a fold of two rows"))
    N["points:mca"] = m(one_of(pts_mca, "the number of points of a fold of two rows with the MCA error"))
    N["pow:mca-min"], N["pow:mca-max"] = m(min(pow_mca)), m(max(pow_mca))
    mca_bits = [c.strip("$") for c in A["mca"]]
    N["mca:bits-min"], N["mca:bits-max"] = m(min(mca_bits, key=float)), m(max(mca_bits, key=float))
    N["mca:error-min"], N["mca:error-max"] = pow2("-" + max(mca_bits, key=float)), pow2("-" + min(mca_bits, key=float))
    N["mca:bits:last"] = N[f"mca:bits:{ETAS[-1]}"]
    N["queries:first"], N["queries:last"] = N[f"queries:{ETAS[0]}"], N[f"queries:{ETAS[-1]}"]
    N["batch:bits"] = m(bits_down(Fraction(1, q)).replace(".0", ""))
    N["batch:list-min"], N["batch:list-max"] = m(min(batch_list, key=float)), m(max(batch_list, key=float))
    N["deep:bits-max"] = m(max((c.strip("$") for c in A["deep"]), key=float))
    affine_mca_bits = [c.strip("$") for c in A["affine-mca"] if c != "---"]
    N["affine:mca-bits-min"], N["affine:mca-bits-max"] = m(min(affine_mca_bits, key=float)), m(max(affine_mca_bits, key=float))
    N["affine:eta-out"] = m(affine_out[0])
    N["affine:fold-bits"] = m(one_of(A["affine-fold"], "the bits of the affine fold").strip("$").replace(".0", ""))
    N["affine:points"] = m(one_of(pts_affine, "the number of points of the affine fold"))

    out = {
        "generated_by": "paper/scripts/fold_numbers.py",
        "parameters": {"qbits": QBITS, "log_ell": LOG_ELL, "log_inv_rate": LOG_INV_RATE, "lambda": LAMBDA,
                       "etas": list(ETAS), "hyp_etas": list(HYP_ETAS), "hyp_log_list": HYP_LOG_LIST, "hyp_log_k": HYP_LOG_K, "sigma": SIGMA,
                       "guide_log_ks": list(GUIDE_LOG_KS), "guide_max_log_k": GUIDE_MAX_LOG_K},
        "numbers": N,
        "tables": T,
        "info": info,
    }
    target = PAPER / "tables" / "fold_numbers.json"
    target.write_text(json.dumps(out, indent=1, sort_keys=True) + "\n")
    print(f"wrote {target}: {len(N)} numbers, {len(T)} tables")
    if "--print" in sys.argv:
        for name, table in T.items():
            print(f"\n== part ({name})")
            for key, cells in table.items():
                print(f"  {key:16}" + " | ".join(f"{c.replace('$', ''):>7}" for c in cells))
        print()
        for key in sorted(N):
            print(f"  {key:24} {N[key]}")
        print()
        for row in info["two_rows"]:
            print(f"  eta {row['eta']}: least threshold: fold {row['least_threshold']['fold_bits']:.2f} bits, "
                  f"points {row['least_threshold']['points']} and {row['least_threshold']['points_mca']} (MCA); "
                  f"count 2^{row['dkt_count_log2']:.2f} (closed form 2^{row['dkt_closed_form_log2']:.2f})")
        print()
        for row in info["beyond_johnson"]:
            two, many = row["two_rows"], row["k_rows"]
            print(f"  part (b), eta {row['eta']}: delta n = {row['delta_n']}, two rows: {two['points']} points "
                  f"({two['sampling_bits']:.1f} bits), two batches {two['two_batches']['points_first']} + "
                  f"{two['two_batches']['points_second']} ({two['two_batches']['bits_first']:.1f} and "
                  f"{two['two_batches']['bits_second']:.1f} bits); k = {many['k']}: once {many['once']['points']} points, "
                  f"{many['once']['values']} values ({many['once']['sampling_bits']:.1f} bits), every fold "
                  f"{many['each']['points']} points, {many['each']['values']} values")
            print("      splits (groups: points, values): "
                  + "; ".join(f"{sp['groups']}: {sp['points']}, {sp['values']}" for sp in many["splits"]))
            print(f"      once, each fold with only the points it needs: {many['once_with_only_the_points_needed']}")
            print(f"      FTY26, Theorem 3.1 (lambda = {row['fty26']['lambda']}, no agreement loss): pairs with the least sum "
                  f"{row['fty26']['pairs_with_the_least_sum']}, {row['fty26']['values_for_k_rows']} values for k = {many['k']}")
        print()
        for row in info["guideline"]:
            name = f"table ({row['table']}), eta {row['eta']}" + (", MCA" if row["mca"] else "")
            print(f"  which configuration, {name}: m = {row['points_for_k_2']}, best k = {row['best_k']}; "
                  + "; ".join(f"k = {k}: {x}" for k, x in row["construction_with_k"].items()))
            for x in row["folds"]:
                print(f"      {x['rows']} rows: least {x['least_values']} values, with {', '.join(x['splits_with_the_least_values'])}"
                      + "".join(f"; {sizes}: {sp}" for sizes, sp in x.get("splits", {}).items()))
        print()
        for row in info["two_batches_remark"]:
            print(f"  Remark r:two_batches, eta {row['eta']}, list 2^{row['list_log2']:.1f}: {row['points_one_batch']} points "
                  f"against {row['points_first_batch']} + {row['points_second_batch']}")


if __name__ == "__main__":
    main()
