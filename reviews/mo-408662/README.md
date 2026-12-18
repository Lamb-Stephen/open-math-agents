# A sharp sorted singular value bound for doubling the sampling frequency

[JoJo's MathOverflow 408662](https://mathoverflow.net/questions/408662) uses cyclic Hankel matrices, first sample at T/n, last at T. Write s,t for the decreasing singular values before and after doubling, padding s with n zeros. V is the sum of absolute consecutive changes in the fine samples including last to first.

Sampling.dataBound gives |t_j - 2 s_j| ≤ V/√2 simultaneously at all 2n ranks. Sampling.sharp verifies equality at the second rank for the four real samples (1,1,-1,-1). The old spectrum is (2,0) and the new one is (2√2,2√2,0,0). This data can be sampled from a smooth signal by polynomial interpolation.

Sampling.signal and Sampling.main give V ≤ LT + |F(0)-F(T)| for Lipschitz or bounded-derivative signals. The error between t_j/(2n) and s_j/n is thus at most (LT+|F(0)-F(T)|)/(2n√2), with the extra ranks covered as well. The constant claimed sharp is for the discrete V bound.

Singular values include multiplicities via the characteristic polynomial of the Gram matrix, nonnegativity and descending order. Spectrum.lean adapts the spectral and radix-two identities of open-math-agents mo-408662 (@connoranderson, @Genbox, #33046), Apache 2.0. The key estimate here is summation by parts. For either root w of an alias pair z,−z, |1−w| |F̂(w)| ≤ V. At least one multiplier is ≥√2. The smaller magnitude is therefore ≤V/√2. The larger differs from twice the old magnitude by at most the smaller one by the reverse triangle inequality. Pair larger with twice the old value and smaller with zero. Sorting cannot increase the maximum error.

Lean 4.33.1. From a fresh directory run lake update, lake exe cache get, then lake env bash verify.sh.
