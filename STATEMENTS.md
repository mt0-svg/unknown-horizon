# From the paper to the proof

The Lean declarations behind each numbered statement of the paper, all proved, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. `paper/statement_map.sh` writes this table from the TeX source. The rounds are numbered from 0 in Lean and from 1 in the paper.

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1 | `UnknownHorizon.bodyPrice`, `UnknownHorizon.BodyAchieves`, `UnknownHorizon.halfRange_le_iff`, `UnknownHorizon.bodyRegret_le_iff` | `UnknownHorizon/DefsGeneral.lean`, `UnknownHorizon/General/Body.lean` |
| Theorem 1.2 | `UnknownHorizon.bodyPrice_eq_martingaleConst`, `UnknownHorizon.bodyPrice_attained`, `UnknownHorizon.bodyPrice_le_limsup`, `UnknownHorizon.bodyPrice_le_limsup_randomized`, `UnknownHorizon.price_eq_martingaleConst` | `UnknownHorizon/General/Martingale.lean` |
| Theorem 1.3 | `UnknownHorizon.bodyLower_le_price`, `UnknownHorizon.K1`, `UnknownHorizon.asymmetry_eq_zero_iff`, `UnknownHorizon.bodyDefect_eq_zero_iff`, `UnknownHorizon.body_equality_learner`, `UnknownHorizon.K1_ellipsoid` | `UnknownHorizon/General/BodyLower.lean`, `UnknownHorizon/General/BodyEq.lean`, `UnknownHorizon/General/Ellipsoid.lean` |
| Corollary 1.4 | `UnknownHorizon.N1`, `UnknownHorizon.defect_le_price`, `UnknownHorizon.parallelogram_iff_inner` | `UnknownHorizon/Main.lean`, `UnknownHorizon/Lower/Targets.lean`, `UnknownHorizon/Upper/Hilbert.lean` |
| Theorem 1.5 | `UnknownHorizon.body_upper`, `UnknownHorizon.bodyPrice_le_ellipsoid` | `UnknownHorizon/General/BodyUpper.lean`, `UnknownHorizon/Prices.lean` |
| Theorem 1.6 | `UnknownHorizon.experts_limsup`, `UnknownHorizon.experts_upper_beta`, `UnknownHorizon.expertBeta_unique`, `UnknownHorizon.expertBeta_two`, `UnknownHorizon.expertBeta_le`, `UnknownHorizon.three_experts_lower`, `UnknownHorizon.three_experts_upper` | `UnknownHorizon/General/Simplex.lean`, `UnknownHorizon/General/ExpertsUpper.lean` |
| Theorem 1.7 | `UnknownHorizon.price_sup_plane`, `UnknownHorizon.price_l1_plane`, `UnknownHorizon.lam_one_bounds` | `UnknownHorizon/Sup/Planes.lean`, `UnknownHorizon/Sup/Lam.lean` |
| Theorem 1.8 | `UnknownHorizon.U1`, `UnknownHorizon.U1_energy`, `UnknownHorizon.hasDerivAt_h`, `UnknownHorizon.L1`, `UnknownHorizon.L1_randomized` | `UnknownHorizon/Upper/Inner.lean`, `UnknownHorizon/OneVar.lean`, `UnknownHorizon/Lower/Targets.lean` |
| Theorem 1.9 | `UnknownHorizon.smooth_upper`, `UnknownHorizon.smooth_achieves` | `UnknownHorizon/Upper/Smooth.lean` |
| Theorem 2.1 | `UnknownHorizon.treeBound_of_learner` | `UnknownHorizon/General/Learner.lean` |
| Theorem 2.2 | `UnknownHorizon.body_anytime` | `UnknownHorizon/General/Anytime.lean` |
| Lemma 2.3 | `UnknownHorizon.comparison` | `UnknownHorizon/Lower/Game.lean` |
| Lemma 2.4 | `UnknownHorizon.exit_two` | `UnknownHorizon/General/Learner.lean` |
| Lemma 2.5 | `UnknownHorizon.le_treeValue`, `UnknownHorizon.homValue_le`, `UnknownHorizon.treeValue_lip`, `UnknownHorizon.treeValue_step`, `UnknownHorizon.treeValue_smul`, `UnknownHorizon.treeValue_clock`, `UnknownHorizon.mean_treeValue_le` | `UnknownHorizon/General/Value.lean`, `UnknownHorizon/General/Average.lean` |
| Lemma 2.6 | `UnknownHorizon.touches_homValue` | `UnknownHorizon/General/Anytime.lean` |
| Lemma 2.7 | `UnknownHorizon.avg_le`, `UnknownHorizon.le_avg`, `UnknownHorizon.avg_anti`, `UnknownHorizon.avg_mono`, `UnknownHorizon.avg_step`, `UnknownHorizon.drop_nonneg`, `UnknownHorizon.drop_le`, `UnknownHorizon.drop_space`, `UnknownHorizon.avg_clock` | `UnknownHorizon/General/Average.lean` |
| Lemma 2.8 | `UnknownHorizon.avg_round`, `UnknownHorizon.touches_avg` | `UnknownHorizon/General/Average.lean`, `UnknownHorizon/General/Anytime.lean` |
| Proposition 2.9 | `UnknownHorizon.exists_extension'`, `UnknownHorizon.exists_limsup` | `UnknownHorizon/General/Limsup.lean` |
| Lemma 3.1 | `UnknownHorizon.gamma_unique`, `UnknownHorizon.kummerM_eq`, `UnknownHorizon.gamma_kummer`, `UnknownHorizon.gamma_bounds`, `UnknownHorizon.expInt_sqrt_two_lt`, `UnknownHorizon.m_lt_one` | `UnknownHorizon/Gamma.lean`, `UnknownHorizon/Kummer.lean`, `UnknownHorizon/General/Ray.lean` |
| Lemma 3.2 | `UnknownHorizon.h_sub_mul_slope`, `UnknownHorizon.h_tangent`, `UnknownHorizon.h_le_taylor`, `UnknownHorizon.slope_le_mul_k`, `UnknownHorizon.slope_le_one`, `UnknownHorizon.k_le_gamma`, `UnknownHorizon.slope_sub_le_log`, `UnknownHorizon.sub_gamma_le_h`, `UnknownHorizon.h_zero` | `UnknownHorizon/OneVar.lean` |
| Theorem 4.1 | `UnknownHorizon.bodyLower_le` | `UnknownHorizon/General/BodyLower.lean` |
| Lemma 4.2 | `UnknownHorizon.le_of_step` | `UnknownHorizon/General/Compare.lean` |
| Lemma 4.3 | `UnknownHorizon.ray_bound` | `UnknownHorizon/General/Ray.lean` |
| Proposition 4.4 | `UnknownHorizon.TreeBound.mean_le_div` | `UnknownHorizon/General/Ray.lean` |
| Lemma 4.5 | `UnknownHorizon.Gain.exists_linear` | `UnknownHorizon/General/Linear.lean` |
| Proposition 5.1 | `UnknownHorizon.scalar_step` | `UnknownHorizon/Upper/Scalar.lean` |
| Corollary 5.2 | `UnknownHorizon.scalar_regret` | `UnknownHorizon/Upper/Scalar.lean` |
| Proposition 5.3 | `UnknownHorizon.norm_add_sq_le` | `UnknownHorizon/Upper/Smooth.lean` |
| Proposition 5.4 | `UnknownHorizon.body_equality_learner` | `UnknownHorizon/General/BodyEq.lean` |
| Lemma 5.5 | `UnknownHorizon.asymmetry_eq_zero_iff`, `UnknownHorizon.bodyDefect_eq_zero_iff` | `UnknownHorizon/General/BodyLower.lean` |
| Lemma 5.6 | `UnknownHorizon.parallelogram_iff_inner`, `UnknownHorizon.dual_parallelogram_le`, `UnknownHorizon.defect_le_dual` | `UnknownHorizon/Upper/Hilbert.lean`, `UnknownHorizon/Duality.lean`, `UnknownHorizon/Lower/Targets.lean` |
| Theorem 6.1 | `UnknownHorizon.experts_upper_beta` | `UnknownHorizon/General/ExpertsUpper.lean` |
| Lemma 6.2 | `UnknownHorizon.pot_le_step` | `UnknownHorizon/Sup/OneCoord.lean` |
| Lemma 6.3 | `UnknownHorizon.neg_sub_le_thetaE` | `UnknownHorizon/General/ExpertsUpper.lean` |
| Theorem 7.1 | `UnknownHorizon.l1_upper`, `UnknownHorizon.price_l1_le` | `UnknownHorizon/Sup/UpperL1.lean` |
| Proposition 7.2 | `UnknownHorizon.lam_one_le_price`, `UnknownHorizon.lam_one_le_limsup` | `UnknownHorizon/Sup/LowerPlane.lean`, `UnknownHorizon/Sup/Lattice.lean` |
| Lemma 7.3 | `UnknownHorizon.pot_step_margin`, `UnknownHorizon.log_pot_step` | `UnknownHorizon/Sup/LowerPlane.lean` |
| Lemma 7.4 | `UnknownHorizon.le_of_exit` | `UnknownHorizon/Sup/LowerPlane.lean` |
