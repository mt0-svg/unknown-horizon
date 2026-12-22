# From the paper to the proof

The Lean declarations behind each numbered statement of the paper, all proved, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. `paper/statement_map.sh` writes this table from the TeX source. The rounds are numbered from 0 in Lean and from 1 in the paper.

The declarations of the theorems, propositions and corollaries state all of them. For Theorem 1.2(g), they give the two explicit bounds of Theorem 15.1, from which the form with $`O`$ follows, and the limit. Those of sixteen lemmas state less than the text, or state it in another form. The part that the text adds is:

- Lemma 2.3: the general form. `comparison` is the case of the walk `z ± 1` on the integers, `le_of_exit` that of any two successors and a constant `ϑ`. The text uses these two cases only;
- Lemma 2.5(e): the bound of `√W′ - √W` by `(W′ - W)/(2√W)`;
- Lemma 2.8: the two declarations put together, the first for the point `x`, the second for the inequality;
- Lemma 4.5: the last claim, the case `b = γ`;
- Lemma 6.3(a): the continuity of `m_D″`;
- Lemma 6.4: the case of the two functions `N(S ± t g)` (the declaration is for two functions with their properties);
- Lemmas 7.2(c) and 11.1(b): the second of the two inequalities behind the equality, which is the first one for the inverse;
- Lemma 7.3: the last claim, the case `y = 0`;
- Lemma 8.4: the formula of the isometry (the declaration says that there is one);
- Lemma 10.4: the signs `ε`, `ε′` (the declaration writes the half sum without them, and it is the same for every choice);
- Lemma 12.3: the symmetry of the second derivative (the declaration has a bound for each order of its arguments);
- Lemma 12.5(a): the sign of the right side;
- Lemma 13.2(a) and (c): the scores that are not integers in decreasing order, which the two adversaries do not use;
- Lemma 14.1: the equality of the two sets (the declaration has its consequence for the sign of a polynomial);
- Lemma 15.3: that the steps are in `{-1, 1}^k` (the declaration bounds the mean of the square function by `√t`, which is what the proof of Proposition 15.5 uses).

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1 | `UnknownHorizon.bodyPrice`, `UnknownHorizon.BodyAchieves`, `UnknownHorizon.price`, `UnknownHorizon.expertPrice`, `UnknownHorizon.halfRange_le_iff`, `UnknownHorizon.bodyRegret_le_iff` | `UnknownHorizon/DefsGeneral.lean`, `UnknownHorizon/Defs.lean`, `UnknownHorizon/DefsPrices.lean`, `UnknownHorizon/General/Body.lean` |
| Theorem 1.2 | `UnknownHorizon.bodyPrice_ge_gamma`, `UnknownHorizon.K1_ellipsoid`, `UnknownHorizon.N1`, `UnknownHorizon.parallelogram_iff_inner`, `HorizonPrices.price_ell`, `HorizonPrices.omega_unique`, `HorizonPrices.price_ell_top`, `UnknownHorizon.price_sup_plane`, `UnknownHorizon.price_l1_plane`, `UnknownHorizon.lam_unique`, `UnknownHorizon.lam_one_bounds`, `UnknownHorizon.triangle_price`, `UnknownHorizon.expertPrice_two`, `UnknownHorizon.expertPrice_three`, `HorizonPrices.expertPrice_four_gt`, `HorizonPrices.expertPrice_four_lt_one`, `HorizonPrices.expertPrice_five_gt`, `HorizonPrices.expertPrice_le_sqrt_log`, `HorizonPrices.sqrt_log_le_expertPrice`, `HorizonPrices.expertPrice_tendsto` | `UnknownHorizon/General/Ellipsoid.lean`, `UnknownHorizon/Main.lean`, `UnknownHorizon/Upper/Hilbert.lean`, `HorizonPrices/Lp/Ell.lean`, `HorizonPrices/Lp/Omega.lean`, `HorizonPrices/Lp/Top.lean`, `UnknownHorizon/Sup/Planes.lean`, `UnknownHorizon/Sup/Lam.lean`, `UnknownHorizon/Triangle.lean`, `UnknownHorizon/Prices.lean`, `HorizonPrices/Experts/FourFive.lean`, `HorizonPrices/Upper/Four/Main.lean`, `HorizonPrices/Experts/Many.lean` |
| Theorem 1.3 | `UnknownHorizon.U1`, `UnknownHorizon.U1_energy`, `UnknownHorizon.hasDerivAt_h`, `UnknownHorizon.L1`, `UnknownHorizon.L1_randomized` | `UnknownHorizon/Upper/Inner.lean`, `UnknownHorizon/OneVar.lean`, `UnknownHorizon/Lower/Targets.lean` |
| Theorem 1.4 | `UnknownHorizon.bodyPrice_eq_martingaleConst_sup`, `UnknownHorizon.bodyPrice_bounds`, `UnknownHorizon.bodyPrice_eq_martingaleConst`, `UnknownHorizon.bodyPrice_attained`, `UnknownHorizon.bodyPrice_le_limsup`, `UnknownHorizon.bodyPrice_le_limsup_randomized`, `UnknownHorizon.price_eq_martingaleConst` | `UnknownHorizon/General/Martingale.lean` |
| Theorem 2.1 | `UnknownHorizon.treeBound_of_learner` | `UnknownHorizon/General/Learner.lean` |
| Theorem 2.2 | `UnknownHorizon.body_anytime` | `UnknownHorizon/General/Anytime.lean` |
| Lemma 2.3 | `UnknownHorizon.comparison`, `UnknownHorizon.le_of_exit` | `UnknownHorizon/Lower/Game.lean`, `UnknownHorizon/Sup/LowerPlane.lean` |
| Lemma 2.4 | `UnknownHorizon.exit_two` | `UnknownHorizon/General/Learner.lean` |
| Lemma 2.5 | `UnknownHorizon.le_treeValue`, `UnknownHorizon.homValue_le`, `UnknownHorizon.treeValue_lip`, `UnknownHorizon.treeValue_step`, `UnknownHorizon.treeValue_smul`, `UnknownHorizon.treeValue_anti`, `UnknownHorizon.treeValue_clock`, `UnknownHorizon.mean_treeValue_le` | `UnknownHorizon/General/Value.lean`, `UnknownHorizon/General/Average.lean` |
| Lemma 2.6 | `UnknownHorizon.touches_homValue` | `UnknownHorizon/General/Anytime.lean` |
| Lemma 2.7 | `UnknownHorizon.avg_le`, `UnknownHorizon.le_avg`, `UnknownHorizon.avg_anti`, `UnknownHorizon.avg_mono`, `UnknownHorizon.avg_step`, `UnknownHorizon.avg_sub_avg`, `UnknownHorizon.drop_nonneg`, `UnknownHorizon.drop_le`, `UnknownHorizon.drop_space`, `UnknownHorizon.avg_clock` | `UnknownHorizon/General/Average.lean` |
| Lemma 2.8 | `UnknownHorizon.avg_round`, `UnknownHorizon.touches_avg` | `UnknownHorizon/General/Average.lean`, `UnknownHorizon/General/Anytime.lean` |
| Proposition 2.9 | `UnknownHorizon.exists_extension'`, `UnknownHorizon.exists_limsup_of_noBound` | `UnknownHorizon/General/Limsup.lean` |
| Lemma 3.1 | `UnknownHorizon.gamma_unique`, `UnknownHorizon.kummerM_eq`, `UnknownHorizon.gamma_kummer`, `UnknownHorizon.gamma_bounds`, `UnknownHorizon.gamma_sq_lt`, `UnknownHorizon.expInt_sqrt_two_lt`, `UnknownHorizon.m_lt_one` | `UnknownHorizon/Gamma.lean`, `UnknownHorizon/Kummer.lean`, `UnknownHorizon/General/Ray.lean` |
| Lemma 3.2 | `UnknownHorizon.h_sub_mul_slope`, `UnknownHorizon.h_tangent`, `UnknownHorizon.h_le_taylor`, `UnknownHorizon.slope_nonneg`, `UnknownHorizon.slope_le_mul_k`, `UnknownHorizon.slope_le_one`, `UnknownHorizon.k_pos`, `UnknownHorizon.k_le_gamma`, `UnknownHorizon.slope_sub_le_log`, `UnknownHorizon.sub_gamma_le_h`, `UnknownHorizon.h_zero` | `UnknownHorizon/OneVar.lean` |
| Theorem 4.1 | `UnknownHorizon.bodyLower_le_price`, `UnknownHorizon.K1`, `UnknownHorizon.asymmetry_eq_zero_iff`, `UnknownHorizon.bodyDefect_eq_zero_iff`, `UnknownHorizon.body_equality_learner`, `UnknownHorizon.K1_ellipsoid` | `UnknownHorizon/General/BodyLower.lean`, `UnknownHorizon/General/BodyEq.lean`, `UnknownHorizon/General/Ellipsoid.lean` |
| Corollary 4.2 | `UnknownHorizon.N1`, `UnknownHorizon.defect_le_price`, `UnknownHorizon.parallelogram_iff_inner` | `UnknownHorizon/Main.lean`, `UnknownHorizon/Lower/Targets.lean`, `UnknownHorizon/Upper/Hilbert.lean` |
| Theorem 4.3 | `UnknownHorizon.bodyLower_le` | `UnknownHorizon/General/BodyLower.lean` |
| Lemma 4.4 | `UnknownHorizon.le_of_step` | `UnknownHorizon/General/Compare.lean` |
| Lemma 4.5 | `UnknownHorizon.ray_bound` | `UnknownHorizon/General/Ray.lean` |
| Proposition 4.6 | `UnknownHorizon.TreeBound.mean_le_div` | `UnknownHorizon/General/Ray.lean` |
| Lemma 4.7 | `UnknownHorizon.Gain.exists_linear` | `UnknownHorizon/General/Linear.lean` |
| Theorem 5.1 | `UnknownHorizon.smooth_upper`, `UnknownHorizon.smooth_achieves`, `UnknownHorizon.price_le_smooth` | `UnknownHorizon/Upper/Smooth.lean` |
| Theorem 5.2 | `UnknownHorizon.body_upper`, `UnknownHorizon.bodyPrice_le_ellipsoid` | `UnknownHorizon/General/BodyUpper.lean`, `UnknownHorizon/Prices.lean` |
| Proposition 5.3 | `UnknownHorizon.scalar_step` | `UnknownHorizon/Upper/Scalar.lean` |
| Corollary 5.4 | `UnknownHorizon.scalar_regret` | `UnknownHorizon/Upper/Scalar.lean` |
| Proposition 5.5 | `UnknownHorizon.norm_add_sq_le` | `UnknownHorizon/Upper/Smooth.lean` |
| Proposition 5.6 | `UnknownHorizon.body_equality_learner` | `UnknownHorizon/General/BodyEq.lean` |
| Lemma 5.7 | `UnknownHorizon.asymmetry_eq_zero_iff`, `UnknownHorizon.bodyDefect_eq_zero_iff` | `UnknownHorizon/General/BodyLower.lean` |
| Lemma 5.8 | `UnknownHorizon.parallelogram_iff_inner`, `UnknownHorizon.dual_parallelogram_le`, `UnknownHorizon.defect_le_dual` | `UnknownHorizon/Upper/Hilbert.lean`, `UnknownHorizon/Duality.lean`, `UnknownHorizon/Lower/Targets.lean` |
| Proposition 6.1 | `HorizonPrices.omega_unique`, `HorizonPrices.omega_one`, `HorizonPrices.omega_bounds`, `HorizonPrices.omega_sub_gamma` | `HorizonPrices/Lp/Omega.lean`, `HorizonPrices/Lp/Exponent.lean` |
| Theorem 6.2 | `HorizonPrices.smooth_q_upper`, `HorizonPrices.price_le_omega`, `HorizonPrices.omega_le_price` | `HorizonPrices/Lp/Smooth.lean`, `HorizonPrices/Lp/Cube.lean` |
| Lemma 6.3 | `HorizonPrices.hasDerivAt_phi`, `HorizonPrices.hasDerivAt_dphi`, `HorizonPrices.phi_zero`, `HorizonPrices.dphi_zero`, `HorizonPrices.ddphi_le_kap`, `HorizonPrices.dphi_le_kap`, `HorizonPrices.kap_mono`, `HorizonPrices.kap_pos`, `HorizonPrices.ddphi_nonneg`, `HorizonPrices.neg_sqrt_le_phi`, `HorizonPrices.omega_mem`, `HorizonPrices.omega_unique`, `HorizonPrices.psi_neg_iff`, `HorizonPrices.tangent_le_phi`, `HorizonPrices.dphi_omega_pos` | `HorizonPrices/Lp/Psi.lean`, `HorizonPrices/Lp/Omega.lean` |
| Lemma 6.4 | `HorizonPrices.small_step`, `HorizonPrices.norm_expand` | `HorizonPrices/Lp/Step.lean` |
| Lemma 6.5 | `HorizonPrices.strip` | `HorizonPrices/Lp/Strip.lean` |
| Proposition 6.6 | `HorizonPrices.any_step` | `HorizonPrices/Lp/Step.lean` |
| Theorem 6.7 | `HorizonPrices.treeBound_omega` | `HorizonPrices/Lp/Step.lean` |
| Lemma 6.8 | `HorizonPrices.dual_q` | `HorizonPrices/Lp/Smooth.lean` |
| Lemma 7.1 | `HorizonPrices.exists_cube_map`, `HorizonPrices.exists_line_step`, `HorizonPrices.exists_rad_step`, `HorizonPrices.mean_le_value`, `HorizonPrices.rtree_mean_nonpos` | `HorizonPrices/Lp/Cube.lean` |
| Lemma 7.2 | `HorizonPrices.le_radial`, `HorizonPrices.radial_line`, `HorizonPrices.radial_rad`, `HorizonPrices.radial_lip`, `HorizonPrices.mul_radial_le`, `HorizonPrices.radial_smul_le` | `HorizonPrices/Lp/Radial.lean` |
| Lemma 7.3 | `HorizonPrices.rad_slope`, `HorizonPrices.rad_bound`, `HorizonPrices.tendsto_mean2_sq` | `HorizonPrices/Lp/Radial.lean`, `HorizonPrices/Lp/TwoPoint.lean` |
| Theorem 7.4 | `HorizonPrices.omega_le_of_radial` | `HorizonPrices/Lp/Radial.lean` |
| Theorem 8.1 | `HorizonPrices.price_ell`, `HorizonPrices.price_ell_top` | `HorizonPrices/Lp/Ell.lean`, `HorizonPrices/Lp/Top.lean` |
| Theorem 8.2 | `HorizonPrices.ell_price_le_defect`, `HorizonPrices.defect_exponent_optimal` | `HorizonPrices/Lp/Exponent.lean` |
| Lemma 8.3 | `HorizonPrices.two_point`, `HorizonPrices.holder_two`, `HorizonPrices.ell_C` | `HorizonPrices/Lp/Ell.lean` |
| Lemma 8.4 | `HorizonPrices.ell_dual_isometry` | `HorizonPrices/Lp/Ell.lean` |
| Proposition 8.5 | `HorizonPrices.price_ellFin_lt_top`, `HorizonPrices.price_ellFin_mono`, `HorizonPrices.price_ellFin_tendsto` | `HorizonPrices/Lp/Finite.lean` |
| Theorem 8.6 | `HorizonPrices.ell_known_upper`, `HorizonPrices.ell_known_lower`, `HorizonPrices.knownPrice_ell` | `HorizonPrices/Lp/Known.lean` |
| Lemma 8.7 | `HorizonPrices.add_sq_le_mean2`, `HorizonPrices.mean2_low` | `HorizonPrices/Lp/Known.lean` |
| Proposition 8.8 | `HorizonPrices.knownPrice_ell_top` | `HorizonPrices/Lp/FiniteKnown.lean` |
| Lemma 8.9 | `HorizonPrices.le_ell_defect`, `HorizonPrices.ell_defect_le` | `HorizonPrices/Lp/Exponent.lean` |
| Theorem 9.1 | `UnknownHorizon.experts_limsup`, `HorizonPrices.experts_limsup_gain`, `HorizonPrices.expertPrice_gain`, `UnknownHorizon.experts_upper`, `UnknownHorizon.expertBeta_unique`, `UnknownHorizon.expertBeta_two`, `UnknownHorizon.expertBeta_le`, `UnknownHorizon.expertPrice_bounds`, `UnknownHorizon.expertPrice_two`, `UnknownHorizon.expertPrice_three`, `HorizonPrices.expertPrice_eq_iff`, `HorizonPrices.expertPrice_lt_beta`, `HorizonPrices.expertPrice_eq_beta_iff` | `UnknownHorizon/General/Simplex.lean`, `HorizonPrices/Experts/Main.lean`, `UnknownHorizon/General/ExpertsUpper.lean`, `UnknownHorizon/Prices.lean`, `HorizonPrices/Upper/Beta.lean` |
| Theorem 9.2 | `UnknownHorizon.three_experts_lower`, `UnknownHorizon.three_experts_upper`, `UnknownHorizon.expertPrice_three` | `UnknownHorizon/General/Simplex.lean`, `UnknownHorizon/Prices.lean` |
| Theorem 9.3 | `UnknownHorizon.experts_upper_beta` | `UnknownHorizon/General/ExpertsUpper.lean` |
| Lemma 9.4 | `UnknownHorizon.pot_le_step` | `UnknownHorizon/Sup/OneCoord.lean` |
| Lemma 9.5 | `UnknownHorizon.neg_sub_le_thetaE` | `UnknownHorizon/General/ExpertsUpper.lean` |
| Theorem 10.1 | `UnknownHorizon.price_sup_plane`, `UnknownHorizon.price_l1_plane`, `UnknownHorizon.lam_unique`, `UnknownHorizon.lam_one_bounds` | `UnknownHorizon/Sup/Planes.lean`, `UnknownHorizon/Sup/Lam.lean` |
| Theorem 10.2 | `UnknownHorizon.l1_upper`, `UnknownHorizon.price_l1_le`, `UnknownHorizon.norm_eq_coord` | `UnknownHorizon/Sup/UpperL1.lean` |
| Proposition 10.3 | `UnknownHorizon.lam_one_le_price`, `UnknownHorizon.lam_one_le_limsup` | `UnknownHorizon/Sup/LowerPlane.lean`, `UnknownHorizon/Sup/Lattice.lean` |
| Lemma 10.4 | `UnknownHorizon.pot_step_margin`, `UnknownHorizon.log_pot_step` | `UnknownHorizon/Sup/LowerPlane.lean` |
| Lemma 11.1 | `HorizonPrices.homValue_convex`, `HorizonPrices.homValue_map_le`, `HorizonPrices.value_perm_le`, `HorizonPrices.value_le_of_const`, `HorizonPrices.value_zero_le`, `HorizonPrices.value_two_ge` | `HorizonPrices/Experts/Value.lean`, `HorizonPrices/Experts/Simplex.lean` |
| Lemma 11.2 | `HorizonPrices.slope_nonpos`, `HorizonPrices.chord_nonpos`, `HorizonPrices.le_neg_value` | `HorizonPrices/Experts/Value.lean` |
| Proposition 11.3 | `HorizonPrices.not_treeBound`, `HorizonPrices.leaf_ge` | `HorizonPrices/Experts/Strict.lean` |
| Theorem 12.1 | `HorizonPrices.experts_upper_of_potential`, `HorizonPrices.expertPrice_le_of_potential` | `HorizonPrices/Upper/Potential.lean` |
| Theorem 12.2 | `HorizonPrices.exists_polyPotential`, `HorizonPrices.expertPrice_eq_iInf_polyPotential` | `HorizonPrices/Upper/Poly/Main.lean` |
| Lemma 12.3 | `HorizonPrices.step_potential`, `HorizonPrices.taylor_le` | `HorizonPrices/Upper/Step.lean` |
| Lemma 12.4 | `HorizonPrices.exists_learner`, `HorizonPrices.sum_weight`, `HorizonPrices.sum_weight_one`, `HorizonPrices.avg_coord`, `HorizonPrices.avg_mono` | `HorizonPrices/Upper/Average.lean` |
| Lemma 12.5 | `HorizonPrices.room_pots`, `HorizonPrices.pots_contact` | `HorizonPrices/Upper/Beta.lean` |
| Lemma 12.6 | `HorizonPrices.leader_lt`, `HorizonPrices.m_le_ratio`, `HorizonPrices.lt_exp_half` | `HorizonPrices/Upper/Leader.lean` |
| Theorem 13.1 | `HorizonPrices.expertPrice_four_gt`, `HorizonPrices.expertPrice_four_lt_one`, `HorizonPrices.expertPrice_five_gt` | `HorizonPrices/Experts/FourFive.lean`, `HorizonPrices/Upper/Four/Main.lean` |
| Lemma 13.2 | `HorizonPrices.Flow.excess_nonneg`, `HorizonPrices.Flow.excessR_step`, `HorizonPrices.Flow.excess_move`, `HorizonPrices.Flow.excess_double`, `HorizonPrices.Flow.excessR_const`, `HorizonPrices.Flow.excessR_perm` | `HorizonPrices/Experts/Flow/Excess.lean` |
| Definition 13.3 | `HorizonPrices.Flow.Cert`, `HorizonPrices.Flow.Cert.check`, `HorizonPrices.Flow.runs`, `HorizonPrices.Flow.step`, `HorizonPrices.Flow.back` | `HorizonPrices/Experts/Flow/Check.lean` |
| Theorem 13.4 | `HorizonPrices.le_expertPrice_of_check`, `HorizonPrices.Flow.bound_of_check`, `HorizonPrices.Flow.runs_spec`, `HorizonPrices.Flow.back_spec` | `HorizonPrices/Experts/FourFive.lean`, `HorizonPrices/Experts/Flow/Sound.lean` |
| Lemma 13.5 | `HorizonPrices.Flow.extract`, `HorizonPrices.Flow.val_mod` | `HorizonPrices/Experts/Flow/Pack.lean` |
| Lemma 14.1 | `HorizonPrices.Four.good_cut`, `HorizonPrices.Four.good_of_pieces` | `HorizonPrices/Upper/Four/Cone.lean` |
| Lemma 14.2 | `HorizonPrices.Four.coeff_nonneg`, `HorizonPrices.Four.leaf_spec` | `HorizonPrices/Upper/Four/Leaf.lean` |
| Theorem 15.1 | `HorizonPrices.expertPrice_le_sqrt_log`, `HorizonPrices.sqrt_log_le_expertPrice`, `HorizonPrices.expertPrice_tendsto` | `HorizonPrices/Experts/Many.lean` |
| Lemma 15.2 | `HorizonPrices.exp_le_m` | `HorizonPrices/Experts/Many.lean` |
| Lemma 15.3 | `HorizonPrices.exists_signs`, `HorizonPrices.exists_tree` | `HorizonPrices/Experts/ManyTree.lean` |
| Lemma 15.4 | `HorizonPrices.choose_div_ge` | `HorizonPrices/Experts/ManyTree.lean` |
| Proposition 15.5 | `HorizonPrices.tree_le_expertPrice` | `HorizonPrices/Experts/ManyTree.lean` |
