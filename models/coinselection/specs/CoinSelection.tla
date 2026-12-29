---- MODULE CoinSelection ----
EXTENDS CoinSelectionCore, TLC

CONSTANTS
  Mode,
  Mut

VARIABLES
  phase,
  scId,
  algo,
  sc,
  res,
  optOk,
  perm,
  addMode

vars == <<phase, scId, algo, sc, res, optOk, perm, addMode>>

Phases == {"INIT", "BUILT", "EVALED"}

MkC(id, val, ibytes, depth, fromMe, bump, anc, clust) ==
  [id |-> id, val |-> val, ibytes |-> ibytes, depth |-> depth,
   fromMe |-> fromMe, bump |-> bump, anc |-> anc, clust |-> clust]

C1(id, val, ibytes) == MkC(id, val, ibytes, 6, TRUE, 0, 0, 0)
CB(id, val, ibytes, bump) == MkC(id, val, ibytes, 0, TRUE, bump, 1, 1)

DefaultParams(effRate, ltRate, discRate, chgOutSz, chgSpendSz, noInSz, sffo) ==
  LET chgFee == GetFee(effRate, chgOutSz)
      chgSpendFee == GetFee(discRate, chgSpendSz)
      coc == chgSpendFee + chgFee
      mvc == chgSpendFee + 1
      notInFee == IF sffo THEN 0 ELSE GetFee(effRate, noInSz)
  IN [effRate |-> effRate, ltRate |-> ltRate, discRate |-> discRate,
      chgFee |-> chgFee, coc |-> coc, mvc |-> mvc, notInFee |-> notInFee, sffo |-> sffo]

MkBnB(id, rawGroups, effRate, ltRate, discRate, payment, noInSz, chgOutSz, chgSpendSz, maxW) ==
  LET p == DefaultParams(effRate, ltRate, discRate, chgOutSz, chgSpendSz, noInSz, FALSE)
  IN [id |-> id, algo |-> "bnb", rawGroups |-> rawGroups,
      effRate |-> effRate, ltRate |-> ltRate, sffo |-> FALSE,
      target |-> payment + p.notInFee, coc |-> p.coc, chgFee |-> p.chgFee,
      mvc |-> p.mvc, changeTarget |-> 0, maxW |-> maxW, discount |-> 0]

MkBnBCoc(id, rawGroups, effRate, ltRate, target, coc, chgFee, mvc, maxW) ==
  [id |-> id, algo |-> "bnb", rawGroups |-> rawGroups,
   effRate |-> effRate, ltRate |-> ltRate, sffo |-> FALSE,
   target |-> target, coc |-> coc, chgFee |-> chgFee,
   mvc |-> mvc, changeTarget |-> 0, maxW |-> maxW, discount |-> 0]

MkCG(id, rawGroups, effRate, ltRate, target, changeTarget, chgFee, coc, mvc, maxW) ==
  [id |-> id, algo |-> "cg", rawGroups |-> rawGroups,
   effRate |-> effRate, ltRate |-> ltRate, sffo |-> FALSE,
   target |-> target, coc |-> coc, chgFee |-> chgFee,
   mvc |-> mvc, changeTarget |-> changeTarget, maxW |-> maxW, discount |-> 0]

MkSRD(id, rawGroups, effRate, ltRate, target, chgFee, coc, mvc, maxW) ==
  [id |-> id, algo |-> "srd", rawGroups |-> rawGroups,
   effRate |-> effRate, ltRate |-> ltRate, sffo |-> FALSE,
   target |-> target, coc |-> coc, chgFee |-> chgFee,
   mvc |-> mvc, changeTarget |-> CHANGE_LOWER + chgFee, maxW |-> maxW, discount |-> 0]

MkKS(id, rawGroups, effRate, ltRate, sffo, target, changeTarget, chgFee, coc, mvc, maxW) ==
  [id |-> id, algo |-> "knapsack", rawGroups |-> rawGroups,
   effRate |-> effRate, ltRate |-> ltRate, sffo |-> sffo,
   target |-> target, coc |-> coc, chgFee |-> chgFee,
   mvc |-> mvc, changeTarget |-> changeTarget, maxW |-> maxW, discount |-> 0]

BnBHighFeeScenarios == {
  MkBnB("bnb_hf_exact_single",
        << <<C1(1, 10204, 68)>>, <<C1(2, 5204, 68)>> >>,
        3000, 1000, 1000, 10000, 0, 31, 68, 4000),
  MkBnB("bnb_hf_exact_pair",
        << <<C1(1, 7204, 68)>>, <<C1(2, 6204, 68)>>, <<C1(3, 4204, 68)>>, <<C1(4, 3204, 68)>> >>,
        3000, 1000, 1000, 10000, 0, 31, 68, 4000),
  MkBnBCoc("bnb_hf_window_upper",
        << <<C1(1, 10304, 68)>>, <<C1(2, 5204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnBCoc("bnb_hf_window_overshoot",
        << <<C1(1, 10305, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnBCoc("bnb_hf_waste_prefers_fewer",
        << <<C1(1, 10254, 68)>>, <<C1(2, 6204, 68)>>, <<C1(3, 4204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnBCoc("bnb_hf_waste_prefers_less_excess",
        << <<C1(1, 10354, 68)>>, <<C1(2, 6204, 68)>>, <<C1(3, 4204, 68)>> >>,
        3000, 1000, 10000, 200, 50, 151, 4000),
  MkBnBCoc("bnb_hf_waste_tie",
        << <<C1(1, 10340, 68)>>, <<C1(2, 6204, 68)>>, <<C1(3, 4204, 68)>> >>,
        3000, 1000, 10000, 200, 50, 151, 4000),
  MkBnBCoc("bnb_hf_clones_diff_waste",
        << <<C1(1, 6444, 148)>>, <<C1(2, 6204, 68)>>, <<C1(3, 4204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnBCoc("bnb_hf_clones_same",
        << <<C1(1, 5204, 68)>>, <<C1(2, 5204, 68)>>, <<C1(3, 5204, 68)>>, <<C1(4, 3204, 68)>> >>,
        3000, 1000, 8000, 50, 20, 31, 4000),
  MkBnBCoc("bnb_hf_weight_bound_pass",
        << <<C1(1, 10444, 148)>>, <<C1(2, 6204, 68)>>, <<C1(3, 4204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 560),
  MkBnBCoc("bnb_hf_weight_bound_fail",
        << <<C1(1, 6444, 148)>>, <<C1(2, 4444, 148)>> >>,
        3000, 1000, 10000, 100, 50, 51, 800),
  MkBnBCoc("bnb_hf_insuff_funds",
        << <<C1(1, 4204, 68)>>, <<C1(2, 3204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnB("bnb_hf_not_input_fees",
        << <<C1(1, 10336, 68)>>, <<C1(2, 5204, 68)>> >>,
        3000, 1000, 1000, 10000, 44, 31, 68, 4000),
  MkBnBCoc("bnb_hf_neg_eff_filtered",
        << <<C1(1, 100, 68)>>, <<C1(2, 10204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnBCoc("bnb_hf_multi_output_group",
        << <<C1(1, 6204, 68), C1(2, 4204, 68)>>, <<C1(3, 5204, 68)>> >>,
        3000, 1000, 10000, 100, 50, 51, 4000),
  MkBnBCoc("bnb_hf_prune_active",
        << <<C1(1, 10204, 68)>>, <<C1(2, 4204, 68)>>, <<C1(3, 3204, 68)>>, <<C1(4, 2204, 68)>>, <<C1(5, 1204, 68)>> >>,
        5000, 1000, 10000, 100, 50, 51, 4000)
}

BnBLowFeeScenarios == {
  MkBnBCoc("bnb_lf_no_high_prune",
        << <<C1(1, 6148, 148)>>, <<C1(2, 5068, 68)>>, <<C1(3, 4148, 148)>>, <<C1(4, 3148, 148)>>, <<C1(5, 2148, 148)>> >>,
        1000, 3000, 10000, 50, 20, 31, 4000),
  MkBnBCoc("bnb_lf_consolidate",
        << <<C1(1, 10068, 68)>>, <<C1(2, 6068, 68)>>, <<C1(3, 4068, 68)>> >>,
        1000, 3000, 10000, 50, 20, 31, 4000),
  MkBnBCoc("bnb_lf_consolidate_3",
        << <<C1(1, 10068, 68)>>, <<C1(2, 5068, 68)>>, <<C1(3, 3068, 68)>>, <<C1(4, 2068, 68)>> >>,
        1000, 3000, 10000, 50, 20, 31, 4000),
  MkBnBCoc("bnb_lf_weight_cap_limits_consol",
        << <<C1(1, 10068, 68)>>, <<C1(2, 6068, 68)>>, <<C1(3, 4068, 68)>> >>,
        1000, 3000, 10000, 50, 20, 31, 400),
  MkBnBCoc("bnb_lf_excess_vs_consol",
        << <<C1(1, 10068, 68)>>, <<C1(2, 6068, 68)>>, <<C1(3, 4118, 68)>> >>,
        1000, 3000, 10000, 60, 20, 41, 4000),
  MkBnBCoc("bnb_eq_feerate",
        << <<C1(1, 10136, 68)>>, <<C1(2, 6136, 68)>>, <<C1(3, 4136, 68)>> >>,
        2000, 2000, 10000, 50, 20, 31, 4000),
  MkBnBCoc("bnb_zero_feerate",
        << <<C1(1, 5000, 68)>>, <<C1(2, 3000, 68)>>, <<C1(3, 2000, 68)>> >>,
        0, 0, 10000, 50, 0, 51, 4000)
}

BnBQuirkCloneWeight ==
  MkBnBCoc("bnb_q_clone_weight",
        << <<C1(1, 1200, 200)>>, <<C1(2, 1068, 68)>> >>,
        1000, 10000, 1000, 100, 31, 70, 500)

BnBQuirkBumpPrune ==
  MkBnBCoc("bnb_q_bump_prune",
        << <<CB(1, 1768, 68, 700)>>, <<CB(2, 1368, 68, 700)>>, <<C1(3, 468, 68)>>, <<C1(4, 268, 68)>> >>,
        1000, 10000, 1200, 0, 31, 1, 4000)

BnBQuirkLowFeeSuperset ==
  MkBnBCoc("bnb_q_lowfee_superset",
        << <<C1(1, 1068, 68)>>, <<C1(2, 348, 148)>> >>,
        1000, 10000, 1000, 300, 31, 270, 4000)

BnBQuirkScenarios == {
  BnBQuirkCloneWeight,
  BnBQuirkBumpPrune,
  BnBQuirkLowFeeSuperset
}

CoinGrinderScenarios == {
  MkCG("cg_insuff_funds",
       << <<C1(1, 5340, 68)>>, <<C1(2, 4340, 68)>> >>,
       5000, 1000, 9000, 1000, 170, 238, 69, 4000),
  MkCG("cg_max_weight_exceeded",
       << <<C1(1, 6740, 148)>>, <<C1(2, 5740, 148)>> >>,
       5000, 1000, 9000, 1000, 170, 238, 69, 800),
  MkCG("cg_two_light_beat_one_heavy",
       << <<C1(1, 20740, 148)>>, <<C1(2, 10340, 68)>>, <<C1(3, 10340, 68)>> >>,
       5000, 1000, 18000, 1000, 170, 238, 69, 4000),
  MkCG("cg_mixed_weights",
       << <<C1(1, 15000, 350)>>, <<C1(2, 14000, 250)>>, <<C1(3, 13000, 150)>>, <<C1(4, 7000, 150)>>, <<C1(5, 4000, 150)>> >>,
       5000, 1000, 25000, 1000, 170, 238, 69, 4000),
  MkCG("cg_clones_diff_weight",
       << <<C1(1, 10740, 148)>>, <<C1(2, 10340, 68)>>, <<C1(3, 10740, 148)>>, <<C1(4, 5340, 68)>> >>,
       5000, 1000, 13000, 1000, 170, 238, 69, 4000),
  MkCG("cg_tiebreak_lower_amount",
       << <<C1(1, 12340, 68)>>, <<C1(2, 10340, 68)>>, <<C1(3, 9340, 68)>> >>,
       5000, 1000, 8000, 1000, 170, 238, 69, 4000),
  MkCG("cg_exact_max_weight",
       << <<C1(1, 10340, 68)>>, <<C1(2, 10340, 68)>> >>,
       5000, 1000, 18000, 1000, 170, 238, 69, 544),
  MkCG("cg_cut_vs_shift",
       << <<C1(1, 12000, 200)>>, <<C1(2, 9250, 50)>>, <<C1(3, 8250, 50)>>, <<C1(4, 7250, 50)>> >>,
       5000, 1000, 20000, 1000, 170, 238, 69, 700),
  MkCG("cg_tail_bound_tie",
       << <<C1(1, 10340, 68)>>, <<C1(2, 9340, 68)>>, <<C1(3, 8340, 68)>>, <<C1(4, 4340, 68)>>, <<C1(5, 3340, 68)>> >>,
       5000, 1000, 10000, 1000, 170, 238, 69, 4000),
  MkCG("cg_change_target_needed",
       << <<C1(1, 10340, 68)>>, <<C1(2, 2340, 68)>> >>,
       5000, 1000, 10000, 1000, 170, 238, 69, 4000),
  MkCG("cg_neg_eff_filtered",
       << <<C1(1, 200, 68)>>, <<C1(2, 12340, 68)>> >>,
       5000, 1000, 10000, 1000, 170, 238, 69, 4000),
  MkCG("cg_multi_output_group",
       << <<C1(1, 6340, 68), C1(2, 6340, 68)>>, <<C1(3, 12740, 148)>> >>,
       5000, 1000, 10000, 1000, 170, 238, 69, 4000)
}

SRDScenarios == {
  MkSRD("srd_below_change_lower",
        << <<C1(1, 20204, 68)>> >>,
        3000, 1000, 10000, 100, 168, 69, 4000),
  MkSRD("srd_below_change_fee",
        << <<C1(1, 60254, 68)>> >>,
        3000, 1000, 10000, 100, 168, 69, 4000),
  MkSRD("srd_exact_threshold",
        << <<C1(1, 60304, 68)>> >>,
        3000, 1000, 10000, 100, 168, 69, 4000),
  MkSRD("srd_evict_smallest",
        << <<C1(1, 50204, 68)>>, <<C1(2, 30204, 68)>>, <<C1(3, 10204, 68)>> >>,
        3000, 1000, 20000, 100, 168, 69, 550),
  MkSRD("srd_evict_tie_heaviest",
        << <<C1(1, 40444, 148)>>, <<C1(2, 40204, 68)>>, <<C1(3, 45204, 68)>> >>,
        3000, 1000, 30000, 100, 168, 69, 600),
  MkSRD("srd_max_weight_fail",
        << <<C1(1, 40444, 148)>>, <<C1(2, 40444, 148)>> >>,
        3000, 1000, 10000, 100, 168, 69, 800),
  MkSRD("srd_insuff_funds",
        << <<C1(1, 20204, 68)>>, <<C1(2, 20204, 68)>> >>,
        3000, 1000, 10000, 100, 168, 69, 4000),
  MkSRD("srd_neg_eff_filtered",
        << <<C1(1, 70204, 68)>>, <<C1(2, 100, 68)>> >>,
        3000, 1000, 10000, 100, 168, 69, 4000)
}

KnapsackScenarios == {
  MkKS("ks_exact_single",
       << <<C1(1, 10204, 68)>>, <<C1(2, 5204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_exact_single_too_heavy",
       << <<C1(1, 10444, 148)>>, <<C1(2, 16204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 400),
  MkKS("ks_total_lower_exact_ok",
       << <<C1(1, 6204, 68)>>, <<C1(2, 4204, 68)>>, <<C1(3, 20204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_total_lower_exact_heavy_err",
       << <<C1(1, 6444, 148)>>, <<C1(2, 4444, 148)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 800),
  MkKS("ks_total_lower_exact_heavy_ll",
       << <<C1(1, 6444, 148)>>, <<C1(2, 4444, 148)>>, <<C1(3, 20204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 800),
  MkKS("ks_lower_lt_target_ll",
       << <<C1(1, 4204, 68)>>, <<C1(2, 3204, 68)>>, <<C1(3, 18204, 68)>>, <<C1(4, 25204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_lower_lt_target_insuff",
       << <<C1(1, 4204, 68)>>, <<C1(2, 3204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_approx_exact_subset",
       << <<C1(1, 7204, 68)>>, <<C1(2, 5204, 68)>>, <<C1(3, 3204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_approx_with_change",
       << <<C1(1, 9204, 68)>>, <<C1(2, 7204, 68)>>, <<C1(3, 6204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_approx_ll_closer",
       << <<C1(1, 9204, 68)>>, <<C1(2, 8204, 68)>>, <<C1(3, 16204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_sffo_mode",
       << <<C1(1, 6000, 68)>>, <<C1(2, 4000, 68)>> >>,
       3000, 1000, TRUE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_mixed_neg_eff",
       << <<C1(1, 10204, 68)>>, <<C1(2, 100, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_mixed_neg_eff_approx",
       << <<C1(1, 6204, 68)>>, <<C1(2, 5204, 68)>>, <<C1(3, 100, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_mixed_neg_eff_total_lower",
       << <<C1(1, 6204, 68)>>, <<C1(2, 4308, 68)>>, <<C1(3, 100, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_mixed_neg_eff_lt_target",
       << <<C1(1, 6204, 68)>>, <<C1(2, 4254, 68)>>, <<C1(3, 100, 68)>>, <<C1(4, 16204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_bump_exact",
       << <<CB(1, 10904, 68, 700)>>, <<C1(2, 6204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_exact_tie_weight",
       << <<C1(1, 10204, 68)>>, <<C1(2, 10444, 148)>>, <<C1(3, 3204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_larger_tie_weight",
       << <<C1(1, 20204, 68)>>, <<C1(2, 20444, 148)>>, <<C1(3, 4204, 68)>> >>,
       3000, 1000, FALSE, 10000, 5000, 100, 168, 69, 4000),
  MkKS("ks_approx_heavy_subset",
       << <<C1(1, 6444, 148)>>, <<C1(2, 4944, 148)>>, <<C1(3, 5204, 68)>>, <<C1(4, 5704, 68)>> >>,
       3000, 1000, FALSE, 10000, 15000, 100, 168, 69, 800)
}

GroupWasteScenarios == {
  [id |-> "gw_change_high_fee", algo |-> "waste",
   rawGroups |-> << <<C1(1, 10204, 68)>>, <<C1(2, 5204, 68)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_change_low_fee_neg_waste", algo |-> "waste",
   rawGroups |-> << <<C1(1, 10068, 68)>>, <<C1(2, 5068, 68)>> >>,
   effRate |-> 1000, ltRate |-> 5000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_nochange_excess", algo |-> "waste",
   rawGroups |-> << <<C1(1, 10304, 68)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_change_boundary_exact", algo |-> "waste",
   rawGroups |-> << <<C1(1, 10439, 68)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_change_boundary_below", algo |-> "waste",
   rawGroups |-> << <<C1(1, 10438, 68)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_bump_discount_with_change", algo |-> "waste",
   rawGroups |-> << <<CB(1, 10224, 68, 20)>>, <<CB(2, 5244, 68, 40)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 30],
  [id |-> "gw_bump_discount_nochange", algo |-> "waste",
   rawGroups |-> << <<CB(1, 5224, 68, 20)>>, <<CB(2, 5284, 68, 40)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 30],
  [id |-> "gw_sffo_with_change", algo |-> "waste",
   rawGroups |-> << <<C1(1, 10500, 68)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> TRUE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_unknown_input_bytes", algo |-> "waste",
   rawGroups |-> << <<MkC(1, 10500, -1, 6, TRUE, 0, 0, 0)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0],
  [id |-> "gw_elig_and_merge", algo |-> "meta",
   rawGroups |-> << <<MkC(1, 5204, 68, 1, TRUE, 0, 1, 2), MkC(2, 3204, 68, 6, FALSE, 0, 2, 1)>>,
                    <<MkC(3, 6204, 68, 2, TRUE, 0, 1, 3)>> >>,
   effRate |-> 3000, ltRate |-> 1000, sffo |-> FALSE,
   target |-> 10000, coc |-> 125, chgFee |-> 35, mvc |-> 200,
   changeTarget |-> 0, maxW |-> 4000, discount |-> 0]
}

CombCoin(k, id) ==
  IF k = 1 THEN MkC(id, 100, 68, 6, TRUE, 0, 0, 0)
  ELSE IF k = 2 THEN MkC(id, 1500, 68, 6, TRUE, 0, 0, 0)
  ELSE IF k = 3 THEN MkC(id, 1500, 148, 6, TRUE, 0, 0, 0)
  ELSE IF k = 4 THEN MkC(id, 3000, 68, 6, TRUE, 0, 0, 0)
  ELSE IF k = 5 THEN MkC(id, 3000, 68, 0, TRUE, 500, 1, 1)
  ELSE MkC(id, 5000, 148, 6, TRUE, 0, 0, 0)

CombPools2 ==
  UNION { { << <<CombCoin(a, 1)>>, <<CombCoin(b, 2)>> >> : b \in a..6 } : a \in 1..6 }

CombPools3 ==
  UNION { UNION { { << <<CombCoin(a, 1)>>, <<CombCoin(b, 2)>>, <<CombCoin(c, 3)>> >> : c \in b..5 }
                  : b \in a..5 }
          : a \in 1..5 }

CombPools == CombPools2 \cup CombPools3

CombSRDCoin(k, id) ==
  IF k = 1 THEN MkC(id, 25204, 68, 6, TRUE, 0, 0, 0)
  ELSE IF k = 2 THEN MkC(id, 35444, 148, 6, TRUE, 0, 0, 0)
  ELSE IF k = 3 THEN MkC(id, 40204, 68, 6, TRUE, 0, 0, 0)
  ELSE MkC(id, 65204, 68, 6, TRUE, 0, 0, 0)

CombSRDPools ==
  (UNION { { << <<CombSRDCoin(a, 1)>>, <<CombSRDCoin(b, 2)>> >> : b \in a..4 } : a \in 1..4 }) \cup
  (UNION { UNION { { << <<CombSRDCoin(a, 1)>>, <<CombSRDCoin(b, 2)>>, <<CombSRDCoin(c, 3)>> >> : c \in b..4 }
                   : b \in a..4 }
           : a \in 1..4 })

CombBnBScenarios ==
  { MkBnBCoc("comb_bnb", p, r[1], r[2], 2500, 400, 50, 351, mw) :
      p \in CombPools, r \in { <<3000, 1000>>, <<1000, 3000>> }, mw \in {600, 2000} }

CombCGScenarios ==
  { MkCG("comb_cg", p, 3000, 1000, 2000, 1000, 50, 150, 101, mw) :
      p \in CombPools, mw \in {600, 2000} }

CombSRDScenarios ==
  { MkSRD("comb_srd", p, 3000, 1000, 15000, 100, 168, 69, mw) :
      p \in CombSRDPools, mw \in {600, 1200} }

CombKSScenarios ==
  { MkKS("comb_ks", p, 3000, 1000, FALSE, 2500, 1500, 50, 150, 101, mw) :
      p \in CombPools, mw \in {600, 2000} }

Scenarios ==
  IF Mode = "bnb_high_fee" THEN BnBHighFeeScenarios
  ELSE IF Mode = "bnb_low_fee" THEN BnBLowFeeScenarios
  ELSE IF Mode = "bnb_quirks" THEN BnBQuirkScenarios
  ELSE IF Mode = "bnb_q_clone_weight" THEN { BnBQuirkCloneWeight }
  ELSE IF Mode = "bnb_q_bump_prune" THEN { BnBQuirkBumpPrune }
  ELSE IF Mode = "bnb_q_lowfee_superset" THEN { BnBQuirkLowFeeSuperset }
  ELSE IF Mode = "coingrinder" THEN CoinGrinderScenarios
  ELSE IF Mode = "srd" THEN SRDScenarios
  ELSE IF Mode = "knapsack" THEN KnapsackScenarios
  ELSE IF Mode = "groups_waste" THEN GroupWasteScenarios
  ELSE IF Mode = "comb_bnb" THEN CombBnBScenarios
  ELSE IF Mode = "comb_cg" THEN CombCGScenarios
  ELSE IF Mode = "comb_srd_ks" THEN CombSRDScenarios \cup CombKSScenarios
  ELSE BnBHighFeeScenarios \cup BnBLowFeeScenarios \cup BnBQuirkScenarios \cup
       CoinGrinderScenarios \cup SRDScenarios \cup KnapsackScenarios \cup GroupWasteScenarios

RECURSIVE PermsOfSet(_)
PermsOfSet(S) ==
  IF S = {} THEN { <<>> }
  ELSE UNION { { <<x>> \o p : p \in PermsOfSet(S \ {x}) } : x \in S }

PermsOf(n) ==
  IF Assert(n <= 4, "PermsOf only supports n <= 4") THEN PermsOfSet(1..n) ELSE {}

EmptyRes ==
  [ok |-> FALSE, errMaxW |-> FALSE, selAmt |-> 0, selVal |-> 0, selEff |-> 0,
   sumFee |-> 0, sumLtFee |-> 0, sumBump |-> 0,
   weight |-> 0, nInputs |-> 0, change |-> 0, waste |-> 0, algoWaste |-> 0,
   tries |-> 0, completed |-> TRUE, negSelected |-> FALSE,
   elig0 |-> FALSE, elig1 |-> FALSE, ordLt |-> FALSE, ordEqMore |-> FALSE,
   mergedTarget |-> 0, mergedAlgo |-> "none", clearedW |-> 0, clearedN |-> 0,
   typesCount |-> 0, ctSmallLo |-> 0, ctSmallHi |-> 0,
   ctMidLo |-> 0, ctMidHi |-> 0, ctCapLo |-> 0, ctCapHi |-> 0, totalBump |-> 0]

Init ==
  /\ phase = "INIT"
  /\ scId = "none"
  /\ algo = "none"
  /\ sc = [id |-> "none", algo |-> "none", rawGroups |-> <<>>,
           effRate |-> 0, ltRate |-> 0, sffo |-> FALSE,
           target |-> 0, coc |-> 0, chgFee |-> 0, mvc |-> 0,
           changeTarget |-> 0, maxW |-> 0, discount |-> 0]
  /\ res = EmptyRes
  /\ optOk = TRUE
  /\ perm = <<>>
  /\ addMode = "group"

PickScenario(s, p, m) ==
  /\ phase = "INIT"
  /\ phase' = "BUILT"
  /\ scId' = s.id
  /\ algo' = s.algo
  /\ sc' = s
  /\ perm' = p
  /\ addMode' = m
  /\ res' = EmptyRes
  /\ optOk' = TRUE

EvalBnB(s) ==
  LET rawPool == BuildPool(s.rawGroups, s.effRate, s.ltRate, s.sffo)
      posPool == FilterPositive(rawPool, Mut)
      r == SelectCoinsBnB(posPool, s.target, s.coc, s.maxW, Mut)
      p == r.pool
      sAmt == IF r.ok THEN SumIdxField(p, r.sel, 1, "selAmt") ELSE 0
      sVal == IF r.ok THEN SumIdxField(p, r.sel, 1, "val") ELSE 0
      sEff == IF r.ok THEN SumIdxField(p, r.sel, 1, "effVal") ELSE 0
      sW == IF r.ok THEN SumIdxField(p, r.sel, 1, "weight") ELSE 0
      sFee == IF r.ok THEN SumIdxField(p, r.sel, 1, "fee") ELSE 0
      sLt == IF r.ok THEN SumIdxField(p, r.sel, 1, "ltFee") ELSE 0
      sIn == IF r.ok THEN SumIdxField(p, r.sel, 1, "nInputs") ELSE 0
      sBump == IF r.ok THEN SumIdxField(p, r.sel, 1, "bump") ELSE 0
      chg == IF r.ok THEN SelGetChange(sVal, sEff, s.target, ~s.sffo, s.discount, s.mvc, s.chgFee, Mut) ELSE 0
      rw == IF r.ok THEN SelRecalculateWaste(sVal, sEff, sFee, sLt, s.target, ~s.sffo, s.discount, s.mvc, s.coc, s.chgFee, Mut) ELSE 0
      negSel == r.ok /\ (\E i \in 1..Len(r.sel) : p[r.sel[i]].selAmt <= 0)
      feas == BnBFeasibleSubsets(p, s.target, s.coc, s.maxW)
      opt == IF ~r.completed THEN TRUE
             ELSE IF feas = {} THEN ~r.ok
             ELSE r.ok /\ (\A S \in feas : r.waste <= BnBSubsetWaste(p, S, s.target))
  IN [res |-> [EmptyRes EXCEPT
                !.ok = r.ok, !.errMaxW = r.errMaxW, !.selAmt = sAmt, !.selVal = sVal, !.selEff = sEff,
                !.sumFee = sFee, !.sumLtFee = sLt, !.sumBump = sBump,
                !.weight = sW, !.nInputs = sIn, !.change = chg, !.waste = rw,
                !.algoWaste = IF r.ok THEN r.waste ELSE 0,
                !.tries = r.tries, !.completed = r.completed, !.negSelected = negSel,
                !.totalBump = sBump],
      optOk |-> opt]

EvalCG(s) ==
  LET rawPool == BuildPool(s.rawGroups, s.effRate, s.ltRate, s.sffo)
      posPool == FilterPositive(rawPool, Mut)
      r == CoinGrinder(posPool, s.target, s.changeTarget, s.maxW, Mut)
      p == r.pool
      sAmt == IF r.ok THEN SumIdxField(p, r.sel, 1, "selAmt") ELSE 0
      sVal == IF r.ok THEN SumIdxField(p, r.sel, 1, "val") ELSE 0
      sEff == IF r.ok THEN SumIdxField(p, r.sel, 1, "effVal") ELSE 0
      sW == IF r.ok THEN SumIdxField(p, r.sel, 1, "weight") ELSE 0
      sFee == IF r.ok THEN SumIdxField(p, r.sel, 1, "fee") ELSE 0
      sLt == IF r.ok THEN SumIdxField(p, r.sel, 1, "ltFee") ELSE 0
      sIn == IF r.ok THEN SumIdxField(p, r.sel, 1, "nInputs") ELSE 0
      sBump == IF r.ok THEN SumIdxField(p, r.sel, 1, "bump") ELSE 0
      chg == IF r.ok THEN SelGetChange(sVal, sEff, s.target, ~s.sffo, s.discount, s.mvc, s.chgFee, Mut) ELSE 0
      rw == IF r.ok THEN SelRecalculateWaste(sVal, sEff, sFee, sLt, s.target, ~s.sffo, s.discount, s.mvc, s.coc, s.chgFee, Mut) ELSE 0
      negSel == r.ok /\ (\E i \in 1..Len(r.sel) : p[r.sel[i]].selAmt <= 0)
      feas == CGFeasibleSubsets(p, s.target + s.changeTarget, s.maxW)
      opt == IF ~r.completed THEN TRUE
             ELSE IF feas = {} THEN ~r.ok
             ELSE r.ok /\
                  (\A S \in feas :
                     sW < SumSetField(p, S, "weight") \/
                     (sW = SumSetField(p, S, "weight") /\ sAmt <= SumSetField(p, S, "selAmt")))
  IN [res |-> [EmptyRes EXCEPT
                !.ok = r.ok, !.errMaxW = r.errMaxW, !.selAmt = sAmt, !.selVal = sVal, !.selEff = sEff,
                !.sumFee = sFee, !.sumLtFee = sLt, !.sumBump = sBump,
                !.weight = sW, !.nInputs = sIn, !.change = chg, !.waste = rw,
                !.tries = r.tries, !.completed = r.completed, !.negSelected = negSel,
                !.totalBump = sBump],
      optOk |-> opt]

EvalSRD(s, p) ==
  LET rawPool == BuildPool(s.rawGroups, s.effRate, s.ltRate, s.sffo)
      posPool == FilterPositive(rawPool, Mut)
      r == SelectCoinsSRD(posPool, p, s.target, s.chgFee, s.maxW, Mut)
      sVal == IF r.ok THEN SumSetField(posPool, r.selSet, "val") ELSE 0
      sEff == IF r.ok THEN SumSetField(posPool, r.selSet, "effVal") ELSE 0
      sFee == IF r.ok THEN SumSetField(posPool, r.selSet, "fee") ELSE 0
      sLt == IF r.ok THEN SumSetField(posPool, r.selSet, "ltFee") ELSE 0
      sIn == IF r.ok THEN SumSetField(posPool, r.selSet, "nInputs") ELSE 0
      sBump == IF r.ok THEN SumSetField(posPool, r.selSet, "bump") ELSE 0
      chg == IF r.ok THEN SelGetChange(sVal, sEff, s.target, ~s.sffo, s.discount, s.mvc, s.chgFee, Mut) ELSE 0
      rw == IF r.ok THEN SelRecalculateWaste(sVal, sEff, sFee, sLt, s.target, ~s.sffo, s.discount, s.mvc, s.coc, s.chgFee, Mut) ELSE 0
      negSel == r.ok /\ (\E i \in r.selSet : posPool[i].selAmt <= 0)
  IN [res |-> [EmptyRes EXCEPT
                !.ok = r.ok, !.errMaxW = r.errMaxW, !.selAmt = r.selAmt, !.selVal = sVal, !.selEff = sEff,
                !.sumFee = sFee, !.sumLtFee = sLt, !.sumBump = sBump,
                !.weight = r.weight, !.nInputs = sIn, !.change = chg, !.waste = rw,
                !.negSelected = negSel, !.totalBump = sBump],
      optOk |-> TRUE]

EvalKSOutcome(s, r) ==
  LET chg == IF r.ok THEN SelGetChange(r.selVal, r.selEff, s.target, ~s.sffo, s.discount, s.mvc, s.chgFee, Mut) ELSE 0
      rw == IF r.ok THEN SelRecalculateWaste(r.selVal, r.selEff, r.sumFee, r.sumLtFee, s.target, ~s.sffo, s.discount, s.mvc, s.coc, s.chgFee, Mut) ELSE 0
  IN [res |-> [EmptyRes EXCEPT
                !.ok = r.ok, !.errMaxW = r.errMaxW, !.selAmt = r.selAmt, !.selVal = r.selVal, !.selEff = r.selEff,
                !.sumFee = r.sumFee, !.sumLtFee = r.sumLtFee, !.sumBump = r.sumBump,
                !.weight = r.weight, !.nInputs = r.nInputs, !.change = chg, !.waste = rw,
                !.totalBump = IF Mut = "ks_drop_bump" THEN 0 ELSE r.sumBump],
      optOk |-> TRUE]

EvalWaste(s, m) ==
  LET pool == BuildPool(s.rawGroups, s.effRate, s.ltRate, s.sffo)
      allIdx == 1..Len(pool)
      sVal == SumSetField(pool, allIdx, "val")
      sEff == SumSetField(pool, allIdx, "effVal")
      sFee == SumSetField(pool, allIdx, "fee")
      sLt == SumSetField(pool, allIdx, "ltFee")
      sW == IF m = "inputs" THEN SelAddInputsWeight(s.rawGroups, Mut) ELSE SumSetField(pool, allIdx, "weight")
      sIn == SumSetField(pool, allIdx, "nInputs")
      sBump == SumSetField(pool, allIdx, "bump")
      chg == SelGetChange(sVal, sEff, s.target, ~s.sffo, s.discount, s.mvc, s.chgFee, Mut)
      rw == SelRecalculateWaste(sVal, sEff, sFee, sLt, s.target, ~s.sffo, s.discount, s.mvc, s.coc, s.chgFee, Mut)
      effWithDisc == sEff + s.discount
      selAmt == IF s.sffo THEN sVal ELSE effWithDisc
      totBump == sBump - s.discount
  IN [res |-> [EmptyRes EXCEPT
                !.ok = TRUE, !.selAmt = selAmt, !.selVal = sVal, !.selEff = effWithDisc,
                !.sumFee = sFee, !.sumLtFee = sLt, !.sumBump = sBump,
                !.weight = sW, !.nInputs = sIn, !.change = chg, !.waste = rw,
                !.totalBump = totBump],
      optOk |-> TRUE]

EvalMeta(s) ==
  LET pool == BuildPool(s.rawGroups, s.effRate, s.ltRate, s.sffo)
      otypes == [i \in 1..Len(s.rawGroups) |-> IF i % 2 = 0 THEN "p2sh_segwit" ELSE "bech32"]
      tc == TypesCount(otypes)
      filt == [confMine |-> 1, confTheirs |-> 6, maxAnc |-> 3, maxClust |-> 3]
      e0 == EligibleForSpending(pool[1], filt)
      e1 == EligibleForSpending(pool[2], filt)
      rA0 == [target |-> s.target \div 2, algo |-> "manual", useEff |-> ~s.sffo,
              val |-> pool[1].val, effVal |-> pool[1].effVal, fee |-> pool[1].fee,
              ltFee |-> pool[1].ltFee, weight |-> pool[1].weight, nInputs |-> pool[1].nInputs]
      rB0 == [target |-> s.target - (s.target \div 2), algo |-> "bnb", useEff |-> ~s.sffo,
              val |-> pool[2].val, effVal |-> pool[2].effVal, fee |-> pool[2].fee,
              ltFee |-> pool[2].ltFee, weight |-> pool[2].weight, nInputs |-> pool[2].nInputs]
      rM == SelMerge(rA0, rB0)
      rC == SelClear(rA0)
      chg == SelGetChange(rM.val, rM.effVal, rM.target, rM.useEff, s.discount, s.mvc, s.chgFee, Mut)
      rw == SelRecalculateWaste(rM.val, rM.effVal, rM.fee, rM.ltFee, rM.target, rM.useEff, s.discount, s.mvc, s.coc, s.chgFee, Mut)
      oLt == SelLess(100, 1, 200, 3, Mut)
      oEqMore == SelLess(100, 3, 100, 1, Mut)
      ctS == GenerateChangeTargetRange(25000, s.chgFee)
      ctM == GenerateChangeTargetRange(100000, s.chgFee)
      ctC == GenerateChangeTargetRange(1000000, s.chgFee)
  IN [res |-> [EmptyRes EXCEPT
                !.ok = TRUE, !.selAmt = IF s.sffo THEN rM.val ELSE rM.effVal, !.selVal = rM.val, !.selEff = rM.effVal,
                !.sumFee = rM.fee, !.sumLtFee = rM.ltFee,
                !.weight = rM.weight, !.nInputs = rM.nInputs, !.change = chg, !.waste = rw,
                !.elig0 = e0, !.elig1 = e1, !.ordLt = oLt, !.ordEqMore = oEqMore,
                !.mergedTarget = rM.target, !.mergedAlgo = rM.algo,
                !.clearedW = rC.weight, !.clearedN = rC.nInputs,
                !.typesCount = tc,
                !.ctSmallLo = ctS.lo, !.ctSmallHi = ctS.hi,
                !.ctMidLo = ctM.lo, !.ctMidHi = ctM.hi,
                !.ctCapLo = ctC.lo, !.ctCapHi = ctC.hi],
      optOk |-> TRUE]

RunEval ==
  /\ phase = "BUILT"
  /\ IF algo = "knapsack" THEN
       LET pool == BuildPool(sc.rawGroups, sc.effRate, sc.ltRate, sc.sffo)
       IN \E r \in KnapsackSolverOutcomes(pool, perm, sc.target, sc.changeTarget, sc.maxW, Mut) :
            LET ev == EvalKSOutcome(sc, r)
            IN /\ phase' = "EVALED"
               /\ res' = ev.res
               /\ optOk' = ev.optOk
               /\ UNCHANGED <<scId, algo, sc, perm, addMode>>
     ELSE
       LET ev == IF algo = "bnb" THEN EvalBnB(sc)
                 ELSE IF algo = "cg" THEN EvalCG(sc)
                 ELSE IF algo = "srd" THEN EvalSRD(sc, perm)
                 ELSE IF algo = "waste" THEN EvalWaste(sc, addMode)
                 ELSE EvalMeta(sc)
       IN /\ phase' = "EVALED"
          /\ res' = ev.res
          /\ optOk' = ev.optOk
          /\ UNCHANGED <<scId, algo, sc, perm, addMode>>

Next ==
  \/ (\E s \in Scenarios :
        LET n == Len(FilterPositive(BuildPool(s.rawGroups, s.effRate, s.ltRate, s.sffo), Mut))
            ps == IF s.algo = "srd" THEN PermsOf(n)
                  ELSE IF s.algo = "knapsack" THEN PermsOf(Len(s.rawGroups))
                  ELSE { <<>> }
            ms == IF s.algo = "waste" THEN {"group", "inputs"} ELSE {"group"}
        IN \E p \in ps, m \in ms : PickScenario(s, p, m))
  \/ RunEval

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in Phases
  /\ optOk \in BOOLEAN
  /\ res.ok \in BOOLEAN
  /\ res.errMaxW \in BOOLEAN
  /\ res.completed \in BOOLEAN
  /\ res.negSelected \in BOOLEAN

BnBInChangelessWindow ==
  (phase = "EVALED" /\ algo = "bnb" /\ res.ok) =>
    (res.selAmt >= sc.target /\ res.selAmt <= sc.target + sc.coc)

BnBOptimalWaste ==
  (phase = "EVALED" /\ algo = "bnb") => optOk

CoinGrinderOptimalWeight ==
  (phase = "EVALED" /\ algo = "cg") => optOk

CoinGrinderCoversTarget ==
  (phase = "EVALED" /\ algo = "cg" /\ res.ok) =>
    (res.selAmt >= sc.target + sc.changeTarget)

SRDSoundness ==
  (phase = "EVALED" /\ algo = "srd" /\ res.ok) =>
    (res.selAmt >= sc.target + CHANGE_LOWER + sc.chgFee /\ res.weight <= sc.maxW)

KnapsackSoundness ==
  (phase = "EVALED" /\ algo = "knapsack" /\ res.ok) =>
    (res.selAmt >= sc.target /\ res.weight <= sc.maxW)

WeightBoundRespected ==
  (phase = "EVALED" /\ algo \in {"bnb", "cg", "srd", "knapsack"} /\ res.ok) =>
    (res.weight <= sc.maxW)

NoNegativeEffValueSelected ==
  (phase = "EVALED" /\ algo \in {"bnb", "cg", "srd"} /\ res.ok) =>
    ~res.negSelected

WasteFormulaConsistent ==
  (phase = "EVALED" /\ res.ok) =>
    LET useEff == ~sc.sffo
        effWithDisc == IF useEff THEN res.selEff ELSE res.selVal
        rawChg == IF useEff THEN res.selEff - sc.target - sc.chgFee ELSE res.selVal - sc.target
        expChg == IF rawChg < sc.mvc THEN 0 ELSE rawChg
        expWaste == (res.sumFee - res.sumLtFee - sc.discount) +
                    (IF expChg > 0 THEN sc.coc ELSE (effWithDisc - sc.target))
    IN /\ res.change = expChg
       /\ res.waste = expWaste
       /\ (res.change > 0 => res.change >= sc.mvc)
       /\ (algo = "bnb" /\ sc.discount = 0 /\ sc.mvc >= sc.coc - sc.chgFee + 1) =>
            (res.change = 0 /\ res.waste = res.algoWaste)
       /\ (algo = "waste") => (res.totalBump = res.sumBump - sc.discount)

EligibilityAndOrderingSound ==
  (phase = "EVALED" /\ algo = "meta") =>
    LET pool == BuildPool(sc.rawGroups, sc.effRate, sc.ltRate, sc.sffo)
        filt == [confMine |-> 1, confTheirs |-> 6, maxAnc |-> 3, maxClust |-> 3]
        expE(g) ==
          /\ g.depth >= (IF g.fromMe THEN filt.confMine ELSE filt.confTheirs)
          /\ g.anc <= filt.maxAnc
          /\ g.maxClust <= filt.maxClust
    IN /\ res.elig0 = expE(pool[1])
       /\ res.elig1 = expE(pool[2])
       /\ res.ordLt
       /\ res.ordEqMore
       /\ res.mergedTarget = sc.target
       /\ res.mergedAlgo = "bnb"
       /\ res.clearedW = 0
       /\ res.clearedN = 0
       /\ res.typesCount = 2
       /\ res.ctSmallLo = sc.chgFee + CHANGE_LOWER
       /\ res.ctSmallHi = sc.chgFee + CHANGE_LOWER
       /\ res.ctMidLo = sc.chgFee + CHANGE_LOWER
       /\ res.ctMidHi = sc.chgFee + Min2(2 * 100000, CHANGE_UPPER) - 1
       /\ res.ctCapLo = sc.chgFee + CHANGE_LOWER
       /\ res.ctCapHi = sc.chgFee + CHANGE_UPPER - 1

WNoBnBQuirkCloneWeight == ~(phase = "EVALED" /\ scId = "bnb_q_clone_weight" /\ ~optOk)
WNoBnBQuirkBumpPrune == ~(phase = "EVALED" /\ scId = "bnb_q_bump_prune" /\ ~optOk)
WNoBnBQuirkLowFeeSuperset == ~(phase = "EVALED" /\ scId = "bnb_q_lowfee_superset" /\ ~optOk)
WNoBnBWindowUpper == ~(phase = "EVALED" /\ scId = "bnb_hf_window_upper" /\ res.ok)
WNoBnBConsolidate == ~(phase = "EVALED" /\ scId = "bnb_lf_consolidate_3" /\ res.ok /\ res.nInputs = 3)
WNoCGTwoLight == ~(phase = "EVALED" /\ scId = "cg_two_light_beat_one_heavy" /\ res.ok /\ res.nInputs = 2)
WNoSRDEvict == ~(phase = "EVALED" /\ scId = "srd_evict_smallest" /\ res.ok /\ res.nInputs = 2)
WNoKSFallback == ~(phase = "EVALED" /\ scId = "ks_total_lower_exact_heavy_ll" /\ res.ok /\ res.selAmt = 20000)

====
