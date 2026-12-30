import ForShor.Lowering.Tree
import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.Windowed.Catalog
import ForShor.Lowering.Tree.Windowed.UserSite
import ForShor.Lowering.Tree.Windowed.Lookup
import ForShor.Lowering.Tree.RotationDirect
import ForShor.Lowering.Tree.ModMulInPlace
import ForShor.Lowering.Tree.Windowed.NonVacuity

/-!
Axiom gate for `ForShor.Lowering.Tree`.

`scripts/check_tree_axioms.py` builds the `LoweringTree` library, runs this file
and fails if any printed axiom is outside {propext, Classical.choice,
Quot.sound}, if `Lean.ofReduceBool` (the `native_decide` axiom) or `sorryAx`
appears for a gate theorem, or if any module in the transitive closure of
`ForShor.Lowering.Tree` contains `native_decide`.

Every later proof adds its main theorems to this list.
-/

open ForShor.Lowering.Tree

#print axioms ForShor.Lowering.Tree.smoke
#print axioms ForShor.Lowering.Tree.inRange_min
#print axioms ForShor.Lowering.Tree.inRange_max
#print axioms ForShor.Lowering.Tree.not_inRange_below
#print axioms ForShor.Lowering.Tree.not_inRange_above
#print axioms ForShor.Lowering.Tree.honours_idContract
#print axioms ForShor.Lowering.Tree.honours_idContract_ctrl
#print axioms ForShor.Lowering.Tree.Registry.exampleRegistry_covers
#print axioms ForShor.Lowering.Tree.conn_seq
#print axioms ForShor.Lowering.Tree.conn_seq_texact_add
#print axioms ForShor.Lowering.Tree.conn_seq_toffoli_add
#print axioms ForShor.Lowering.Tree.conn_adj
#print axioms ForShor.Lowering.Tree.toffoliCount_adj
#print axioms ForShor.Lowering.Tree.rotationAnglesM_adj
#print axioms ForShor.Lowering.Tree.rotationPrice_adj
#print axioms ForShor.Lowering.Tree.adjM_eq_none_of_not_coherent
#print axioms ForShor.Lowering.Tree.toffoliCount_rep
#print axioms ForShor.Lowering.Tree.rotationAnglesM_rep
#print axioms ForShor.Lowering.Tree.peak_seq
#print axioms ForShor.Lowering.Tree.peak_ge_card
#print axioms ForShor.Lowering.Tree.wfM_reverse
#print axioms ForShor.Lowering.Tree.peak_adj
#print axioms ForShor.Lowering.Tree.after_adj
#print axioms ForShor.Lowering.Tree.wfM_adj
#print axioms ForShor.Lowering.Tree.conn_adj_full
#print axioms ForShor.Lowering.Tree.peak_repeat_clean
#print axioms ForShor.Lowering.Tree.conn_repeat
#print axioms ForShor.Lowering.Tree.wfM_repM
#print axioms ForShor.Lowering.Tree.sat_id
#print axioms ForShor.Lowering.Tree.conn_seq_list
#print axioms ForShor.Lowering.Tree.conn_seq_list_nonempty
#print axioms ForShor.Lowering.Tree.Refuted.wA_not_wf
#print axioms ForShor.Lowering.Tree.Refuted.peak_adj_unconditional
#print axioms ForShor.Lowering.Tree.Refuted.after_adj_unconditional
#print axioms ForShor.Lowering.Tree.Refuted.conn_seq_list_empty_base
#print axioms ForShor.Lowering.Tree.Refuted.conn_adj_full_unconditional

-- Connector proofs (Connector/Ctrl.lean, Connector/Structural.lean)
#print axioms ForShor.Lowering.Tree.ctrlSem_id
#print axioms ForShor.Lowering.Tree.ctrlSem_X_CNOT
#print axioms ForShor.Lowering.Tree.conn_ctrl_seq
#print axioms ForShor.Lowering.Tree.conn_ctrl_lib
#print axioms ForShor.Lowering.Tree.CtrlSem.coherent
#print axioms ForShor.Lowering.Tree.conn_ctrl_refuses_measured
#print axioms ForShor.Lowering.Tree.conn_ctrl
#print axioms ForShor.Lowering.Tree.conn_par
#print axioms ForShor.Lowering.Tree.conn_par_sum
#print axioms ForShor.Lowering.Tree.conn_par_windows
#print axioms ForShor.Lowering.Tree.conn_par_windows_sum
#print axioms ForShor.Lowering.Tree.conn_tree_node
#print axioms ForShor.Lowering.Tree.conn_tree_node_wf
#print axioms ForShor.Lowering.Tree.conn_window_step_peak
#print axioms ForShor.Lowering.Tree.conn_window_step_after
#print axioms ForShor.Lowering.Tree.conn_window_step
#print axioms ForShor.Lowering.Tree.conn_module
#print axioms ForShor.Lowering.Tree.module_compat
#print axioms ForShor.Lowering.Tree.conn_overlay
#print axioms ForShor.Lowering.Tree.subst_sound
#print axioms ForShor.Lowering.Tree.iface_lookup

-- Factor-one transfer (Transfer.lean, TransferSharp.lean)
#print axioms Shor.probMeas_weighted_dist_one
#print axioms Shor.probability_of_success_eval_dist_one
#print axioms Shor.probability_of_success_pool_delta
#print axioms Shor.Shor_correct_approx_uniform_of_modExp_bound_one
#print axioms Shor.probMeas_weighted_dist_one_sharp

-- Dispatch (Dispatch.lean)
#print axioms ForShor.Lowering.Tree.Dispatch.policy_and_tree_to_lowerer
#print axioms ForShor.Lowering.Tree.Dispatch.coherent_has_unitary
#print axioms ForShor.Lowering.Tree.Dispatch.coherent_iff_unitaryOf
#print axioms ForShor.Lowering.Tree.Dispatch.unitaryOf_norm
#print axioms ForShor.Lowering.Tree.Dispatch.ordered_two_ctrl_ket
#print axioms ForShor.Lowering.Tree.Dispatch.ordered_two_ctrl_swap
#print axioms ForShor.Lowering.Tree.Dispatch.delta_budget_sound_one
#print axioms ForShor.Lowering.Tree.Dispatch.delta_budget_overdraw

-- Channel layer (Channel.lean)
#print axioms ForShor.Lowering.Tree.evalCh_single
#print axioms ForShor.Lowering.Tree.evalCh_mass
#print axioms ForShor.Lowering.Tree.channel_seq_tv_add
#print axioms ForShor.Lowering.Tree.channel_seq_tv_add_sharp
#print axioms ForShor.Lowering.Tree.channel_seq_L1
#print axioms ForShor.Lowering.Tree.channel_expected_t_linear
#print axioms ForShor.Lowering.Tree.channel_expected_t_review_case
#print axioms ForShor.Lowering.Tree.channel_mixture_fresh
#print axioms ForShor.Lowering.Tree.SamplingSite.card_pick
#print axioms ForShor.Lowering.Tree.sampling_law_exact
#print axioms ForShor.Lowering.Tree.not_indepPerSite_shared
#print axioms ForShor.Lowering.Tree.mixClose_of_opNorm
#print axioms ForShor.Lowering.Tree.mixClose_of_opNorm_sharp
#print axioms ForShor.Lowering.Tree.measured_not_coherent
#print axioms ForShor.Lowering.Tree.contract_measured_not_coherent
#print axioms ForShor.Lowering.Tree.channelCostEnv
#print axioms ForShor.Lowering.Tree.channel_errSound_id
#print axioms ForShor.Lowering.Tree.channel_errSound_seq
#print axioms ForShor.Lowering.Tree.channel_errSound_adj
#print axioms ForShor.Lowering.Tree.errSound_of_opNorm
#print axioms ForShor.Lowering.Tree.errSound_of_halfDiamond

-- Concrete non-vacuity witnesses (NonVacuity.lean)
#print axioms ForShor.Lowering.Tree.NonVacuity.honours_idC
#print axioms ForShor.Lowering.Tree.NonVacuity.honours_idCC
#print axioms ForShor.Lowering.Tree.NonVacuity.ctrlSpec_id
#print axioms ForShor.Lowering.Tree.NonVacuity.idNode_conn
#print axioms ForShor.Lowering.Tree.NonVacuity.idNode_ctrlSpec_stmt
#print axioms ForShor.Lowering.Tree.NonVacuity.ctrlSem_X_CNOT_ket
#print axioms ForShor.Lowering.Tree.NonVacuity.nv_ctrlSem_X_CNOT_model
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.sat_costOf
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_par_hdis
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_par_peaks
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_conn_par
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_not_sat_par
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_par_sum_hside
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_par_sum_hdis
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_conn_par_sum
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_subst_iface
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_subst_ne
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_subst_sides
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_subst
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_lookup_load_one
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_lookup_cancel
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_lookup
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_honours_base
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_honours_over
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_overlay_spec
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_overlay
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_tree_hyps
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_tree_concl
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_win_hclean
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_win_hlive
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_win_peaks
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_window_peak
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_window_step
#print axioms ForShor.Lowering.Tree.NonVacuity.NV.nv_window_after
#print axioms ForShor.Lowering.Tree.NonVacuity.ModuleNV.P0_admissible
#print axioms ForShor.Lowering.Tree.NonVacuity.ModuleNV.M0_ws
#print axioms ForShor.Lowering.Tree.NonVacuity.ModuleNV.M0_clean
#print axioms ForShor.Lowering.Tree.NonVacuity.ModuleNV.nv_module_compat
#print axioms ForShor.Lowering.Tree.NonVacuity.TransferNV.nv_probMeas_weighted_dist_one
#print axioms ForShor.Lowering.Tree.NonVacuity.TransferNV.nv_eval_dist_one_pool_delta
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C1
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C2_has_unitary
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C2_iff
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C2_model
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C3_differ
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C3_swap
#print axioms ForShor.Lowering.Tree.NonVacuity.DispatchNV.nv_C4_model
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_lowUnitary
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_kappa_attained
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_weights
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_c7_differs
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_mixClose
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_D_indep
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_shared_not_indep
#print axioms ForShor.Lowering.Tree.nv_mixed_fallback_two_sites
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_review_case
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_EC_conn_seq
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_EC_conn_ctrl
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_EC_tree_node
#print axioms ForShor.Lowering.Tree.NonVacuityChannel.nv_EC_window_step

-- Windowed Lowering Tree validators and non-vacuity witnesses
#print axioms ForShor.Lowering.Tree.node_sound_windowed_catalog
#print axioms ForShor.Lowering.Tree.node_sound_windowed_user
#print axioms ForShor.Lowering.Tree.node_sound_windowed_recovery_n
#print axioms ForShor.Lowering.Tree.node_sound_window_trim
#print axioms ForShor.Lowering.Tree.node_sound_lookup_merged
#print axioms ForShor.Lowering.Tree.node_sound_lookup_anf
#print axioms ForShor.Lowering.Tree.node_sound_lookup_anf_bennett
#print axioms ForShor.Lowering.Tree.node_sound_lookup_anf_measured
#print axioms ForShor.Lowering.Tree.node_sound_unlookup_phase_fixup
#print axioms ForShor.Lowering.Tree.node_sound_rotation_direct
#print axioms ForShor.Lowering.Tree.node_sound_modmul_inplace
#print axioms ForShor.Lowering.Tree.Windowed.runPriced_peak
#print axioms ForShor.Lowering.Tree.Windowed.error_ledger
#print axioms ForShor.Lowering.Tree.Windowed.NonVacuity.nv_base_n_128_2048_16384
#print axioms ForShor.Lowering.Tree.Windowed.NonVacuity.nv_site_dims_128_2048_16384
#print axioms ForShor.Lowering.Tree.Windowed.NonVacuity.nv_trim_witnesses
#print axioms ForShor.Lowering.Tree.Windowed.NonVacuity.nv_lookup_witnesses
#print axioms ForShor.Lowering.Tree.Windowed.NonVacuity.nv_modmul_inplace_128_2048_16384
