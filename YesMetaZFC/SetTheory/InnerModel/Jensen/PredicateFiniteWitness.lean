import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpaceCertificate
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion

/-! # 可在原层核验的 Skolem 真值证书

把原有限真值证书的赋值空间改用零至给定长度的空间表核验。真值表、截断
赋值和空间表都在原层，检查时只量化一个自然数界以下的坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_fw_local_d / ra_fw_local_m (W U R u a i s x) in M using k, k.1 :=
  ⟪∃ v ∈ W, KP.n0_sat_l(v) ∧ ∃ n ∈ v, ∃ b ∈ v, ∃ l ∈ v,
    ∃ L ∈ W, ∃ F ∈ W, ∃ E ∈ W, ∃ D ∈ W, ∃ H ∈ W, ∃ t ∈ W, ∃ r ∈ W, ∃ m ∈ W, ∃ P ∈ W, ∃ G ∈ W,
      Ra_fs_cert_d(U, b, E, m, P, G) ∧ Fw_cert_d(v, U, R, E, u, a, i, s, x, n, b, l, L, F, E, D, H, t, r)⟫

theorem ra_fw_local_delta_l {d} (W U R u a i s x : Term d) : (ra_fw_local_m W U R u a i s x).IsDelta0 :=
  .existsMem _ <| .conj (KP.n0_delta_l _) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (ra_fs_cert_delta_l ..) (fw_cert_delta_l ..)

/-- 有界证书恢复原 Skolem 见证，函数空间的完备性由证书本身给出。 -/
theorem Ra_fw_local_d.witness_l (Z : M.Models ZF) {ω W c U R u a i s x : M.Domain} (hw : M.IsOmega ω)
    (hm : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c U R) (hu : M.mem u U) (hi : M.mem i ω) (hx : M.mem x U)
    (h : Ra_fw_local_d (ZF.modelsKP Z) W U R u a i s x) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c U u a i s x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain_dep ⟨v, _, vn, n, nv, b, bv, l, lv, L, _, F, _, E, _, D, _, H, _, t, _, r, _, m, _, P, _, G, _, space, h⟩ := h
  have vw : M.mem v ω := (hw'.eq_l Z.1 hw) ▸ (nat v).mpr vn
  obtain_dep ⟨_, hS, aF, hr, program, _, eval, env, truth⟩ := h
  have prog : Fb_program_d k ω b l L F := ⟨ow.transitive v vw b bv, ow.transitive v vw l lv, program.2.2⟩
  obtain_dep ⟨J, hJ⟩ := ZF.fseq_space_exists_l I Z hw U
  have valid : Fw_cert_d k ω U R J u a i s x n b l L F E D H t r :=
    ⟨ow.transitive v vw n nv, hS, aF, hr, prog, (fv_space_l k prog.1 hJ).mpr (space.space_l Z hw), eval, env, truth⟩
  balance [valid.witness_l]

/-- 对原层中一个给定载体上的真见证，全部有界核验证据都在原相对层。 -/
theorem ja_fw_local_l (Z : M.Models ZF) {ω A α C c U R u a i s x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hU : M.mem U C) (hR : M.mem R C) (ha : M.mem a C)
    (hm : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c U R) (hu : M.mem u U) (hi : M.mem i ω) (hx : M.mem x U)
    (p : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c U u a i s x) :
    ∃ W, M.mem W C ∧ Ra_fw_local_d (ZF.modelsKP Z) W U R u a i s x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have cl := (ja_value_closed_l K oa hC).1
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨w, hw', wnat⟩ := KPi.exists_omega_l K
  have nat j : M.mem j ω ↔ KP.N0_d j := (hw'.eq_l Z.1 hw) ▸ wnat j
  have nt j (h : M.mem j ω) := ja_natural_mem_l Z hC hU ((nat j).mp h)
  obtain_dep ⟨n, f, g, nw, sf, fill, upd, truth⟩ := p
  have gn := upd.function_l I (fill.function_l I sf hu) hi hx
  have code : ∃ l F r, Sformula_d I ω a l F r := by
    obtain_dep ⟨_, _, _, l, F, r, _, h, _⟩ := truth
    exact ⟨l, F, r, h⟩
  obtain_dep ⟨l, F, r, aF, hF, hr⟩ := code
  obtain_dep ⟨b, bw, bound⟩ := sbound_exists_l I Z hw hF
  obtain_dep ⟨p, pa, fp⟩ := (kpair_union_l M aF F).mpr (.inl rfl)
  have fC := tr p (tr a ha p pa) F fp
  obtain_dep ⟨L, lC, range⟩ := cl.exists_l k .range fC fC fC
  have pf : Fn0_d l L F := fn0_of_function_l k ⟨hF.2.1.2.1, hF.2.1.2.2, fun j hj => by
    obtain_dep ⟨o, jo⟩ := (hF.2.1.2.2 j).mp hj
    exact ⟨o, (range o).mpr ⟨j, jo⟩, jo⟩⟩
  have program := fb_program_of_l k hF bw bound pf
  obtain_dep ⟨E, D, H, eC, dC, hH, space, eval⟩ := ja_fv_eval_l Z hw oa hC hU hR program
  obtain_dep ⟨m, P, G, mC, pC, gC, cert⟩ := ja_finite_space_cert_l Z hw oa hC hU bw space
  obtain_dep ⟨E₀, space₀⟩ := ZF.exists_functionSpace Z I ω U
  obtain_dep ⟨t, cut⟩ := ZF.exists_restriction Z I g b
  have bsub := ow.transitive b bw
  have tf := cut.isSetFunctionFromTo gn bsub
  have tC := rd_finite_seq_mem_l Z hw cl hU bw (tf.mono_target_l I (tr U hU))
  have agree : Senv_agree_d I b g t := fun j y hj => ⟨fun h => (cut.2 j y).mpr ⟨hj, h⟩,
    fun h => ((cut.2 j y).mp h).2⟩
  have env := (fw_env_read_l k bsub fill upd gn (fn0_of_function_l k tf)).mpr agree
  have val := (satisfies_decode_l I Z.1 hm ⟨aF, hF, hr⟩ space₀).mp truth
  have val' := (ssat_spaces_l I Z (R := R) hF bound space₀ space bsub (fun _ h => h) hr
    ((space₀ g).mpr gn) ((space t).mpr tf) agree).mp val
  have at' := (eval.truth_l Z hw program space hr).mpr val'
  have upper {a b} (aw : M.mem a ω) (bw : M.mem b ω) : ∃ v, M.mem v ω ∧ M.mem a v ∧ M.mem b v := by
    obtain_dep ⟨m, max⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow aw bw
    obtain_dep ⟨v, hv, vw⟩ := hw.1.2 m (max.mem aw bw)
    exact ⟨v, vw,
      (hv a).mpr (max.left_mem_or_eq.elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl))),
      (hv b).mpr (max.right_mem_or_eq.elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl)))⟩
  obtain_dep ⟨v, vw, nv, bv⟩ := upper nw bw
  obtain_dep ⟨q, qw, vq, lq⟩ := upper vw hF.1
  have nq := (ow.mem qw).transitive v vq n nv
  have bq := (ow.mem qw).transitive v vq b bv
  have check : Fw_cert_d k q U R E u a i s x n b l L F E D H t r :=
    ⟨nq, fn0_of_function_l k sf, aF, hr, ⟨bq, lq, program.2.2⟩,
      ⟨fun _ h => h, fun f _ => (space f).trans ⟨fn0_of_function_l k, fn0_function_l k⟩⟩, eval, env, at'⟩
  let Ls : List {v // M.mem v C} := [⟨q, nt q qw⟩, ⟨L, lC⟩, ⟨F, fC⟩, ⟨E, eC⟩, ⟨D, dC⟩,
    ⟨H, hH⟩, ⟨t, tC⟩, ⟨r, nt r (ow.transitive l hF.1 r hr)⟩, ⟨m, mC⟩, ⟨P, pC⟩, ⟨G, gC⟩]
  obtain_dep ⟨V, vc, tv, uv⟩ := ja_transitive_enclosure_l Z hC hU
  obtain_dep ⟨W, wC, _, _, inside⟩ := rd_finite_enclosed_l k cl vc tv (Ls.map Subtype.val) (by
    intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact ja_transitive_enclosure_l Z hC j.property)
  exact ⟨W, wC, q, inside q (by simp [Ls]), (nat q).mp qw, n, nq, b, bq, l, lq,
    L, inside L (by simp [Ls]), F, inside F (by simp [Ls]), E, inside E (by simp [Ls]), D, inside D (by simp [Ls]),
    H, inside H (by simp [Ls]), t, inside t (by simp [Ls]), r, inside r (by simp [Ls]), m, inside m (by simp [Ls]),
    P, inside P (by simp [Ls]), G, inside G (by simp [Ls]), cert, check⟩

end YesMetaZFC.SetTheory.InnerModel
