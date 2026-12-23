import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageCertificate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedVerification

/-! # 阶段的阳性与阴性判定保持同级
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x A V n D p v w α η E B T N σ κ : M.Domain}
variable {θ K O l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    (prior : Rk_prev_d k ω c X θ D g)
    (px : M.mem p X)
    (name : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rz_form_d hs ω p (l := 2) (fun v => Ψ (v 0) (v 1)))
include Z hw oa lx hs cl ht layer prior px name matrix

/-- 判决时引入的核验域 V 已含全部自然数，其序数都落在 κ 中。
故固定列所需的 ω ⊆ κ 并未缩小能使用的阶段集合。 -/
theoremₛ Rk_prev_d.verdict_l (o : Bool) :
    Rz_gate_d hs ω p D σ (n := 2) (fun v => M.mem (v 0) σ ∧
      if o then Rst_seen_d k ω X D σ Φ Ψ (v 0) (v 1) else ¬ Rst_seen_d k ω X D σ Φ Ψ (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  have nat := tr _ wx
  have guard' : Rz_form_d hs ω p (l := 11) (fun v =>
      M.TransitiveSet (v 6) ∧ Rk_domain_d (v 0) (v 6) (v 8) ∧ M.mem (v 9) (v 6) ∧
      M.IsOrdinal (v 9) ∧ KPair_d M (v 5) (v 6) (v 10)) := by
    refine rz_delta_l Z hw hs tr nat
      (set! (ω _ _ _ _ p V _ κ η x) ⟪⌜Formula.isTransitive⌝ₚ(V) ∧ ⌜rk_domain_m⌝ₚ(ω,V,κ) ∧
        η ∈ V ∧ ⌜KP.ord0_m⌝ₚ(η) ∧ ⌜kpair0_m⌝ₚ(p,V,x)⟫)
      (.conj (Formula.isTransitive_delta0 _) (.conj (rk_domain_delta_l ..) (.conj (.mem ..)
        (.conj (KP.ord0_delta_l ..) (kpair0_delta_l ..))))) (by closedₛ) ?_
    intro v
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,rk_domain_sat_l k,
      Formula.satisfies_mem_iff,KP.ord0_sat_l k,kpair0_sat_l Z.1]
    rfl
  have flag : Rz_form_d hs ω p (l := 11) (fun v =>
      let P := Rst_check_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 9)
      if o then P else ¬ P) := by
    let φ : Formula 1 11 := set! (ω O N E T _ V _ _ η _) ⟪⌜rst_check_m⌝ₚ(ω,O,N,E,T,V,η)⟫
    have hc : φ.FreeClosed := by closedₛ
    cases o
    · exact rz_delta_l Z hw hs tr nat (.neg φ)
        (.neg (rst_check_delta_l ..)) hc (fun _ => (Formula.satisfies_neg_iff ..).trans
          (not_congr (rst_check_sat_l k ..)))
    exact rz_delta_l Z hw hs tr nat φ (rst_check_delta_l ..) hc (fun _ => rst_check_sat_l k ..)
  have base := rz_closed_l Z hw oa lx hs p
  have rules := layer.fixed_rules_l Z hw oa lx hs cl ht p
  have check := base.fix_l wx (rz_omega_l Z hw hs tr nat p) (base.conj guard' flag)
  let arg : Fin 8 → Fin 10 := fun i => [0,1,2,3,5,4,6,7].get i
  have data := rules.rename (prior.fixed_data_l Z hw oa lx hs cl ht layer px name matrix) arg
  have cert : Rz_gate_d hs ω p D σ (n := 10) (fun v =>
      (M.TransitiveSet (v 5) ∧ Rk_domain_d ω (v 5) (v 7) ∧ M.mem (v 8) (v 5) ∧
        M.IsOrdinal (v 8) ∧ KPair_d M (v 4) (v 5) (v 9)) ∧
      (let P := Rst_check_d ω (v 0) (v 1) (v 2) (v 3) (v 5) (v 8)
       if o then P else ¬ P) ∧
      Rk_data_d k ω c X σ g Φ Ψ (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (v 6) (v 7)) := by
    haveₛ⟨_,ask,read⟩ := data
    refine ⟨_,base.conj (check.reindex_l Fin.succ) ask,fun v inside => ⟨?_,?_⟩⟩
    · rintro ⟨guard',flag,ok⟩
      have dom := guard'.2.1
      have wk : M.MemberSubset ω (v 7) :=
        fun i iw => dom.2.2 i (dom.2.1 _ iw) (hw.members_areOrdinals k _ iw)
      haveₛ⟨w,input,hit⟩ := (read _ inside).mp ⟨wk,ok⟩
      exact ⟨w,input,⟨guard',flag⟩,hit⟩
    rintro ⟨w,input,⟨guard',flag⟩,hit⟩
    exact ⟨guard',flag,((read _ inside).mpr ⟨w,input,hit⟩).2⟩
  have def' : Rz_gate_d hs ω p D σ (n := 2) (fun v => Rst_state_d k ω c X σ g Φ Ψ o (v 0) (v 1)) :=
    rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex cert)))))))
  exact rules.congr def' fun _ inside => prior.state_l Z hw oa lx hs cl ht layer
    (Rz_def_d.forget_l px name) (matrix.forget_l px) o (inside 1)

end YesMetaZFC.SetTheory.InnerModel
