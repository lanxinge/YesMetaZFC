import YesMetaZFC.Model.Forcing.Iteration.Names.Inclusion
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic
import YesMetaZFC.Model.Forcing.Iteration.Names.Quotient
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_GenericName
/-! # 沿阶段包含保持名称被泛型接受

早期滤子名称只使用旧条件权重，因而是后期滤子名称的实际子名称。
原成员力迫的阶段传输给出任意后期加强上的接受力迫。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory
universe u
variable {M : SetTheory.Structure.{u}}

theorem row_gname_force_l (hZF : M.Models ZF) {α B R D V b γ δ p q τ}
    (O : Cond_order_d M B R B) (L : Cond_order_d M D V D)
    (k : Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R D V)
    (hp : M.mem p B) (hq : Below_d M D V D q p)
    (hγ : Gname_d (M := M) B b γ) (hδ : Gname_d (M := M) D b δ)
    (hτ : Name_d M B τ) (hf : Mem_force_d M B R B p τ γ) : Mem_force_d M D V D q τ δ := by
  have hh := (regular_mem_l L τ γ).1 p q (k.mem p hp) hq
    ((row_mem_force_l hZF O L k hp hτ hγ.1).mp hf)
  refine ⟨hq.1, fun r hr => ?_⟩
  obtain_dep ⟨s, t, a, hsr, hta, hsa, he⟩ := hh.2 r hr
  obtain_dep ⟨ha, hat⟩ := (hγ.2 t a).mp hta
  exact_pack ⟨s, t, a, hsr, (hδ.2 t a).mpr ⟨k.mem a ha, hat⟩, hsa, he⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_GenericName

section _merged_1_QuotientOrder
/-! # 任意阶段商名称的实际尾部加强

在每个决定旧条件的前缀分支上，换入该前缀后得到字面的旧序加强。
规范拼接的最大下界性质把这种比较传给所有后续加强，进而得到泛型接受力迫。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_quot_lower_d / row_quot_lower_m (α B R b D V N τ p q) in M using I :=
  ⟪∀ r a v c, row_dec_sat_l(α, B, R, b, D, N, τ, c, r, a, v) → below_sat_l(B, R, B, c, p) →
    (∀ w, row_splice_sat_l(α, c, q, w) → entry_sat_l(w, r, V))⟫


/-- 任意阶段的实际尾部加强迫使旧条件名称被泛型接受；无需分离性或额外融合假设。 -/
theorem row_quot_accept_l (hZF : M.Models ZF) {α B R b D V N τ p q K γ}
    (O : Cond_order_d M B R B) (L : Cond_order_d M D V D)
    (k : Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R D V)
    (hτ : Name_d M B τ) (hq : M.mem q D)
    (hpq : M.IsRestrictionOf (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) p q α)
    (hK : Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B b D N K)
    (hτK : Mem_force_d M B R B p τ K) (hγ : Gname_d (M := M) D b γ)
    (hl : Row_quot_lower_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R b D V N τ p q) :
    Mem_force_d M D V D q τ γ := by
  have hp := hτK.1
  refine ⟨hq, fun r hr => ?_⟩
  obtain_dep ⟨a, ha, har⟩ := k.restrict r hr.1
  have hap : Below_d M B R B a p := ⟨ha, (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ ha)),
    k.mono r q a p hr.1 hq har hpq hr.2.2⟩
  obtain_dep ⟨c, hca, r₀, a₀, v, hc⟩ := row_quot_decide_l hK hτK a hap
  have hcp := below_trans_l O hp hca hap
  obtain_dep ⟨q', hq'⟩ := row_splice_exists_l M hZF α c q
  obtain_dep ⟨hq'D, _, _⟩ := k.splice q p c q' hq hpq hca.1 hcp.2.2 hq'
  have hq'r := hl r₀ a₀ v c hc hcp q' hq'
  obtain_dep ⟨hr₀, hr₀N, ha₀, har₀, hrv, _, heq⟩ := hc
  obtain_dep ⟨w, hw⟩ := row_splice_exists_l M hZF α c r
  obtain_dep ⟨hwD, hwr, hwc⟩ := k.splice r a c w hr.1 har hca.1 hca.2.2 hw
  have hwq := L.trans w r q hwD hr.1 hq hwr hr.2.2
  have hwq' := k.splice_glb q p c q' w hq hpq hca.1 hcp.2.2 hq' hwD hwq hwc
  have hwr₀ := L.trans w q' r₀ hwD hq'D hr₀ hwq' hq'r
  have hvK := (hK.2 v a₀).mpr ⟨ha₀, r₀, hr₀, hr₀N, har₀, hrv⟩
  have hv := (name_entry_l M hK.1 hvK).1
  have hwz : w ≠ D := fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hwD)
  exact_pack ⟨w, v, r₀, ⟨hwD, hwz, hwr⟩, (hγ.2 v r₀).mpr ⟨hr₀, hrv⟩, hwr₀,
    eq_force_lower_l L hZF (row_name_l k hτ) (row_name_l k hv) c w (k.mem c hca.1) ⟨hwD, hwz, hwc⟩
      ((row_eq_force_l hZF O L k hca.1 hτ hv).mp heq)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientOrder
