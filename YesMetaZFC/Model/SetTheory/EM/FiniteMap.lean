import YesMetaZFC.Model.SetTheory.EM.FiniteQuotient
import YesMetaZFC.Model.SetTheory.EM.FiniteTermTransport

/-! # 初等图诱导的有限项商同构

两端使用同一语法，生成元和默认常元沿真实初等图对应。先由已证的项求值搬运
证明两个取值核相同，再将语法恒等映射降到商。得到的是生成项壳之间的双射，
不要求原初等图对整个目标模型满射，也不选择任何值或商代表。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (hZF : M.Models ZF)
variable {ω c d X R Y S u u' C A A' T D D' K K' j : M.Domain}
variable (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
variable (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S)
variable (hK : Wsk_d I ω c X u C A T D K) (hK' : Wsk_d I ω d Y u' C A' T D' K')
variable (hu : M.PairMember I u u' j) {G : Type v} (ρ σ : G → M.Domain)
variable (hρ : ∀ a, M.PairMember I (ρ a) (σ a) j)
include hZF hω h hX hY hK hK' hu hρ

/-- 相同有限语法在两端有完全相同的取值相等核。 -/
theorem wt_kernel_map_l (s t : Wt_term_m G {l // M.mem l T}) :
    (wt_setoid_l I K ρ).r s t ↔ (wt_setoid_l I K' σ).r s t := by
  obtain ⟨x, _, hx⟩ := wt_eval_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) s
  obtain ⟨y, _, hy⟩ := wt_eval_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) t
  obtain ⟨x', hxx, hx'⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ s hx
  obtain ⟨y', hyy, hy'⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hy
  have eq₀ := wt_value_eq_l I hZF.1 hK.graph.1 ρ (wt_class_l I K ρ s) (wt_class_l I K ρ t) hx hy
  have eq₁ := wt_value_eq_l I hZF.1 hK'.graph.1 σ (wt_class_l I K' σ s) (wt_class_l I K' σ t) hx' hy'
  have rel₀ : (wt_setoid_l I K ρ).r s t ↔ x = y :=
    ⟨fun hs => eq₀.mp (Quotient.sound hs), fun he => Quotient.exact (eq₀.mpr he)⟩
  have rel₁ : (wt_setoid_l I K' σ).r s t ↔ x' = y' :=
    ⟨fun hs => eq₁.mp (Quotient.sound hs), fun he => Quotient.exact (eq₁.mpr he)⟩
  have eq : x = y ↔ x' = y' :=
    ⟨fun he => h.1.1.1.2 y x' y' (he ▸ hxx) hyy,
      fun he => h.1.2 x y y' (he ▸ hxx) hyy⟩
  exact rel₀.trans (eq.trans rel₁.symm)

/-- 语法恒等映射下降到两端的真实项商；定义没有代表选择。 -/
def wt_map_l : Wt_carrier_l I (T := T) K ρ → Wt_carrier_l I (T := T) K' σ :=
  Quotient.lift (s := wt_setoid_l I (T := T) K ρ)
    (fun t => wt_class_l I K' σ t)
    (fun s t hs => Quotient.sound ((wt_kernel_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ s t).mp hs))

theorem wt_map_value_l (q : Wt_carrier_l I (T := T) K ρ) {x y}
    (hxy : M.PairMember I x y j) :
    Wt_value_d I K ρ q x ↔
      Wt_value_d I K' σ (wt_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ q) y := by
  induction q using Quotient.inductionOn with
  | h t => exact wt_eval_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hxy

theorem wt_map_injective_l : Function.Injective (wt_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ) := by
  intro q r he
  induction q using Quotient.inductionOn with
  | h s =>
    induction r using Quotient.inductionOn with
    | h t =>
      apply Quotient.sound
      apply (wt_kernel_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ s t).mpr
      exact Quotient.exact he

theorem wt_map_surjective_l : Function.Surjective (wt_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ) := by
  intro q
  induction q using Quotient.inductionOn with
  | h t => exact ⟨wt_class_l I K ρ t, rfl⟩

/-- 项商双射双向保持成员关系；原初等图只在实际值上调用。 -/
theorem wt_map_member_l (hne : Nonempty (Wt_term_m G {l // M.mem l T}))
    (q r : Wt_carrier_l I (T := T) K ρ) :
    (wt_structure_l I K' S σ hne).mem
      (wt_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ q)
      (wt_map_l I hZF hω h hX hY hK hK' hu ρ σ hρ r) ↔
        (wt_structure_l I K R ρ hne).mem q r := by
  obtain ⟨x, hxX, hx⟩ := wt_value_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) q
  obtain ⟨y, hyX, hy⟩ := wt_value_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) r
  obtain ⟨x', _, hxx⟩ := h.1.1.2.2 x hxX
  obtain ⟨y', _, hyy⟩ := h.1.1.2.2 y hyX
  have hx' := (wt_map_value_l I hZF hω h hX hY hK hK' hu ρ σ hρ q hxx).mp hx
  have hy' := (wt_map_value_l I hZF hω h hX hY hK hK' hu ρ σ hρ r hyy).mp hy
  exact (wt_member_iff_l I hZF.1 hK'.graph.1 σ hne _ _ hx' hy').trans
    ((h.relation_l I hZF hω hX hY hxx hyy).symm.trans
      (wt_member_iff_l I hZF.1 hK.graph.1 ρ hne q r hx hy).symm)

end YesMetaZFC.SetTheory.Internal
