import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolemTransport
import YesMetaZFC.Model.SetTheory.EM.FiniteQuotient

section _merged_0_FiniteTermTransport
/-! # 真实初等图搬运有限嵌套项的值

生成元按给定图对应。应用节点先逐项搬运有限个实参，再将目标值列编码为
实际内部参数图，最后调用弱 Skolem 函数图的保持定理。全过程保持关系式求值，
不引入宿主取值函数，也不把项的语义保持作为假设。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 外部有限值列的逐点对应，自动生成实际内部赋值图之间的对应。 -/
theorem Wt_seq_d.map_l {n : Nat} {a b : Fin n → M.Domain} {s t N j}
    (hs : Wt_seq_d I a s) (ht : Wt_seq_d I b t) (hj : M.IsSetFunction I j)
    (hab : ∀ i, M.PairMember I (a i) (b i) j) : Smap_assign_d I N j s t := by
  intro k _ x y hx hy
  obtain ⟨i, hi, rfl⟩ := (hs.entries k x).mp hx
  exact (ht.entries k y).mpr ⟨i, hi, hj.2 (a i) (b i) y (hab i) hy⟩

/-- 每个已有的源项值沿初等图映到同一嵌套项的目标值。 -/
theorem wt_eval_map_exists_l (hZF : M.Models ZF)
    {ω c d X R Y S u u' C A A' T D D' K K' j : M.Domain}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S)
    (hK : Wsk_d I ω c X u C A T D K) (hK' : Wsk_d I ω d Y u' C A' T D' K')
    (hu : M.PairMember I u u' j) {G : Type v} (ρ σ : G → M.Domain)
    (hρ : ∀ a, M.PairMember I (ρ a) (σ a) j)
    (t : Wt_term_m G {l // M.mem l T}) {x : M.Domain} (hx : Wt_eval_d I K ρ t x) :
    ∃ y, M.PairMember I x y j ∧ Wt_eval_d I K' σ t y := by
  have hKP := ZF.modelsKP hZF
  have bound a := h.1.1.input_mem_of_pairMember (hρ a)
  induction t generalizing x with
  | gen a => exact ⟨σ a, hx ▸ hρ a, rfl⟩
  | app l n t ih =>
    obtain_dep ⟨a, s, p, ha, hs, hp, hx⟩ := hx
    obtain ⟨b, hb⟩ := wt_collect_l (fun i => ih i (ha i))
    obtain ⟨s', hs'⟩ := wt_seq_exists_l I hKP b
    obtain ⟨N, hN⟩ := num_exists_l hKP n
    have hNω := num_mem_l hKP.1 hω hN
    have hsX := hs.function_l I hKP hN (fun i => wt_eval_bound_l I hK.graph ρ bound (ha i))
    have hsY := hs'.function_l I hKP hN (fun i => h.1.1.output_mem_of_pairMember (hb i).1)
    obtain_dep ⟨a₀, ha₀, i, hi, hl⟩ := (hK.labels l.val).mp l.property
    obtain_dep ⟨m, F, r, hF⟩ := (hK.codes a₀).mp ha₀
    obtain ⟨q, hq⟩ := I.total l.val s'
    obtain_dep ⟨y, _, hxy⟩ := h.1.1.2.2 x (hK.graph.output_mem_of_pairMember hx)
    have hy := (hK.map_l I hZF hω h hX hY hK' hF hi hNω hsX hsY
      (hs.map_l I hs' h.1.1.1 (fun i => (hb i).1)) hu hxy hl hp hq).mp hx
    exact_pack ⟨y, hxy, b, s', q, fun i => (hb i).2, hs', hq, hy⟩

/-- 图中对应的两个点满足同一项的求值关系，当且仅当彼此同时满足。 -/
theorem wt_eval_map_l (hZF : M.Models ZF)
    {ω c d X R Y S u u' C A A' T D D' K K' j : M.Domain}
    (hω : M.IsOmega ω) (h : Smap_d I ω c d X Y j)
    (hX : Smdl_d I c X R) (hY : Smdl_d I d Y S)
    (hK : Wsk_d I ω c X u C A T D K) (hK' : Wsk_d I ω d Y u' C A' T D' K')
    (hu : M.PairMember I u u' j) {G : Type v} (ρ σ : G → M.Domain)
    (hρ : ∀ a, M.PairMember I (ρ a) (σ a) j)
    (t : Wt_term_m G {l // M.mem l T}) {x y : M.Domain} (hxy : M.PairMember I x y j) :
    Wt_eval_d I K ρ t x ↔ Wt_eval_d I K' σ t y := by
  constructor
  · intro hx
    obtain_dep ⟨z, hxz, hz⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hx
    exact (h.1.1.1.2 x z y hxz hxy) ▸ hz
  · intro hy
    obtain_dep ⟨z, _, hz⟩ := wt_eval_total_l I (ZF.modelsKP hZF) hω hK ρ
      (fun a => h.1.1.input_mem_of_pairMember (hρ a)) t
    obtain_dep ⟨w, hzw, hw⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hz
    have he := wt_eval_unique_l I hZF.1 hK'.graph.1 σ t hw hy
    exact (h.1.2 z x y (he ▸ hzw) hxy) ▸ hz

end YesMetaZFC.SetTheory.Internal
end _merged_0_FiniteTermTransport

section _merged_1_FiniteMap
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
  obtain_dep ⟨x, _, hx⟩ := wt_eval_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) s
  obtain_dep ⟨y, _, hy⟩ := wt_eval_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) t
  obtain_dep ⟨x', hxx, hx'⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ s hx
  obtain_dep ⟨y', hyy, hy'⟩ := wt_eval_map_exists_l I hZF hω h hX hY hK hK' hu ρ σ hρ t hy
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
noncomputable def wt_map_l : Wt_carrier_l I (T := T) K ρ → Wt_carrier_l I (T := T) K' σ :=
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
  obtain_dep ⟨x, hxX, hx⟩ := wt_value_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) q
  obtain_dep ⟨y, hyX, hy⟩ := wt_value_total_l I (ZF.modelsKP hZF) hω hK ρ
    (fun a => h.1.1.input_mem_of_pairMember (hρ a)) r
  obtain_dep ⟨x', _, hxx⟩ := h.1.1.2.2 x hxX
  obtain_dep ⟨y', _, hyy⟩ := h.1.1.2.2 y hyX
  have hx' := (wt_map_value_l I hZF hω h hX hY hK hK' hu ρ σ hρ q hxx).mp hx
  have hy' := (wt_map_value_l I hZF hω h hX hY hK hK' hu ρ σ hρ r hyy).mp hy
  exact (wt_member_iff_l I hZF.1 hK'.graph.1 σ hne _ _ hx' hy').trans
    ((h.relation_l I hZF hω hX hY hxx hyy).symm.trans
      (wt_member_iff_l I hZF.1 hK.graph.1 ρ hne q r hx hy).symm)

end YesMetaZFC.SetTheory.Internal
end _merged_1_FiniteMap
