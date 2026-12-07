import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP
import YesMetaZFC.Model.SetTheory.Internal.Extensionality
import YesMetaZFC.Model.SetTheory.Relations.CollectCode
import YesMetaZFC.SetTheory.Filter.Source
import YesMetaZFC.SetTheory.Ideal.Syntax

/-! # 后继关系模型内部的配对闭性与共同幂集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
universe u
variable {M : Structure.{u}}

set_predicate Il_budget_d / il_budget_m (κ D P) in M :=
  ⟪Formula.satisfies_isTransitive_iff(D) ∧ κ ∈ D ∧ P ∈ D ∧ Formula.satisfies_isPowerSet_iff(P, κ) ∧
     (∀ Q ∈ D, ∀ X, X ⊆ Q → X ∈ D) ∧
     ∀ f, fn0_sat_l(κ, D, f) → f ∈ D⟫

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两个实际源的共同幂集和闭性在大模型中成为一个原生真值。 -/
theorem il_budget_source_l {κ D P N d S : M.Domain}
    (dst : Smem_d I d N S) (trN : M.TransitiveSet N) (trD : M.TransitiveSet D)
    (dN : M.mem D N) (κD : M.mem κ D) (pD : M.mem P D)
    (pow : FilterZF.Source_d N κ P)
    (subs : ∀ Q, M.mem Q D → ∀ A, M.mem A N → M.MemberSubset A Q → M.mem A D)
    (closed : ∀ f, M.mem f N → M.IsSetFunctionFromTo I f κ D → M.mem f D) :
    let L := smdl_structure_l I (R := S) dst.1.2.1
    Il_budget_d (M := L) ⟨κ,trN D dN κ κD⟩ ⟨D,dN⟩ ⟨P,trN D dN P pD⟩ := by
  let L := smdl_structure_l I (R := S) dst.1.2.1
  let k : L.Domain := ⟨κ,trN D dN κ κD⟩
  let d₀ : L.Domain := ⟨D,dN⟩
  let p : L.Domain := ⟨P,trN D dN P pD⟩
  have mem (x y : L.Domain) := smem_member_l I dst.1 dst.2 x y
  have sub (x y : L.Domain) : L.MemberSubset x y ↔ M.MemberSubset x.val y.val := by
    refine ⟨fun h t tx => ?_,fun h t ht => (mem t y).mpr (h t.val ((mem t x).mp ht))⟩
    let t₀ : L.Domain := ⟨t,trN x.val x.property t tx⟩
    exact (mem t₀ y).mp (h t₀ ((mem t₀ x).mpr tx))
  have native : L.IsPowerSetOf p k := fun a => (mem a p).trans
    (((pow a.val).trans (and_iff_right a.property)).trans (sub a k).symm)
  have trans : L.TransitiveSet d₀ := fun x hx y hy =>
    (mem y d₀).mpr (trD x.val ((mem x d₀).mp hx) y.val ((mem y x).mp hy))
  have ext := smem_ext_l I dst.1 dst.2 trN Z.1
  have fn (f : L.Domain) : Fn0_d k d₀ f ↔ Fn0_d κ D f.val := by
    let η : Env L 3 := ⟨fun i => [k,d₀,f].get i,fun _ => f⟩
    exact (fn0_sat_l ext η (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((smem_delta_image_l I dst trN (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) η).trans
        (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)))
  change Il_budget_d (M := L) k d₀ p
  exact_pack ⟨trans,(mem k d₀).mpr κD,(mem p d₀).mpr pD,native,
    fun Q hQ A hA => (mem A d₀).mpr (subs _ ((mem Q d₀).mp hQ) _ A.property ((sub A Q).mp hA)),
    fun f h => (mem f d₀).mpr (closed _ f.property (fn0_function_l (ZF.modelsKP Z) ((fn f).mp h)))⟩

/-- 原生成员闭性可沿任意原关系初等图继续传递。 -/
theorem il_native_budget_image_l {ω N d S C b T j : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I d N S) (dst : Smdl_d I b C T)
    (ext : Rf_ext_d I N S) (h : Smap_d I ω d b N C j)
    (k m p : (smdl_structure_l I (R := S) src.2.1).Domain)
    {κ' D' P' : M.Domain} (kk : Rd_entry_d k.val κ' j) (dd : Rd_entry_d m.val D' j)
    (pp : Rd_entry_d p.val P' j) (budget : Il_budget_d k m p) :
    let L := smdl_structure_l I (R := T) dst.2.1
    Il_budget_d (M := L) ⟨κ',h.1.1.output_mem_of_pairMember kk⟩
      ⟨D',h.1.1.output_mem_of_pairMember dd⟩ ⟨P',h.1.1.output_mem_of_pairMember pp⟩ := by
  let L := smdl_structure_l I (R := S) src.2.1
  let K := smdl_structure_l I (R := T) dst.2.1
  let ρ : Env L 3 := ⟨Fin.cases k (Fin.cases m (fun _ => p)),fun _ => m⟩
  let η : Env K 3 := ⟨Fin.cases ⟨κ',h.1.1.output_mem_of_pairMember kk⟩
    (Fin.cases ⟨D',h.1.1.output_mem_of_pairMember dd⟩
      (fun _ => ⟨P',h.1.1.output_mem_of_pairMember pp⟩)),fun _ => ⟨D',h.1.1.output_mem_of_pairMember dd⟩⟩
  have graph : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    Fin.cases kk (Fin.cases dd (Fin.cases pp (fun i => Fin.elim0 i)))
  have extK := Smap_d.extensional_l Z hw src dst h ext
  let φ := il_budget_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have valid := (il_budget_sat_l (ext.native_l I src.2.1) ρ (.bound 0) (.bound 1) (.bound 2)).mpr budget
  have move := smap_source_l I Z hw src dst h φ (il_budget_m_freeClosed _ _ _ rfl rfl rfl) ρ η graph
  exact (il_budget_sat_l (Rf_ext_d.native_l I extK dst.2.1) η (.bound 0) (.bound 1) (.bound 2)).mp (move.mp valid)

/-- 真理想作为原公式沿实际初等图传递，只使用对应的两个参数。 -/
theorem il_native_ideal_image_l {ω N d S C b T j κ J κ' J' : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I d N S) (dst : Smdl_d I b C T)
    (h : Smap_d I ω d b N C j) (kk : Rd_entry_d κ κ' j) (jj : Rd_entry_d J J' j)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := S) src.2.1)
      ⟨κ,h.1.1.input_mem_of_pairMember kk⟩ ⟨J,h.1.1.input_mem_of_pairMember jj⟩) :
    Id_ideal_d (M := smdl_structure_l I (R := T) dst.2.1)
      ⟨κ',h.1.1.output_mem_of_pairMember kk⟩ ⟨J',h.1.1.output_mem_of_pairMember jj⟩ := by
  let K := smdl_structure_l I (R := S) src.2.1
  let K' := smdl_structure_l I (R := T) dst.2.1
  let k : K.Domain := ⟨κ,h.1.1.input_mem_of_pairMember kk⟩
  let k' : K'.Domain := ⟨κ',h.1.1.output_mem_of_pairMember kk⟩
  let ξ : Env K 2 := ⟨Fin.cases k (fun _ => ⟨J,h.1.1.input_mem_of_pairMember jj⟩),fun _ => k⟩
  let ξ' : Env K' 2 := ⟨Fin.cases k' (fun _ => ⟨J',h.1.1.output_mem_of_pairMember jj⟩),fun _ => k'⟩
  let φ := id_ideal_m (.bound (0 : Fin 2)) (.bound 1)
  exact (id_ideal_sat_l ξ' (.bound 0) (.bound 1)).mp
    ((smap_source_l I Z hw src dst h φ (id_ideal_m_freeClosed _ _ rfl rfl) ξ ξ'
      (Fin.cases kk (Fin.cases jj (fun i => Fin.elim0 i)))).mp ((id_ideal_sat_l ξ (.bound 0) (.bound 1)).mpr ideal))

/-- 同一个实际初等图把配对的原生闭性送到后继，即使后继仍只是原关系模型。 -/
theorem il_budget_image_l {ω κ D P N d S C b T j κ' D' P' : M.Domain}
    (hw : M.IsOmega ω) (dst : Smem_d I d N S) (src : Smdl_d I b C T) (trN : M.TransitiveSet N)
    (trD : M.TransitiveSet D) (dN : M.mem D N) (κD : M.mem κ D) (pD : M.mem P D)
    (pow : FilterZF.Source_d N κ P)
    (subs : ∀ Q, M.mem Q D → ∀ A, M.mem A N → M.MemberSubset A Q → M.mem A D)
    (closed : ∀ f, M.mem f N → M.IsSetFunctionFromTo I f κ D → M.mem f D)
    (h : Smap_d I ω d b N C j) (kk : Rd_entry_d κ κ' j) (dd : Rd_entry_d D D' j) (pp : Rd_entry_d P P' j) :
    let L := smdl_structure_l I (R := T) src.2.1
    Il_budget_d (M := L) ⟨κ',h.1.1.output_mem_of_pairMember kk⟩
      ⟨D',h.1.1.output_mem_of_pairMember dd⟩ ⟨P',h.1.1.output_mem_of_pairMember pp⟩ := by
  exact il_native_budget_image_l Z hw dst.1 src (rf_ext_mem_l I Z.1 trN dst) h
    ⟨κ,trN D dN κ κD⟩ ⟨D,dN⟩ ⟨P,trN D dN P pD⟩ kk dd pp
    (il_budget_source_l Z dst trN trD dN κD pD pow subs closed)

end YesMetaZFC.SetTheory.Pmax
