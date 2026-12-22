import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection

/-! # 高度满射与整层单射

在同一后继层中比较可接受性的两种写法。满射取每个值的第一份原像。
反方向在单射的值域上反查，在值域外选择任意默认值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {D E f : M.Domain}

private set_predicate Ra_back_d / ra_back_m (E f x i) in M :=
  ⟪∀ y ∈ E, rd_entry0_sat_l(y,i,f) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

section
variable (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y) (dy : M.mem D Y) (ey : M.mem E Y)
include ob ly dy ey

theoremₛ ja_section_l (fy : M.mem f Y) (fn : M.IsSetFunctionFromTo I f D E)
    (onto : M.IsSetSurjectiveOnto I f D E) :
    ∃ g, M.mem g Y ∧ M.IsSetInjectionFromTo I g E D ∧
      ∀ y x, Rd_entry_d y x g → Rd_entry_d x y f := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => D⟩
  have sat x y : φ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y f := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨g,gy,h,read⟩ := ja_uniform_l Z ob ly ey dy φ ρ (fun _ => fy)
    (fun y hy => (onto y hy).imp fun x a => ⟨a.1,(sat x y).mpr a.2⟩)
  have back y x (yx : Rd_entry_d y x g) := (sat x y).mp (read y x yx)
  exact ⟨g,gy,⟨fn0_function_l k h,fun u v x xu xv => fn.1.2 x u v (back u x xu) (back v x xv)⟩,back⟩

theoremₛ ja_retract_l (ne : ∃ x, M.mem x E) (fy : M.mem f Y)
    (inj : M.IsSetInjectionFromTo I f E D) :
    ∃ g, M.mem g Y ∧ M.IsSetFunctionFromTo I g D E ∧ M.IsSetSurjectiveOnto I g D E ∧
      ∀ y x, Rd_entry_d y x f → Rd_entry_d x y g := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ ra_back_m (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => f),fun _ => D⟩
  have sat y x : φ.toBinarySchema.denote ρ y x ↔ Ra_back_d E f y x := readₛ ra_back_sat_l Z.1 ..
  obtain_dep ⟨g,gy,h,read⟩ := ja_uniform_l Z ob ly dy ey φ ρ (Fin.cases ey (fun _ => fy)) (by
    intro x _
    by_cases used : ∃ y, Rd_entry_d y x f
    · obtain_dep ⟨y,yx⟩ := used
      exact ⟨y,inj.1.input_mem_of_pairMember yx,(sat y x).mpr (fun z _ zx => inj.2 y z x yx zx)⟩
    · obtain_dep ⟨y,ye⟩ := ne
      exact ⟨y,ye,(sat y x).mpr (fun z _ zx => (used ⟨z,zx⟩).elim)⟩)
  have back y x (yx : Rd_entry_d y x f) : Rd_entry_d x y g := by
    obtain_dep ⟨z,_,xz⟩ := h.2.1 x (inj.1.output_mem_of_pairMember yx)
    have eq := (sat z x).mp (read x z xz) y (inj.1.input_mem_of_pairMember yx) yx
    exact eq ▸ xz
  exact ⟨g,gy,fn0_function_l k h,fun y ye =>
    (inj.1.2.2 y ye).imp fun x a => ⟨a.1,back y x a.2⟩,back⟩

end


/- 高度写法的可接受性。只在原高度以下的新序数子集出现时要求坍缩。 -/
variable (l : M.Models KP) in
set_predicate Ra_accept_height_d / ra_accept_height_m (θ X Y) in M using (kp_pair_l l),l.1 :=
  ⟪∀ κ ∈ θ, (∃ C ∈ Y, C ∉ X ∧ C ⊆ κ) →
    ∃ f ∈ Y, Formula.satisfies_isFunctionFromTo_iff(f,κ,θ) ∧ Formula.satisfies_isSurjectiveOnto_iff(f,κ,θ)⟫

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X) (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y)
    (xy : M.mem X Y)
include hw oa lx lim ht ob ly xy

/-- 旧层的序数高度不是基数时，同一层内两种坍缩条件仍等价。 -/
theoremₛ ja_level_onto_iff_l (ky : M.mem κ Y) :
    (∃ f, M.mem f Y ∧ M.IsSetFunctionFromTo I f κ θ ∧ M.IsSetSurjectiveOnto I f κ θ) ↔
    ∃ g, M.mem g Y ∧ M.IsSetInjectionFromTo I g X κ := by
  obtain_dep ⟨δ,dy,ord⟩ := ja_ordinal_part_l Z ob ly xy
  obtain rfl := Z.1.eq_of_same_members θ δ (fun x => (ht x).trans (ord x).symm)
  constructor
  · rintro ⟨f,fy,fn,onto⟩
    balance [ja_comp_inj_l] via [ja_section_l Z ob ly ky dy fy fn onto, ja_level_number_l Z hw oa lx lim ht ob ly xy]
  · rintro ⟨g,gy,inj⟩
    obtain_dep ⟨r,ry,res⟩ := ja_restrict_injection_l Z ob ly gy dy ky inj (fun x hx => ((ht x).mp hx).1)
    balance via [ja_retract_l Z ob ly ky dy lim.2.1 ry res]

theoremₛ ja_accept_height_iff_l : Ra_accept_height_d k θ X Y ↔ Ra_accept_step_d k X Y := by
  have ty : M.mem θ Y := by
    obtain_dep ⟨δ,dy,ord⟩ := ja_ordinal_part_l Z ob ly xy
    exact Z.1.eq_of_same_members δ θ (fun x => (ord x).trans (ht x).symm) ▸ dy
  constructor
  · intro acc κ ky ok fresh
    rcases KP.ordinal_trichotomy_l k ok lim.1 with eq | lt | gt
    · exact eq.symm ▸ ja_level_number_l Z hw oa lx lim ht ob ly xy
    · exact (ja_level_onto_iff_l Z hw oa lx lim ht ob ly xy ky).mp (acc κ lt fresh)
    · balance [ja_comp_inj_l] via
      [ja_level_number_l Z hw oa lx lim ht ob ly xy, ja_inclusion_l Z ob ly ty ky (ok.transitive θ gt)]
  · intro acc κ kt fresh
    have ky := ja_value_trans_l K ly θ ty κ kt
    exact (ja_level_onto_iff_l Z hw oa lx lim ht ob ly xy ky).mpr (acc κ ky (lim.1.mem kt) fresh)

end YesMetaZFC.SetTheory.InnerModel
