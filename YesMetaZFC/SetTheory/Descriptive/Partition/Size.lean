import YesMetaZFC.SetTheory.Descriptive.Partition.Homogeneous
import YesMetaZFC.Model.SetTheory.Images.SmallSubset
import YesMetaZFC.SetTheory.Ideal.Club
open scoped YesMetaZFC.Tactic.Slim

/-! # 行数与字母表的共同基数界 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Structure.CardinalLessOrEqual.comp_l {X Y P} (a : M.CardinalLessOrEqual I X Y)
    (b : M.CardinalLessOrEqual I Y P) : M.CardinalLessOrEqual I X P :=
  a.elim fun _ f => b.elim fun _ g => ZF.exists_compositionInjection Z I f g

namespace Descriptive

theoremₛ Ao_onto_d.small_l {B κ p X} (onto : Ao_onto_d I B κ p)
    (size : M.CardinalLessOrEqual I X κ) (ne : ∃ x, M.mem x X) : ∃ q, Ao_onto_d I B X q := by
  obtain ⟨e,inj⟩ := size
  obtain ⟨z,hz⟩ := ne
  obtainₛ (point) q,fn,read := ⟪r ∈ B ↦ x ∈ X | ∃ a, Rd_entry_d(r,a,p) ∧
    (Rd_entry_d(x,a,e) ∨ ((¬ ∃ y, Rd_entry_d(y,a,e)) ∧ x = z))⟫ using I
  case value =>
    intro r hr
    obtain ⟨a,_,ra⟩ := onto.1.2.2 r hr
    by_cases yes : ∃ x, Rd_entry_d x a e
    · obtain ⟨x,xa⟩ := yes
      refine ⟨x,(inj.1.2.1 x).mpr ⟨a,xa⟩,⟨a,ra,Or.inl xa⟩,?_⟩
      rintro y ⟨b,rb,h⟩
      obtain rfl := onto.1.1.2 r a b ra rb
      exact h.elim (inj.2 x y a xa) fun k => (k.1 ⟨x,xa⟩).elim
    · refine ⟨z,hz,⟨a,ra,Or.inr ⟨yes,rfl⟩⟩,?_⟩
      rintro y ⟨b,rb,h⟩
      obtain rfl := onto.1.1.2 r a b ra rb
      exact h.elim (fun ya => (yes ⟨y,ya⟩).elim) fun k => k.2.symm
  refine ⟨q,fn,fun x hx => ?_⟩
  obtain ⟨a,ha,xa⟩ := inj.1.2.2 x hx
  obtain ⟨r,hr,ra⟩ := onto.2 _ ha
  exact ⟨r,hr,(read r x).mpr ⟨hr,a,ra,Or.inl xa⟩⟩

variable {ω B κ : M.Domain} (cap : Ao_bound_d I ω B κ)
include cap

theoremₛ Ao_bound_d.multiply_l {μ τ ρ} (om : M.IsOrdinal μ) (ot : M.IsOrdinal τ)
    (a : M.CardinalLessOrEqual I μ κ) (b : M.CardinalLessOrEqual I τ κ)
    (mul : M.IsOrdinalMultiplication I ρ μ τ) : M.CardinalLessOrEqual I ρ κ := by
  letₛ W := ⟪μ × τ⟫ using I
  obtain ⟨_,eq⟩ := ZF.equinumerous_cartesianProduct_ordinalMultiplication Z I om ot hW mul
  obtain ⟨f,hf⟩ := ZF.exists_inverseBijection Z I eq
  exact Structure.CardinalLessOrEqual.comp_l Z ⟨f,hf.1⟩ (cap.product_l Z a b hW)

omit cap in
theoremₛ kp_multiple_l {μ τ ρ} (om : M.IsOrdinal μ) (ot : M.IsOrdinal τ)
    (ne : ∃ x, M.mem x μ) (mul : M.IsOrdinalMultiplication I ρ μ τ) :
    M.CardinalLessOrEqual I τ ρ := by
  obtain ⟨n,hn⟩ := ne
  obtainₛ (point) p,fn,read := ⟪s ∈ τ ↦ i ∈ ρ | Kv_cell_d(μ,τ,s,n,i)⟫ using I
  case value =>
    intro s hs
    obtain ⟨i,cell⟩ := kv_cell_l Z om ot hs hn
    refine ⟨i,cell.mem_l Z om ot mul,cell,?_⟩
    rintro j ⟨_,_,q,mq,aj⟩
    obtain ⟨_,_,p,mp,ai⟩ := cell
    obtain ⟨_,_,same⟩ := ZF.ordinalMultiplication_existsUnique Z I μ (ot.mem hs)
    obtain rfl := (same p mp).trans (same q mq).symm
    obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I p (om.mem hn)
    exact (unique i ai).trans (unique j aj).symm
  exact ⟨p,fn,fun i j a ia ja => (((read i a).mp ia).2.same_l Z om ot ((read j a).mp ja).2).1⟩

/-- 输出的 δ 对任意二色划分统一，且能容纳每个大小至多为 κ 的良序。 -/
theoremₛ kp_exponent_l (ad : AD_d I) {τ} (ot : M.IsOrdinal τ)
    (small : M.CardinalLessOrEqual I τ κ) (large : M.CardinalLessOrEqual I κ τ) :
    ∃ δ, Kp_bound_d I κ δ ∧ Kp_hom_d τ δ := by
  have hw := cap.base.1
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨γ,mult,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ot
  have og := ZF.ordinalMultiplication_isOrdinal Z I ow ot mult
  obtain ⟨e,_,he⟩ := hw.1.1
  have kg := large.comp_l Z (kp_multiple_l Z ow ot ⟨e,he⟩ mult)
  have wg := cap.card.2.comp_l Z kg
  obtain ⟨f,ff⟩ := id wg
  obtain ⟨a,ha,_⟩ := ff.1.2.2 e he
  obtain ⟨p,hp⟩ := cap.real
  obtain ⟨q,hq⟩ := hp.small_l Z (cap.multiply_l Z ow ot cap.card.2 small mult) ⟨a,ha⟩
  obtain ⟨F,E,V,L,R,H,frame,rules⟩ := mc_rules_l Z cap.base og hq
  obtain ⟨_,_,_,δ,_,_,_,run⟩ := kt_run_l Z cap.base F E V L R γ H
  exact ⟨δ,(run.regular_l Z frame og rules ad).restrict_l Z kg,
    run.homogeneous_l Z frame og rules ad ot mult wg⟩

end Descriptive
end YesMetaZFC.SetTheory
