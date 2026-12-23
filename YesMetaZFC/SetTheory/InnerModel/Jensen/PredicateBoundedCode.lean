import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 在内部基数以下重取有界部分的代表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S f g P i x y b r A z t h D p v α μ : M.Domain}
variable {B U ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- h 给 B 中的值编号。若 g = h ∘ f，把编号限制到 r < μ，
则这部分函数图仍在 μ 高的旧层中。任一包含旧层、B 和 h 的层
都能从中解出 f 在该部分的值，并在剩余位置任取一个 B 中的值。 -/
theoremₛ Ra_card_d.recode_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (acc : Ra_acceptable_d k A α) (card : Ra_card_d μ X)
    (ba : M.mem b α) (lb : M.IsLimitOrdinal b) (lu : Ja_value_d A b U) (ht : Ra_height_d μ U)
    (oc : M.IsOrdinal c) (ly : Ja_value_d P c Y) (uy : M.MemberSubset U Y)
    (by' : M.mem B Y) (hy : M.mem h Y) (inj : M.IsSetInjectionFromTo I h B μ)
    (du : M.mem D U) (ff : Fn0_d D B f) (gx : M.mem g X) (comp : Cp0_d D B μ f h g)
    (rm : M.mem r μ) :
    ∃ t, M.mem t Y ∧ Fn0_d D B t ∧
      ∀ i z, Rd_entry_d i z g → M.mem z r → ∀ y, Rd_entry_d i y f → Rd_entry_d i y t := by
  have fh := fn0_of_function_l k inj.1
  have ru := ((ht r).mp rm).1
  haveₛ⟨S,su,prod⟩ := ja_prod_l k (ja_value_closed_l K lb.1 lu).1 du ru
  have sx := ja_value_trans_l K lx _ (ja_value_mem_l K ba lu lx) _ su
  let φ : Delta0UnarySchema 1 := {code := closedₛ set! (x g) ⟪x ∈ g⟫, delta0 := deltaₛ .mem ..}
  haveₛ⟨R,rx,read⟩ := ja_separation_l Z oa lx sx φ envₛ[g] (by rowₛ)
  have cut p : M.mem p R ↔ M.mem p S ∧ M.mem p g := read p
  have ry := uy _ (card.subset_l Z hw oa lx ba lb lu ht acc su rx
    (fun p h => ((cut p).mp h).1))
  have entry {i z} (id' : M.mem i D) (zr : M.mem z r) :
      Rd_entry_d i z R ↔ Rd_entry_d i z g := by
    exact ⟨fun ⟨p,tag,pr⟩ => ⟨p,tag,((cut p).mp pr).2⟩,
      fun ⟨p,tag,pg⟩ => ⟨p,tag,(cut p).mpr ⟨(prod p).mpr ⟨i,id',z,zr,tag⟩,pg⟩⟩⟩
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ set! (i y r R h) ⟪∀ z ∈ r, ⌜rd_entry0_m⌝ₚ(i,z,R) → ⌜rd_entry0_m⌝ₚ(y,z,h)⟫
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ := envₛ[r,R,h]
  have test i y : ψ.toBinarySchema.denote ρ y i ↔
      ∀ z, M.mem z r → Rd_entry_d i z R → Rd_entry_d y z h := by
    simp only [ψ,schema_read,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨t,ty,ft,pick⟩ := ja_uniform_l Z oc ly (uy _ du) by' ψ ρ (by rowₛ [uy _ ru]) (by
    intro i id'
    haveₛ⟨y,yb,iy⟩ := ff.2.1 _ id'
    exact ⟨y,yb,(test i y).mpr fun z zr iz => (comp.value_l ff fh iy).mp ((entry id' zr).mp iz)⟩)
  refine ⟨t,ty,ft,fun i z iz zr y iy => ?_⟩
  have id' := (ff.bound_l iy).1
  haveₛ⟨v,_,iv⟩ := ft.2.1 _ id'
  have vz := (test _ _).mp (pick _ _ iv) _ zr ((entry id' zr).mpr iz)
  exact inj.2 _ _ _ vz ((comp.value_l ff fh iy).mp iz) ▸ iv

end YesMetaZFC.SetTheory.InnerModel
