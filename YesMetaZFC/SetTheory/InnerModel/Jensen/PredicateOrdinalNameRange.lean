import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeOrdinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeRange

/-! # 有限序数参数求值的初等回拉 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 若有限序数参数的各元素都在实际 Σ₁ 初等图的像中，参数所定义的值也在像中。 -/
theorem ra_si_name_range_l (Z : M.Models ZF) {ω α β X A Y B j y p T W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (hX : Ja_value_d A α X) (hY : Ja_value_d B β Y) (emb : Spred_s1_emb_d I X A Y B j)
    (tY : M.mem T Y) (wY : M.mem W Y) (name : Ra_si_name_d B T W p y)
    (fin : Finite_d I ω p) (cover : ∀ a, M.mem a p → ∃ b, M.PairMember I b a j) :
    ∃ x, M.PairMember I x y j := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K hX
  have ty := ja_value_trans_l K hY
  have cx := ja_value_closed_l K oa hX
  have cy := ja_value_closed_l K ob hY
  obtain_dep ⟨c, R, d, S, sx, sy, map⟩ := emb
  obtain_dep ⟨q, qp⟩ := spred_s1_finite_range_l I Z hw sx sy map tx ty cx.1 fin cover
  let fn := map.inject.1
  let v : {x // M.mem x X} := ⟨q, fn.input_mem_of_pairMember qp⟩
  let w : {x // M.mem x Y} := ⟨p, fn.output_mem_of_pairMember qp⟩
  let y' : {x // M.mem x Y} := ⟨y, ty T tY y name.output_l.2⟩
  let ξ : Env (smdl_structure_l I (R := R) sx.1.2.1) 1 := ⟨fun _ => v, fun _ => v⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 1 := ⟨fun _ => w, fun _ => w⟩
  have satY := (pr_si_name_sat_l I Z sy ty cy (η.push y')).mpr ⟨T, tY, W, wY, name⟩
  have ex := map.source (.existsE pr_si_name_m) pr_si_name_closed_l (.existsE pr_si_name_sigma1_l) ξ η (fun _ => qp)
  obtain_dep ⟨x, satX⟩ := (Formula.satisfies_exists_iff ..).mp (ex.mpr ((Formula.satisfies_exists_iff ..).mpr ⟨y', satY⟩))
  obtain_dep ⟨z, hz, xz⟩ := fn.2.2 x.val x.property
  have satZ := (map.source pr_si_name_m pr_si_name_closed_l pr_si_name_sigma1_l (ξ.push x) (η.push ⟨z, hz⟩)
    (Fin.cases xz (fun _ => qp))).mp satX
  obtain_dep ⟨T', _, W', _, name'⟩ := (pr_si_name_sat_l I Z sy ty cy (η.push ⟨z, hz⟩)).mp satZ
  exact ⟨x.val, ra_si_name_unique_l Z hw name' name ▸ xz⟩

end YesMetaZFC.SetTheory.InnerModel
