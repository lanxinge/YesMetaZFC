import YesMetaZFC.SetTheory.LargeCardinal.Extender.RelativeTable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Truncation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSource
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull

/-! # 从实际后继到下一施加源的截断表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d d' P b V t h H p E B C Q U W H' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {K' K₁ : M.Domain}

/-- 截断值取全有限列空间与实际像的交。后继 W 和下一次的源 U
只需在 d' 的有限幂子集上有由 W 到 U 的单向包含。 -/
theoremₛ ek_derived_l (next : Ep_source_d I ω d' K' W S) (dst : Ep_source_d I ω d' K₁ U Q)
    (od : M.IsOrdinal d') (sub : Ea_subset_d ω d' W U) (map : Fn0_d V W j) :
    ∃ E, Ek_table_d ω d d' V U E ∧ Ex_derived_d j K' E := by
  haveₛ⟨P,p⟩ := ek_tests_l k ω d V
  haveₛ⟨B,b⟩ := ek_tests_l k ω d' U
  have cut := (next.generated_source_l Z).closed.with_pred_l k next.finite.mem_l
  obtainₛ (point) E,fn,read := ⟪X ∈ P ↦ Y ∈ B | ∃ H, rd_entry0_sat_l(X,H,j) ∧ Ra_cut_d(H,K',Y)⟫ using I
  case value =>
    intro X xp
    haveₛ⟨H,hw,xh⟩ := map.2.1 _ ((p _).mp xp).1
    haveₛ⟨Y,hy⟩ := ra_cut_exists_l k H K'
    have rev : Ra_cut_d K' H Y := ra_cut_iff_l.mpr fun t => (ra_cut_iff_l.mp hy t).trans and_comm
    have yw := cut.2 H hw Y rev
    have yk : M.MemberSubset Y K' := fun t ty => (hy.1 _ ty).1
    have yu := sub.words_l Z next dst od yw yk
    refine ⟨Y,(b _).mpr ((Ek_test_d.word_l k (next.finite_l k)).mpr ⟨yu,yk⟩),⟨H,xh,hy⟩,?_⟩
    rintro C ⟨H',xh',hc⟩
    obtain rfl := (fn0_function_l k map).1.2 _ _ _ xh xh'
    exact ra_cut_unique_l Z.1 hy hc
  refine ⟨E,⟨P,B,p,b,fn0_of_function_l k fn⟩,?_⟩
  intro X Y xy
  haveₛ⟨_,H,xh,h⟩ := (read X Y).mp xy
  exact ⟨H,xh,ra_cut_iff_l.mp h⟩

end YesMetaZFC.SetTheory.LargeCardinal
