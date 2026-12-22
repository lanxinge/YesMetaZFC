import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # DC 下可数指标的关系选取

沿给定单射把每个非空的可数指标集排成一列，应用 ω 上的依赖选择，
再沿原单射读回。空定义域取空图。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {ω X Y R : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ dc_uniformize_countable_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (size : M.CardinalLessOrEqual I X ω)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ Rd_entry_d x y R) :
    ∃ f, Fn0_d X Y f ∧ ∀ x y, Rd_entry_d x y f → Rd_entry_d x y R := by
  by_cases ne : ∃ x, M.mem x X
  · obtain_dep ⟨a,ax⟩ := ne
    obtain_dep ⟨g,inj⟩ := size
    obtain_dep ⟨L,fl,back⟩ := ZF.injection_retract_l I Z inj (fun _ h => h) ax
    letₛ P := ⟪i,y ∈ (ω ∪ Y as U) | ∃ x, rd_entry0_sat_l(i,x,L) ∧ rd_entry0_sat_l(x,y,R)⟫ using I with rel, read
    obtain_dep ⟨h,fh,hit⟩ := dc_uniformize_l Z hw dc (X := Y) (R := P) (by
      intro i iw
      obtain_dep ⟨x,xx,ix⟩ := fl.2.2 i iw
      obtain_dep ⟨y,yy,xy⟩ := total x xx
      exact ⟨y,yy,(read i y).mpr ⟨(hU i).mpr (.inl iw),(hU y).mpr (.inr yy),x,ix,xy⟩⟩)
    have fg := fn0_of_function_l k inj.1
    obtain_dep ⟨f,comp⟩ := cp0_exists_l k fg fh
    refine ⟨f,comp.1,?_⟩
    intro x y xy
    obtain_dep ⟨i,xi,iy⟩ := (comp.entry_l fg fh).mp xy
    chaseₛ
  · obtainₛ f,empty := ⟪∅[M]⟫
    exact ⟨f,⟨fun _ h => (empty _ h).elim,fun _ h => (ne ⟨_,h⟩).elim,
      fun _ h => (ne ⟨_,h⟩).elim⟩,fun _ _ ⟨_,_,h⟩ => (empty _ h).elim⟩

end YesMetaZFC.SetTheory
