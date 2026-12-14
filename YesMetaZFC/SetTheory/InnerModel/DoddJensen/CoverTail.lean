import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffPlacement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIndexLimit
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreComplement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCofinality

/-! # 对角测度迹在 K 外时，高正则迭代给出精确的遗传小集合层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


open Ideal
/-- 对角极限迭代的测度迹均留在 K 之外。 -/
def Dj_outer_d (p : M.Models KP) (ω κ Y V : M.Domain) : Prop :=
  ∀ ⦃θ T P⦄, M.IsLimitOrdinal θ → Dj_iterate_d p κ Y V θ θ T P → ¬ Dj_core_d p ω P

namespace Dj_outer_d
variable {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (out : Dj_outer_d k ω d.val Y V)
include hw wk card cut out

theoremₛ tail_l {μ F} {r t H} (mr : M.mem μ r.val) (wr : M.mem ω r.val)
    (size : M.CardinalLessOrEqual I Y μ) (reg : M.IsRegularCardinal I r.val)
    (next : D.IsHartogsNumber J t r) (hh : H_d J t H) (club : Oc_club_filter_d r.val F) :
    ∃ P, Dj_iterate_d k d.val Y V r.val r.val H.val P ∧
      Dj_cutoff_d k ω r.val F P t.val H.val ∧ ¬ Dj_core_d k ω P := by
  have im := dj_core_inner_l Z ω
  have card' := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := r) reg.isCardinal
  obtain_dep ⟨_,_,T,P,move,dest,miss⟩ := (cut.iterable.diagonal_l C hw size mr wr reg next club
    (cut.enumerable_l C hw wk card)).resolve_left (by
      rintro ⟨_,_,_,_,lim,p,_,cp⟩
      exact out lim p cp)
  have eq := dest.hereditary_l C hw wr card' next hh
  subst T
  exact ⟨P, move, dest, miss⟩

end Dj_outer_d

end YesMetaZFC.SetTheory.InnerModel
