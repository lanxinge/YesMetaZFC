import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePowers
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionColumn

/-! # 由低表直接读出每一有限支撑的超滤子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R d P a A V n h H D F μ E B C Q s T U G : M.Domain}

open FilterZF

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (full : Ek_full_d ω d X)
    (row : Ek_reflect_d ω A d μ X Y E)
include Z hw full row

theoremₛ Ek_fiber_d.maximal_l (nw : M.mem n ω)
    (fa : Fn0_d n μ a) (sp : Ep_space_d d n D) (fiber : Ek_fiber_d d n E a U) :
    Maximal_d (ℳ := M) D U := by
  have table := row.2.2.1
  have bool := row.2.2.2.2.1
  have ar {B} (sub : M.MemberSubset B D) : Eg_arity_d d n B :=
    fun _ h => (sp _).mp (sub _ h)
  have low B (bu : M.mem B U) : M.MemberSubset B D :=
    fun _ h => (sp _).mpr (((fiber _).mp bu).1 _ h)
  have total {B} (sub : M.MemberSubset B D) := table.total_l (full.test_l nw (ar sub))
  have top : M.MemberSubset D D := fun _ => id
  haveₛ⟨H,dh⟩ := total top
  have ah := (row.power_l Z hw full nw sp dh a).mpr fa
  refine ⟨⟨low,(fiber.test_l Z table (ar top) dh).mpr ah,?_,?_⟩,?_,?_⟩
  · intro B C bu bc cd
    haveₛ⟨_,P,bp,ap⟩ := (fiber _).mp bu
    haveₛ⟨Q,cq⟩ := total cd
    have cut : Ra_cut_d C B B := ⟨fun _ h => ⟨h,bc _ h⟩,fun _ h _ => h⟩
    exact (fiber.test_l Z table (ar cd) cq).mpr
      (((bool.2 _ _ _ _ _ _ bp cq bp).1 cut).1 _ ap).2
  · intro B C bu cu
    haveₛ⟨_,P,bp,ap⟩ := (fiber _).mp bu
    haveₛ⟨_,Q,cq,aq⟩ := (fiber _).mp cu
    haveₛ⟨T,cap⟩ := ra_cut_exists_l k C B
    have tb : M.MemberSubset T B := fun _ h => (cap.1 _ h).1
    have td : M.MemberSubset T D := fun _ h => low _ bu _ (tb _ h)
    haveₛ⟨V,tv⟩ := total td
    have image := (bool.2 _ _ _ _ _ _ bp cq tv).1 cap
    exact ⟨T,(fiber.test_l Z table (ar td) tv).mpr (image.2 _ ap aq),tb,
      fun _ h => (cap.1 _ h).2⟩
  · intro B bu
    haveₛ⟨_,P,bp,ap⟩ := (fiber _).mp bu
    haveₛ⟨s,sb,_⟩ := bool.meet_l bp bp ap ap
    exact ⟨s,sb⟩
  intro G filter proper sub B bg
  have bd := filter.1 _ bg
  haveₛ⟨P,bp⟩ := total bd
  apply (fiber.test_l Z table (ar bd) bp).mpr
  apply Classical.byContradiction
  intro miss
  haveₛ⟨T,diff⟩ := rd_fun_exists_l k .diff D B D
  have td : M.MemberSubset T D := fun _ h => ((diff _).mp h).1
  haveₛ⟨Q,tq⟩ := total td
  have image := (bool.2 _ _ _ _ _ _ dh bp tq).2 diff
  have tu := (fiber.test_l Z table (ar td) tq).mpr ((image _).mpr ⟨ah,miss⟩)
  haveₛ⟨R,rg,rb,rt⟩ := filter.2.2.2 B T bg (sub _ tu)
  haveₛ⟨s,sr⟩ := proper _ rg
  exact ((diff s).mp (rt _ sr)).2 (rb _ sr)

theoremₛ Ek_family_d.measures_l (fam : Ek_family_d ω d μ E F) : Em_family_d ω d μ F := by
  refine ⟨fam.total,fam.unique,?_⟩
  intro a U au
  haveₛ⟨n,nw,fa,fiber⟩ := fam.read a U au
  obtainₛ D,space := ⟪n ⟶ d⟫ using I
  have sp : Ep_space_d d n D := fun s => (space s).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
  exact ⟨n,D,nw,fa,sp,fiber.maximal_l Z hw full row nw fa sp⟩

end YesMetaZFC.SetTheory.LargeCardinal
