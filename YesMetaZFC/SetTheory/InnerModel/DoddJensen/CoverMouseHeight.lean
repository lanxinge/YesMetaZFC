import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseTail
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseInternal

/-! # 用壳内失败站截住真实极限层

壳内不必有全体子集上的外部尾滤子。只读已算层中的迹，便可将内部
反例与给定的真实层比较。真实层号严格小于反例层号，因而也在壳内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {B a X U : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable {o ξ c d : N.Domain}
include Z tr

theoremₛ Dj_tail_level_d.image_l {b Y V : N.Domain} (h : Dj_tail_level_d ξ c d b Y V) :
    Dj_tail_level_d ξ.val c.val d.val b.val Y.val V.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  have ly : Ja_value_d V.val b.val Y.val := Ja_value_d.image_l (M := N) (N := M)
    e ei full (A := V) (a := b) (Y := Y) h.2.1
  refine ⟨(rt_ordinal_iff_l tr ne k b).mp h.1,ly,
    fun x xv => h.2.2.1 ⟨x,tr V.val V.property x xv⟩ xv,?_⟩
  intro x xy
  let y : N.Domain := ⟨x,tr Y.val Y.property x xy⟩
  let ρ : Env N 4 := ⟨Fin.cases ξ (Fin.cases c (Fin.cases d (fun _ => y))),fun _ => ξ⟩
  let σ := image_env_l (M := N) (N := M) e ρ
  have truth : Dj_eventual_d (M := N) ξ c d y ↔ Dj_eventual_d ξ.val c.val d.val x :=
    (dj_eventual_sat_l (rt_model_ext_l Z.1 tr ne) ρ .newest (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l (M := N) (N := M) e ei full
        (dj_eventual_delta_l .newest (.bound 1) (.bound 2) (.bound 3)) ρ).trans
        (dj_eventual_sat_l Z.1 σ .newest (.bound 1) (.bound 2) (.bound 3)))
  exact (h.2.2.2 y xy).trans truth

/-- 此结论只要求尾段判定给出阶段，不使用该层可迭代。 -/
theoremₛ Dj_tail_rules_d.capture_l (l : N.Models KP) (rules : Dj_tail_rules_d o) (wd : N.mem o d)
    (level : Dj_tail_level_d ξ.val c.val d.val a X U) (st : Dj_stage_d d.val X U) :
    M.mem a B ∧ M.mem X B ∧ M.mem U B := by
  have od := (rt_ordinal_iff_l tr ne k d).mpr st.ordinal
  obtain_dep ⟨make,b,Y,V,ly,dy,bad⟩ := rules ξ c d od wd
  have high := ly.image_l Z tr ne
  have notBelow (ba : M.MemberSubset b.val a) : False := by
    obtain_dep ⟨i,j,oi,_,ij,left,right,cut⟩ := high.initial_l Z level ba
    have stage := st.restrict_l Z oi left (ja_value_mono_l K ij left right) dy cut
    have ei : Function.Injective e := fun _ _ h => Subtype.ext h
    exact bad (dj_stage0_iff_l.mpr ((dj_stage_image_iff_l l k e ei (rt_model_full_l tr ne)
      (D := d) ly.1 ly.2.1).mpr stage))
  have ab : M.mem a b.val := by
    rcases KP.ordinal_trichotomy_l k level.1 high.1 with eq | lt | gt
    · exact (notBelow (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (notBelow (level.1.transitive b.val gt)).elim
  let i : N.Domain := ⟨a,tr b.val b.property a ab⟩
  obtain_dep ⟨T,W,internal⟩ := make i ((rt_ordinal_iff_l tr ne k i).mpr level.1)
  have copy := internal.image_l Z tr ne
  obtain_dep ⟨F,read⟩ := dj_tail_filter_l Z ξ.val c.val d.val
  have src := copy.trace_l Z read
  have dst := level.trace_l Z read
  have tx : T.val = X := ja_value_unique_l K src.1 dst.1
  have wu : W.val = U := ra_cut_unique_l Z.1 (tx ▸ src.2 : Ra_cut_d F X W.val) dst.2
  exact ⟨i.property,tx ▸ T.property,wu ▸ W.property⟩

end YesMetaZFC.SetTheory.InnerModel
