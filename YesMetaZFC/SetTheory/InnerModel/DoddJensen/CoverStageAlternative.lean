import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedReserve

/-! # 从任意最小覆盖反例得到种子或严格的双像比较

第二支不假设层的存在、原像完整或迹可数完备。所有参数、迹和遗漏码
都出自同一张最终的逆坍塌图。两支都还须另行排除。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ R T : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ T)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I R μ)
local_alias "t" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.stage_alternative_l (Φ : List Lr_formula) :
    (∃ i H, M.mem i δ ∧ Dj_local_seed_d k ω i δ H) ∨
    ∃ (G b Y V : D.Domain) (L κ η B j A Q U S P E F X W' : M.Domain),
      Oc_club_filter_d t G ∧ Dj_club_top_d l t G b Y V ∧
      Dj_local_stage_d k ω δ Y.val V.val ∧ Oc_club_filter_d δ L ∧
      Ja_value_d L b.val Y.val ∧ Ra_cut_d L Y.val V.val ∧ Dj_cc_d ω δ V.val ∧
      Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y T → ∃ x, Rd_entry_d x y j) ∧
      (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) ∧ ¬ Dj_agree_d k ω κ Q A ∧
      Rd_entry_d X Y.val j ∧ Rd_entry_d W' V.val j ∧
      Dj_core_d k ω X ∧ Dj_core_d k ω W' ∧ Dj_iterable_d k κ X W' ∧
      Ra_cut_d U X W' ∧ Dj_club_positive_d κ W' ∧ Dj_cc_d ω κ W' ∧
      (∀ u, M.mem u κ → ∀ q, M.IsCartesianProduct I q u u → ∀ x,
        (M.MemberSubset x u ∨ M.MemberSubset x q) → (M.mem x X ↔ M.mem x A)) ∧
      (∃ i d : D.Domain, D.IsCardinal J i ∧ D.IsHartogsNumber J d i ∧
        Dj_stage_front_d k ω μ δ κ η B j A S X Y.val i.val d.val) ∧
      ∃ a N H, M.mem a b.val ∧ M.mem N Y.val ∧ Dj_iterate_d k κ X W' δ δ N H ∧
        Dj_iterable_d k δ N H ∧ Ja_value_d L a N ∧ Ra_cut_d L N H ∧
        ∃ x, Dj_core_d k ω x ∧ (M.MemberSubset x κ ∨ M.MemberSubset x Q) ∧
          M.mem x Y.val ∧ ¬ M.mem x N ∧ ¬ M.mem x A := by
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  rcases dj_local_club_l C hw wd (dj_core_regular_l C hw (v := t) reg) no with
    seed | ⟨G,b,Y,V,club,top,s⟩
  · exact .inl seed
  right
  obtain_dep ⟨L,ext⟩ := oc_club_filter_exists_l Z δ
  obtain ⟨ob,lev,cut,_,cc,pos⟩ := dj_core_club_l C hw (t := t) (F := G) (b := b)
    (y := Y) (v := V) wd reg club top ext
  let p : Lr_formula := ⟨2,dj_club_positive_m .newest (.bound 1),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,g,cover,hit,out,X,W',H,trace,xy,wv,cx,cw,sub,it,same,
    i,d,ci,nd,front⟩ := bad.stage_hull_l C hw inf wm hd no extra s (p :: Φ)
  have eq : H = V.val := Z.1.eq_of_same_members H V.val fun x =>
    ⟨fun h => (trace.1 x h).2,fun h => trace.2 x (cut.1 x h).1 h⟩
  have r : Rd_entry_d W' V.val j := eq ▸ wv
  obtain ⟨good,derived⟩ := g.toDj_lift_d.club_trace_l Z hw (List.mem_cons_self ..)
    pos r g.filter (it.stage_l Z) sub
  have wk := g.limit.1.transitive μ g.lower ω wm
  have actual := good.cc_l C hw g.limit.1 g.wide wk
  have old := g.toDj_lift_d.restrict_l (Ψ := Φ) (fun _ h => List.mem_cons_of_mem _ h)
  exact ⟨G,b,Y,V,L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club,top,s,ext,lev,cut,cc,
    {g with toDj_lift_d := old},cover,hit,out,xy,r,cx,cw,it,derived,good,actual,same,
    ⟨i,d,ci,nd,front⟩,front.compare_l C hw inf hd old ext ob lev g.square xy it⟩

end YesMetaZFC.SetTheory.InnerModel
