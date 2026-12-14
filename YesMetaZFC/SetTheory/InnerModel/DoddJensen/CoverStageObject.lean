import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageAlternative
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolStage

/-! # 从最小覆盖反例同时供给相对生成和双侧鼠证书

沿原表同时预留短鼠读数和迭代读数。附加的任意有限公式表仍可使用；
若选得共同层，对 δ 与其顶部之间相对 E 的每个首缺口直接生成全部证书。 -/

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

theoremₛ Dj_failure_d.stage_object_l (Φ : List Lr_formula) :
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
      M.mem A Y.val ∧ M.mem E Y.val ∧ Ra_height_d η E ∧ Dj_elementary_d k ω X Y.val j ∧
      (M.mem X E ∧ Dj_small_d k ω κ X ∧ ∃ f, Dj_core_d k ω f ∧ M.IsRestrictionOf I f j X) ∧
      (M.mem W' E ∧ Dj_small_d k ω κ W' ∧ ∃ f, Dj_core_d k ω f ∧ M.IsRestrictionOf I f j W') ∧
      (∃ i d : D.Domain, D.IsCardinal J i ∧ D.IsHartogsNumber J d i ∧
        Dj_stage_front_d k ω μ δ κ η B j A S X Y.val i.val d.val ∧
        ∀ ⦃a M₀ M₁⦄, M.mem δ a → M.mem a b.val → Ra_first_gap_d L η E a M₀ M₁ →
          Dj_fresh_stage_d k ω δ κ η B A S E L b.val Y.val i.val a M₀ M₁) ∧
      (∀ x, M.mem x E ↔ Dj_pool_part_d k ω η S x) ∧ Dj_mouse_construct_d S E ∧
      (∃ Z₀ R₀ c H₀, Rd_entry_d Z₀ R₀ j ∧ Dj_core_d k ω R₀ ∧
        Dj_destination_d k δ Y.val V.val τ R₀ ∧ Dj_iterate_d k κ X W' η c Z₀ H₀ ∧ M.MemberSubset η c) ∧
      Dj_floor_test_d Z hw ⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ L δ η E S j ∧
      ∃ a N H, M.mem δ a ∧ M.mem a b.val ∧ M.mem N Y.val ∧ Dj_iterate_d k κ X W' δ δ N H ∧
        Dj_iterable_d k δ N H ∧ Ja_value_d L a N ∧ Ra_cut_d L N H ∧
        Dj_no_collapse_d k η N ∧
        (∀ ⦃u x⦄, M.mem u η → M.mem x N → Ra_bounded_d u x → M.mem x E) ∧
        ∃ x, Dj_core_d k ω x ∧ (M.MemberSubset x κ ∨ M.MemberSubset x Q) ∧
          M.mem x Y.val ∧ ¬ M.mem x N ∧ ¬ M.mem x A := by
  rcases bad.stage_replay_l C hw inf wm hd no extra (Φ ++ (dj_pool_tests ++ dj_run_tests)) with seed |
    ⟨G,b,Y,V,L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club,top,s,ext,lev,cut,cc,g,cover,hit,out,
      xy,r,cx,cw,it,derived,good,actual,same,ay,ey,ht,elem,xE,wE,⟨i,d,ci,nd,fr⟩,dest,test,tail⟩
  · exact .inl seed
  have im := dj_core_inner_l Z ω
  have ob : M.IsOrdinal b.val := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := b)).mp top.1
  have band (f) (h : f ∈ dj_pool_tests) : f ∈ Φ ++ (dj_pool_tests ++ dj_run_tests) :=
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
  have run (f) (h : f ∈ dj_run_tests) : f ∈ Φ ++ (dj_pool_tests ++ dj_run_tests) :=
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))
  have old := g.toDj_lift_d.restrict_l (Ψ := Φ) (fun _ h => List.mem_append.mpr (.inl h))
  refine .inr ⟨G,b,Y,V,L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club,top,s,ext,lev,cut,cc,
    {g with toDj_lift_d := old},cover,hit,out,xy,r,cx,cw,it,derived,good,actual,same,
    ay,ey,ht,elem,xE,wE,⟨i,d,ci,nd,fr,?_⟩,g.pool_part_l C hw inf hd bad band,
    g.seed_part_l C hw inf hd bad band,dest,test,tail⟩
  intro a M₀ M₁ da ab gap
  have fix := fr.2.2.2.2.2.2.1
  exact g.fresh_stage_l C hw inf hd bad band run ci fr.1 fix s ext ob lev cut gap da ab

end YesMetaZFC.SetTheory.InnerModel
