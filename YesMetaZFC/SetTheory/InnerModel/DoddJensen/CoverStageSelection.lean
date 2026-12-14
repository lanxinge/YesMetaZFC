import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageLift

/-! # 选层后的同时取壳

保留原壳的全部输出。K 的后继情形由逐段迭代流给出整列测试的真实像；
另一情形则不把先前性假设越过临界点。两处缺码是同一个 x。 -/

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
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.stage_selected_l {G b Y V c B₀ U₀ e : D.Domain}
    (club : Oc_club_filter_d t G) (top : Dj_club_top_d l t G b Y V)
    (oc : D.IsOrdinal c) (by₀ : D.MemberSubset B₀ Y) (lev₀ : Ja_value_d G c B₀)
    (sub : Ra_cut_d G B₀ U₀) (inj₀ : D.IsSetInjectionFromTo J e B₀ t)
    (s₀ : Dj_local_stage_d k ω δ B₀.val U₀.val) (num : M.IsSetInjectionFromTo I e.val B₀.val δ)
    (alt : Dj_relays_d k δ B₀.val e.val ∨
      ¬ ∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v)
    (Φ : List Lr_formula) :
    (∃ i H, M.mem i δ ∧ Dj_local_seed_d k ω i δ H) ∨
    ∃ L κ η B j A Q U S P E F X W' X₀ W₀ r₀ : M.Domain,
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
          M.mem x Y.val ∧ ¬ M.mem x N ∧ ¬ M.mem x A ∧
          M.mem x B₀.val ∧ M.mem a c.val ∧ ¬ M.mem x X₀ ∧
          M.IsOrdinal c.val ∧ Ja_value_d L c.val B₀.val ∧ Ra_cut_d L B₀.val U₀.val ∧
          M.MemberSubset B₀.val Y.val ∧ Rd_entry_d X₀ B₀.val j ∧ Rd_entry_d W₀ U₀.val j ∧
          M.MemberSubset X₀ X ∧ M.MemberSubset W₀ W' ∧
          Dj_core_d k ω X₀ ∧ Dj_core_d k ω W₀ ∧ Dj_iterable_d k κ X₀ W₀ ∧
          Ra_cut_d U X₀ W₀ ∧ Dj_club_positive_d κ W₀ ∧ Dj_cc_d ω κ W₀ ∧
          M.mem X₀ E ∧ Dj_small_d k ω κ X₀ ∧
          Dj_core_d k ω r₀ ∧ M.IsRestrictionOf I r₀ j X₀ ∧ Dj_frame_d k κ X₀ δ B₀.val r₀ ∧
          (∀ i, M.mem i κ → Rd_entry_d i i r₀) ∧
          (Dj_prior_d k ω κ A ∨
            ∀ T', Fn0_d ω X₀ T' →
              ∃ D' Z₀ U' α L' Q' G' H' V' i A' W c' R' j₁ B' W₁ d P' p,
                Dj_history_d k D' Z₀ U' α L' Q' G' H' V' ∧
                Dj_at_d Q' H' V' i κ A' W c' R' ∧ Dj_at_d Q' H' V' j₁ δ B' W₁ d P' ∧
                It_map_d G' i j₁ p ∧ Dj_cc_d ω κ W ∧
                ∀ n E', Rd_entry_d n E' T' → ∀ S', Rd_entry_d E' S' r₀ → ∃ x', Rd_entry_d x' S' p) ∧
          ∃ a₀ N₀ H₀, M.mem δ a₀ ∧ M.mem a₀ c.val ∧ M.mem N₀ B₀.val ∧
            Dj_iterate_d k κ X₀ W₀ δ δ N₀ H₀ ∧ Dj_iterable_d k δ N₀ H₀ ∧
            Ja_value_d L a₀ N₀ ∧ Ra_cut_d L N₀ H₀ ∧
            (∀ y, Ra_bounded_d κ y → (M.mem y N₀ ↔ M.mem y X₀)) ∧ ¬ M.mem x N₀ := by
  obtainₛ R₁,b₁ := ⟪R ∪ {B₀.val}⟫
  obtainₛ R₂,b₂ := ⟪R₁ ∪ {U₀.val}⟫
  obtainₛ R₃,b₃ := ⟪R₂ ∪ {e.val}⟫
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf extra b₁) b₂) b₃
  rcases bad.stage_object_l C hw inf wm hd no size (dj_layer_test :: (Φ ++ dj_relay_tests)) with seed |
    ⟨G',b',Y',V',L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',club',top',s,ext,lev,cut,cc,g,cover,hit,out,
      xy,r,cx,cw,it,derived,good,actual,same,ay,ey,ht,elem,xE,wE,⟨i,d,ci,nd,front,table⟩,parts,
      recover,dest,test,a,N,H,da,ab,ny,long,iter,ln,cut',floor,early,x,cx',bd,xy',xn,xa⟩
  · exact .inl seed
  have gg : G' = G := W.1.eq_of_same_members G' G fun z => (club' z).trans (club z).symm
  subst G'
  obtain ⟨bb,yy,vv⟩ := top'.unique_l W top
  subst b' Y' V'
  have old := g.toDj_lift_d.restrict_l (Ψ := Φ)
    (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))
  have held y h := hit y ((b₃ _).mpr (.inl ((b₂ _).mpr (.inl h))))
  obtain_dep ⟨X₀,xy₀⟩ := held B₀.val ((b₁ _).mpr (.inr rfl))
  obtain_dep ⟨W₀,wu₀⟩ := hit U₀.val ((b₃ _).mpr (.inl ((b₂ _).mpr (.inr rfl))))
  obtain_dep ⟨f,fe⟩ := hit e.val ((b₃ _).mpr (.inr rfl))
  obtain ⟨oc',lv₀,piece,le,_⟩ := dj_pick_club_l C hw (G := G) (Y := Y) (V := V)
    (c := c) (B := B₀) (U := U₀) top.2.2.1 cut oc by₀ lev₀ sub
  have g₀ := g.toDj_hull_map_d
  obtain ⟨xl,wl,cx₀,cw₀,it₀,der₀,good₀,act₀,frame⟩ := g₀.inner_stage_l C hw
    (List.mem_cons_self ..) g.wide (g.limit.1.transitive μ g.lower ω wm)
    xy r xy₀ wu₀ cut piece le s₀ derived good
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨xe,sz,r₀,cr,res⟩ := g.small_trace_l Z hw hd.1 bad.ordinal wd
    (bad.cardinal_l Z hw inf.1.1) (y := B₀) (v := B₀)
    (ja_value_trans_l (ZF.models_kpi_l W) lev₀) ⟨e,inj₀⟩ (fun _ h => h) xy₀
  obtain ⟨fr,fx⟩ := frame r₀ res
  have im := dj_core_inner_l Z ω
  let u : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  have ct := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := t) (hd.isCardinal Z I)
  have xlow := s₀.2.2.2 x (dj_bounded_hered_l C hw wd ct (v := u) g.upper g.square cx' bd)
  have xout : ¬ M.mem x X₀ := fun h => xa (old.stage_code_l C hw s₀ xy₀ g.above g.square bd h)
  have ob : M.IsOrdinal b.val := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := b)).mp top.1
  have oa := ob.mem ab
  have ac : M.mem a c.val := by
    rcases KP.ordinal_trichotomy_l k oa oc' with eq | lt | gt
    · exact (xn (ja_value_mono_l (ZF.models_kpi_l Z) (eq ▸ fun _ h => h) lv₀ ln x xlow)).elim
    · exact lt
    exact (xn (ja_value_mono_l (ZF.models_kpi_l Z) (oa.transitive c.val gt) lv₀ ln x xlow)).elim
  refine .inr ⟨L,κ,η,B,j,A,Q,U,S,P,E,F,X,W',X₀,W₀,r₀,s,ext,lev,cut,cc,
    {g with toDj_lift_d := old},cover,fun y h => held y ((b₁ _).mpr (.inl h)),out,
    xy,r,cx,cw,it,derived,good,actual,same,ay,ey,ht,elem,xE,wE,
    ⟨i,d,ci,nd,front,table⟩,parts,recover,dest,test,a,N,H,da,ab,ny,long,iter,ln,cut',floor,early,
    x,cx',bd,xy',xn,xa,xlow,ac,xout,oc',lv₀,piece,le,xy₀,wu₀,xl,wl,cx₀,cw₀,it₀,der₀,good₀,act₀,
    xe,sz,cr,res,fr,fx,?_,old.first_iterate_l C hw inf hd ext oc' lv₀ g.square xy₀ it₀ bd xlow xout⟩
  rcases alt with relays | neg
  · exact .inr (g₀.orbit_l C hw (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))
      g.wide xy₀ fe num relays res)
  exact .inl (front.at_limit_l Z hw g₀ rfl neg ci nd same).2

end YesMetaZFC.SetTheory.InnerModel
