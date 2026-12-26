import YesMetaZFC.Model.SetTheory.Images.SmallSubset
import YesMetaZFC.Model.SetTheory.Images.RealSequencePull
open scoped YesMetaZFC.Tactic.Slim

/-! # 同实数模型之间的序数着法博弈

大小界同时用于对局图和策略图。连续函数的定义域在上方仍是全部
对局，因而同一张图继续给出所需的连续原像。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN ei ef

theoremₛ Ao_bound_d.function_pull_l {ω B κ} (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    (bound : Ao_bound_d I ω B κ) {X Y} (sx : M.CardinalLessOrEqual I X κ) (sy : M.CardinalLessOrEqual I Y κ)
    {f} (fn : Fn0_d (e X) (e Y) f) : ∃ g, Fn0_d X Y g ∧ e g = f := by
  letₛ P := ⟪X × Y⟫ using I
  have prod : N.IsCartesianProduct J (e P) (e X) (e Y) := image_product_l e ei ef hP
  obtain ⟨g,rfl⟩ := bound.subset_l hM hN e ei ef space ad (bound.product_l hM sx sy hP)
    (X := f) (fun z hz => (prod z).mpr (fn.1 z hz))
  refine ⟨g,?_,rfl⟩
  transferₛ from fn via [delta0_image_l e ei ef] using [hM.1,hN.1] reading fn0_sat_l

theoremₛ Ao_bound_d.runs_l {ω B κ} (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    (bound : Ao_bound_d I ω B κ) {γ D} (size : M.CardinalLessOrEqual I γ κ) (runs : M.IsFunctionSpace I D ω γ) :
    N.IsFunctionSpace J (e D) (e ω) (e γ) := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (ef D x).mp hx
    exact image_function_l e ei ef ((runs a).mp ha)
  · intro fx
    obtain ⟨a,fa,rfl⟩ := bound.function_pull_l hM hN e ei ef space ad bound.card.2 size
      (fn0_of_function_l (ZF.modelsKP hN) fx)
    exact (image_member_l e ei ef).mpr ((runs a).mpr (fn0_function_l (ZF.modelsKP hM) fa))

theoremₛ Ao_cont_d.image_l {F S D B f} (cont : Ao_cont_d I F S D B f) :
    Ao_cont_d J (e F) (e S) (e D) (e B) (e f) := by
  have edges := image_entries_l e ef cont.1.1.1
  refine ⟨image_function_l e ei ef cont.1,?_⟩
  intro a b r ab hr rb
  obtain ⟨x,y,xy,rfl,rfl⟩ := (edges a b).mp ab
  obtain ⟨s,hs,rfl⟩ := (ef S r).mp hr
  obtain ⟨t,ht,tx,cover⟩ := cont.2 x y s xy hs ((image_subset_iff_l e ei ef).mp rb)
  refine ⟨e t,(image_member_l e ei ef).mpr ht,(image_subset_iff_l e ei ef).mpr tx,?_⟩
  intro a b ab ta
  obtain ⟨u,v,uv,rfl,rfl⟩ := (edges a b).mp ab
  exact (image_subset_iff_l e ei ef).mpr (cover u v uv ((image_subset_iff_l e ei ef).mp ta))

theoremₛ Ip_d.image_l {D B f X W} (fn : M.IsSetFunctionFromTo I f D B) (pre : Ip_d I D f X W) :
    Ip_d J (e D) (e f) (e X) (e W) := by
  have mem a b := image_member_l e ei ef (a := a) (b := b)
  have edges := image_entries_l e ef fn.1.1
  intro a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := (ef W a).mp ha
    obtain ⟨dx,y,xy,hy⟩ := (pre x).mp hx
    exact ⟨(mem x D).mpr dx,e y,(edges _ _).mpr ⟨x,y,xy,rfl,rfl⟩,(mem y X).mpr hy⟩
  · rintro ⟨ha,b,ab,hb⟩
    obtain ⟨x,y,xy,rfl,rfl⟩ := (edges a b).mp ab
    exact (mem x W).mpr ((pre x).mpr ⟨(mem x D).mp ha,y,xy,(mem y X).mp hb⟩)

variable {ω S B V X γ p F D f W : M.Domain}
  (base : Adp_base_d I ω S B V) (space : Baire_d J (e ω) (e B))
include base space

theoremₛ Adp_base_d.image_l : Adp_base_d J (e ω) (e S) (e B) (e V) := by
  refine ⟨space,image_fseq_l hM hN e ei ef base.1.1 space.1 base.2.1,fun n => ⟨?_,?_⟩⟩
  · intro hn
    obtain ⟨i,hi,rfl⟩ := (ef V n).mp hn
    obtain ⟨hi',even⟩ := (base.2.2 i).mp hi
    exact ⟨(image_member_l e ei ef).mpr hi',(image_even_l hM hN e ei ef base.1.1).mp even⟩
  · rintro ⟨hn,even⟩
    obtain ⟨i,hi,rfl⟩ := (ef ω n).mp hn
    exact (image_member_l e ei ef).mpr ((base.2.2 i).mpr
      ⟨hi,(image_even_l hM hN e ei ef base.1.1).mpr even⟩)

theoremₛ Ao_game_d.image_l (ad : AD_d J) (game : Ao_game_d I ω S B X γ p F D f W) :
    Ao_game_d J (e ω) (e S) (e B) (e X) (e γ) (e p) (e F) (e D) (e f) (e W) := by
  obtain ⟨ord,⟨a,ha⟩,onto,hist,runs,cont,pre⟩ := game
  obtain ⟨_,bound,size⟩ := ao_bound_l hM base.1 ord onto
  exact ⟨(image_ordinal_kp_iff_l e ei ef (ZF.modelsKP hM) (ZF.modelsKP hN)).mp ord,
    ⟨e a,(image_member_l e ei ef).mpr ha⟩,onto.image_l hM hN e ei ef,
    image_fseq_l hM hN e ei ef base.1.1 space.1 hist,
    bound.runs_l hM hN e ei ef space ad size runs,cont.image_l hM hN e ei ef,pre.image_l hM hN e ei ef cont.1⟩

theoremₛ Ao_det_d.pull_l (ad : AD_d J)
    (det : Ao_det_d J (e ω) (e S) (e B) (e V) (e X)) : Ao_det_d I ω S B V X := by
  intro γ p F D f W game
  have moved := game.image_l hM hN e ei ef base space ad
  obtain ⟨ord,_,onto,hist,runs,_⟩ := game
  obtain ⟨_,bound,size⟩ := ao_bound_l hM base.1 ord onto
  have pull (b) (σ) (win : Cg_win_d J b (e ω) (e γ) (e F) (e V) (e D) (e W) σ) :
      ∃ τ, Cg_win_d I b ω γ F V D W τ := by
    obtain ⟨τ,fn,rfl⟩ := bound.function_pull_l hM hN e ei ef space ad (bound.finite_l hM size hist) size win.1
    refine ⟨τ,fn,fun x hx follows => ?_⟩
    have result := win.2 (e x) ((image_member_l e ei ef).mpr hx)
      ((image_follows_l hM hN e ei ef ((runs x).mp hx).1.1).mpr follows)
    cases b with
    | true => exact (image_member_l e ei ef).mp result
    | false => exact fun h => result ((image_member_l e ei ef).mpr h)
  exact (det _ _ _ _ _ _ moved).imp (fun ⟨σ,w⟩ => pull true σ w) (fun ⟨σ,w⟩ => pull false σ w)

end YesMetaZFC.SetTheory.Descriptive
