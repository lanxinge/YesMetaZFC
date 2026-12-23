import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePullback

/-! # 从首次缺表到高次真值截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d f g i x A V n t h H D v α β m B Q : M.Domain}
variable {T G ρ σ τ θ K : M.Domain}

/-- 高次图用第 m 行整表作一次查询。分离查询真值时读取其下一行。
只要求后者在 d 上有所有参数的完整表。 -/
structure Rg_stage_d (l : M.Models KP) (ω c X θ m D σ d : M.Domain) : Prop where
  layer : Rg_level_d l ω c X θ m D σ
  previous : Rth_above_d l ω c X θ ω m
  next : ∃ G, Rth_next_d l ω c X θ D σ G ∧ Rth_full_d X G d

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 从实际首次缺表级读出作用次数。n ≥ 2 时直接保留它的两个内部前驱，
无需选取一个外部自然数代表 n。 -/
theoremₛ Rth_drop_d.stage_l (hw : M.IsOmega ω) (wd : M.mem ω d)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ht : Ra_height_d θ X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (drop : Rth_drop_d k ω c X θ d n G ρ) :
    Num_d 0 n ∨ Num_d 1 n ∨
      ∃ i m D σ, M.SuccessorOf n i ∧ M.SuccessorOf i m ∧ Rg_stage_d k ω c X θ m D σ d := by
  rcases drop.1.unfold_l.2.2 with ⟨empty,_⟩ | ⟨i,inn,Q,τ,ni,high,_⟩
  · exact .inl empty
  rcases high.unfold_l.2.2 with ⟨zero,_⟩ | ⟨m,mi,D,σ,im,low,next⟩
  · exact .inr (.inl ⟨i,zero,ni⟩)
  have mn := (hw.members_areOrdinals k n drop.1.unfold_l.1).transitive _ inn _ mi
  have full := high.unfold_l.2.1.2 _ (drop.2.2 _ inn _ _ high)
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have earlier : Rth_above_d k ω c X θ ω m := by
    intro j jm T τ lev
    have jn := (hw.members_areOrdinals k n drop.1.unfold_l.1).transitive _ mn _ jm
    exact (lev.unfold_l.2.1.ordinal_l ot).transitive _ (drop.2.2 _ jn _ _ lev) _ wd
  have ws := (low.unfold_l.2.1.ordinal_l ot).transitive _ (drop.2.2 _ mn _ _ low) _ wd
  exact .inr (.inr ⟨i,m,D,σ,ni,im,low.layer_l Z hw oa lx ht hs cl old earlier ws,earlier,Q,next,full⟩)

/-- 用投射给出的低域分离，把给定高次关系在低域上的截面收回低层。 -/
theoremₛ Rg_stage_d.cut_l (hw : M.IsOmega ω)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (stage : Rg_stage_d k ω c X θ m D σ d)
    (lim : M.IsLimitOrdinal β) (lh : Ja_value_d A β H) (hh : Ra_height_d β H)
    (db : M.mem d β) (size : Ra_local_size_d d β H) (cut : Ra_power_cut_d A β H d α X)
    {Φ : M.Domain → Prop} (th : M.mem T H)
    (test : Rg_def_d hs D σ (n := 1) (fun v => Φ (v 0))) :
    ∃ Q, M.mem Q H ∧ ∀ t, M.mem t Q ↔ M.mem t T ∧ Φ t := by
  have oa := cut.ordinal
  have lx := cut.level
  haveₛ⟨_,_,_,_,_,height,vx⟩ := stage.layer.initial
  have sx : M.MemberSubset σ X := fun i h => vx _ ((height i).mp h).1
  haveₛ⟨_,next,full⟩ := stage.next
  haveₛ⟨V,f,_,tv,tv',fh,code⟩ := ja_container_l Z hw lim lh hh db size th
  have dh := ((hh _).mp db).1
  haveₛ⟨g,gh,inj⟩ := ja_restrict_injection_l Z lim.1 lh fh th dh code (tv _ tv')
  exact test.pullback_l Z hw oa lx hs cl sx next full (lim.1.mem db) lim.1 lh dh
    (ja_value_mono_l K cut.above lh cut.level) cut.old th gh inj

end YesMetaZFC.SetTheory.InnerModel
