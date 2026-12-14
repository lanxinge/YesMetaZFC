import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageOrbit

/-! # 首次完整低部层：每个小编号段同时落在一张真实历史中

若一段已经容纳了全部低部子集，便违背首次性和幂集的大小。选段外的一
个低部子集，把它的见证缩小、正规迭代到 δ。比较层有同一个 club 谓词，
因而包含整段。这里不把 K 中的正则性和高共尾度搬到背景；只搬每次实际
存在的迭代历史和有界段内对象的投影。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

theoremₛ Dj_relays_d.image_l {N : Structure.{v}} (l : N.Models KP) (k : M.Models KP)
    (ι : N.Domain → M.Domain) (ii : Function.Injective ι)
    (full : ∀ a y, M.mem y (ι a) ↔ ∃ b, N.mem b a ∧ ι b = y)
    {t B f : N.Domain} (s : Dj_relays_d l t B f) : Dj_relays_d k (ι t) (ι B) (ι f) := by
  have entry {g i j : N.Domain} := image_entry_iff_l ι ii full (KP.exists_pair l) k.1 i j g
  intro γ gt
  obtain_dep ⟨g,hg,rfl⟩ := (full t γ).mp gt
  obtain_dep ⟨G,H,⟨D,X,U,α,L,Q,V,h,tt⟩,early,hit⟩ := s g hg
  refine ⟨ι G,ι H,⟨ι D,ι X,ι U,ι α,ι L,ι Q,ι V,
    (dj_history0_iff_l k).mpr (((dj_history0_iff_l l).mp h).image_l l k ι ii full),
    entry.mp tt⟩,?_,?_⟩
  · intro i id'
    obtain_dep ⟨b,bt,rfl⟩ := (full t i).mp id'
    obtain_dep ⟨a,at',ba,sub⟩ := early b bt
    exact ⟨ι a,(image_member_l ι ii full).mpr at',entry.mp ba,KP.kp_sub_image_l ι full sub⟩
  · intro y yy j jg yj
    obtain_dep ⟨x,xb,rfl⟩ := (full B y).mp yy
    obtain_dep ⟨z,zg,rfl⟩ := (full g j).mp jg
    obtain_dep ⟨a,at',q,w,leg,wx⟩ := hit x xb z zg (entry.mpr yj)
    exact ⟨ι a,(image_member_l ι ii full).mpr at',ι q,ι w,
      (it_map_image_l l k ι ii full).mp leg,entry.mp wx⟩

variable {ω κ δ F P b Y V e : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_low_level_d.relays_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (next : M.IsHartogsNumber I δ κ) (club : Oc_club_filter_d δ F)
    (big : ¬ M.CardinalLessOrEqual I P κ) (low : Dj_low_level_d k κ δ F P b Y V)
    (num : M.IsSetInjectionFromTo I e Y δ) : Dj_relays_d k δ Y e := by
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have kd := (next.2 κ inf.1.1).mpr self
  have wd := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have reg := ZFC.hartogs_regular_l I C hw inf next
  intro γ gd
  obtainₛ A,sep := ⟪x ∈ Y | ∃ t ∈ γ, rd_entry0_sat_l(x,t,e)⟫
  have sub : M.MemberSubset A Y := fun x h => ((sep x).mp h).1
  obtainₛ p,part := ⟪e ↾ A⟫ using I
  have fp := part.isSetFunctionFromTo num.1 sub
  have ag : M.IsSetInjectionFromTo I p A γ := by
    refine ⟨⟨fp.1,fp.2.1,?_⟩,fun x y z xz yz =>
      num.2 x y z ((part.2 x z).mp xz).2 ((part.2 y z).mp yz).2⟩
    intro x hx
    obtain_dep ⟨_,t,tg,xt⟩ := (sep x).mp hx
    exact ⟨t,tg,(part.2 x t).mpr ⟨hx,xt⟩⟩
  obtain_dep ⟨_,gv⟩ := (next.2 γ (next.1.mem gd)).mp gd
  have sm := ZF.exists_compositionInjection Z I ag gv
  obtain_dep ⟨c,T,cb,lt,cover⟩ := (low.high_l C).toRa_high_d.bound_l C inf.1.1 sm sub
  obtain_dep ⟨B,sv,all⟩ := low.small c cb T lt
  have out : ∃ x, M.mem x P ∧ ¬ M.mem x T := by
    apply Classical.byContradiction
    intro no
    apply big
    have pb : M.MemberSubset P B := fun x xp =>
      all x ((low.power x).mp xp).1 (Classical.byContradiction fun nt => no ⟨x,xp,nt⟩)
    obtainₛ _,inc := ⟪P ↪ B⟫ using I via pb
    obtain_dep ⟨_,f⟩ := sv
    exact ZF.exists_compositionInjection Z I inc f
  obtain_dep ⟨x,xp,nt⟩ := out
  obtain_dep ⟨xk,xlow⟩ := (low.power x).mp xp
  obtain_dep ⟨E,D,U,H,q,rank,xb,xh⟩ := (dj_lower_iff_l Z low.iterable).mp xlow
  obtain_dep ⟨theta,L,W,_,_,kl,_,step,_⟩ := dj_compare_l Z inf.1.1 q q
  have xl := (step.low_rank_l Z (.inr rfl) rank x xh).mp xb
  obtain_dep ⟨d,J,R,m,dk,xa,s,r,ks,gen⟩ :=
    (step.iterable_l Z q).ordinal_subset_mouse_l Z hw kl xl xk
  have size := gen.2.2.2.bound_l C hw inf (ZF.infinite_insert_l I Z hw inf self (a := κ)
    (fun i => (ks i).trans (or_congr_right ⟨Z.1.eq_of_same_members i κ,
      fun eq => eq ▸ fun _ => Iff.rfl⟩)))
  obtain_dep ⟨N,_,move,_,_,a,oa,ln⟩ := m.2.1.regular_iterate_l C hw reg wd kd size club
  have xn := (move.subsets_l Z
    (fun i hi => (m.2.1.stage_l Z).ordinal.transitive κ dk i (xk i hi))).mp xa
  have ca : M.mem c a := by
    have oc := low.limit.1.mem cb
    rcases KP.ordinal_trichotomy_l k oc oa with eq | lt' | gt
    · exact (nt (ja_value_mono_l K (eq ▸ fun _ h => h) ln lt x xn)).elim
    · exact lt'
    exact (nt (ja_value_mono_l K (oc.transitive a gt) ln lt x xn)).elim
  obtain_dep ⟨α,L',Q,G,H',W',d',R',_,hist,at'⟩ := move
  refine ⟨G,H',((dj_history0_iff_l k).mp hist).relay_l Z m.2.1 reg.isLimitOrdinal at' ?_⟩
  intro y yy t tg yt
  exact ja_value_mono_l K (oa.transitive c ca) lt ln y
    (cover y ((sep y).mpr ⟨yy,t,tg,yt⟩))

end YesMetaZFC.SetTheory.InnerModel
