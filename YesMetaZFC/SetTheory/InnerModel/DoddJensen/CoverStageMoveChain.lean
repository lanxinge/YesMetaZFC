import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveBound

/-! # 首缺口前后和长超幂的三路统一比较

不假设移动后的 d 在背景中正则，也不要求目标 T 已有任何给定大小。
取三个载体的共同传递上界，在更大的同一正则点上比较。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d J U x : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_move_regular_l (wd : M.mem ω d) (ord : M.IsOrdinal d)
    (tr : M.TransitiveSet T) (dt : M.mem d T) (H J : M.Domain) :
    ∃ θ μ F, M.mem ω θ ∧ M.mem d θ ∧ M.mem μ θ ∧ M.IsRegularCardinal I θ ∧
      Oc_club_filter_d θ F ∧ M.CardinalLessOrEqual I H μ ∧
      M.CardinalLessOrEqual I T μ ∧ M.CardinalLessOrEqual I J μ := by
  obtainₛ A, ca := ⟪{H, J}⟫
  obtainₛ B, cb := ⟪A ∪ {T}⟫
  obtain_dep ⟨X,tx,bx⟩ := KPi.transitive_cover_l K B
  obtain_dep ⟨μ,cm,eq⟩ := ZFC.cardinal_rep_l I C X
  obtain_dep ⟨_,fn⟩ := eq.symm Z I
  have bound y (sub : M.MemberSubset y X) : M.CardinalLessOrEqual I y μ := by
    obtainₛ _,inc := ⟪y ↪ X⟫ using I via sub
    exact ZF.exists_compositionInjection Z I inc fn.1
  have card y (yb : M.mem y B) := bound y (tx y (tx B bx y yb))
  have ts := tx T (tx B bx T ((cb T).mpr (.inr rfl)))
  have ds : M.MemberSubset d X := fun i hi => ts i (tr d dt i hi)
  have inf : M.IsInfiniteCardinal I ω μ := ⟨cm,bound ω (fun i hi => ds i (ord.transitive ω wd i hi))⟩
  obtain_dep ⟨θ,h⟩ := ZF.exists_hartogsNumber Z I μ
  obtain_dep ⟨F,club⟩ := oc_club_filter_exists_l Z θ
  exact ⟨θ,μ,F,(h.2 ω (hw.isOrdinal k)).mpr inf.2,(h.2 d ord).mpr (bound d ds),
    (h.2 μ cm.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h)),
    ZFC.hartogs_regular_l I C hw inf h,club,
    card H ((cb H).mpr (.inl ((ca H).mpr (.inl rfl)))),bound T ts,
    card J ((cb J).mpr (.inl ((ca J).mpr (.inr rfl))))⟩

theoremₛ Dj_shift_d.move_chain_l (wd : M.mem ω δ)
    (h : Dj_iterable_d k δ H W) (t : Dj_iterable_d k d T V) (l : Dj_iterable_d k δ J U)
    (wh : M.MemberSubset W H) (vt : M.MemberSubset V T)
    (s : Dj_shift_d Z κ δ H W d T V m)
    (kd : M.mem κ δ) (dd : M.mem δ d) (mv : Rd_entry_d κ δ m)
    (xj : M.mem x J) (bd : Ra_bounded_d κ x) (xt : ¬ M.mem x T) :
    ∃ θ F A G B N P R p q g, M.mem d θ ∧ M.IsRegularCardinal I θ ∧ Oc_club_filter_d θ F ∧
      Dj_iterate_d k δ H W θ θ A G ∧ Dj_iterate_d k d T V θ θ B N ∧
      Dj_iterate_d k δ J U θ θ P R ∧ Ra_cut_d F A G ∧ Ra_cut_d F B N ∧ Ra_cut_d F P R ∧
      Dj_shift_d Z δ δ H W θ A G p ∧ Dj_shift_d Z d d T V θ B N q ∧
      Dj_copy_square_d m p q g ∧ Dj_shift_d Z κ θ A G θ B N g ∧ Rd_entry_d κ δ g ∧
      Dj_initial_d A G B N ∧ Dj_initial_d B N P R ∧ M.mem B P ∧ M.mem x P ∧ ¬ M.mem x B ∧
      ∀ y, Ra_bounded_d δ y → (M.mem y H → M.mem y T) ∧ (M.mem y T → M.mem y J) := by
  have st := t.stage_l Z
  obtain_dep ⟨_,_,lt⟩ := st.level
  have od := st.ordinal
  obtain_dep ⟨θ,μ,F,wθ,dθ,mθ,r,cf,bh,bt,bj⟩ :=
    dj_move_regular_l C hw (od.transitive δ dd ω wd) od (ja_value_trans_l K lt) st.index H J
  obtain_dep ⟨A,G,u,_,ca,a,oa,la⟩ := h.regular_iterate_l C hw r wθ mθ bh cf
  obtain_dep ⟨B,N,v,_,cb,b,ob,lb⟩ := t.regular_iterate_l C hw r wθ mθ bt cf
  obtain_dep ⟨P,R,u',_,cr,c,oc,lc⟩ := l.regular_iterate_l C hw r wθ mθ bj cf
  obtain_dep ⟨⟨p,q,g,up,vq,sq,sh,kg⟩,ab,bc,ag,bn,bp,xp,xb⟩ :=
    s.move_bound_l Z hw wh vt kd dd mv dθ r.isCardinal.1 u v u' oa ob oc la lb lc ca cb cr xj bd xt
  refine ⟨θ,F,A,G,B,N,P,R,p,q,g,dθ,r,cf,u,v,u',ca,cb,cr,up,vq,sq,sh,kg,ag,bn,bp,xp,xb,?_⟩
  intro y yd
  have dθ' := r.isCardinal.1.transitive d dθ δ dd
  have low := v.low_code_l Z dθ od dd yd
  have same {L L' A' B'} (iter : Dj_iterate_d k δ L L' θ θ A' B') : M.mem y L ↔ M.mem y A' := by
    obtainₛ Q,sqq := ⟪δ ×ₖ δ⟫
    rcases (ra_bounded_iff_l sqq).mp yd with un | bi
    · exact iter.subsets_l Z un
    · exact ⟨iter.relation_forward_l Z dθ' sqq bi,iter.relation_back_l Z sqq bi⟩
  exact ⟨fun yh => low.mpr (ja_value_mono_l K ab la lb y ((same u).mp yh)),
    fun yt => (same u').mpr (ja_value_trans_l K lc B bp y (low.mp yt))⟩

end YesMetaZFC.SetTheory.InnerModel
