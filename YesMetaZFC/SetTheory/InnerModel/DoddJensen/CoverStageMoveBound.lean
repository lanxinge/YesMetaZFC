import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveCopy

/-! # 移动图的初段界与低码回读

在同一 club 谓词下用序数单调性决定初段方向。末端上界来自
原缺口中的特定 κ 或 κ² 码；只在真正没有该码的分支使用。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {θ A G B N F a b x y : M.Domain}

theoremₛ Dj_shift_d.level_order_l (s : Dj_shift_d Z κ θ A G θ B N m)
    (src : Dj_stage_d θ A G) (dst : Dj_stage_d θ B N)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (la : Ja_value_d F a A) (lb : Ja_value_d F b B)
    (ca : Ra_cut_d F A G) (cb : Ra_cut_d F B N) : M.MemberSubset a b := by
  rcases KP.ordinal_trichotomy_l k oa ob with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact ob.transitive a lt
  have ba := ja_value_mem_l K gt lb la
  have ta := ja_value_trans_l K la
  have tb := ja_value_trans_l K lb
  obtain_dep ⟨c,R,d',S,sx,sy,e⟩ := s.elementary_l Z src dst (fun z h => (ca.1 z h).1)
    (fun z h => (cb.1 z h).1)
  have g := e.s0_l I
  obtain_dep ⟨ξ,ξa,mem⟩ := ja_ordinal_part_l Z oa la ba
  obtain_dep ⟨η,oη,mem'⟩ := KP.ordinal_part_l k tb
  have oe : ξ = η := Z.1.eq_of_same_members ξ η (fun t => (mem t).trans (mem' t).symm)
  have oξ := oe.symm ▸ oη
  obtain_dep ⟨u,ub,ξu⟩ := g.inject.1.2.2 ξ ξa
  have h := (mem u).mpr ⟨ub,(g.ordinal_l k sx sy ta tb ξu).mp oξ⟩
  rcases g.ordinal_progress_l Z sx sy ta tb oξ ξu with e | le
  · exact (KP.mem_irrefl_d k ξ (e.symm ▸ h)).elim
  · exact (KP.mem_irrefl_d k ξ (oξ.transitive u h ξ le)).elim

theoremₛ Dj_iterate_d.low_code_l {i} (u : Dj_iterate_d k δ H W i θ A G)
    (dt : M.mem δ θ) (od : M.IsOrdinal δ) (kd : M.mem κ δ) (p : Ra_bounded_d κ x) :
    M.mem x H ↔ M.mem x A := by
  obtainₛ Q, sq := ⟪δ ×ₖ δ⟫
  rcases (ra_bounded_iff_l sq).mp (p.mono_l (od.transitive κ kd)) with unary | binary
  · exact u.subsets_l Z unary
  · exact ⟨u.relation_forward_l Z dt sq binary,u.relation_back_l Z sq binary⟩

theoremₛ Dj_shift_d.move_bound_l {J U P R c}
    (hw : M.IsOmega ω) (wh : M.MemberSubset W H) (vt : M.MemberSubset V T)
    (s : Dj_shift_d Z κ δ H W d T V m) (kd : M.mem κ δ) (dd : M.mem δ d)
    (mv : Rd_entry_d κ δ m) (dt : M.mem d θ) (ot : M.IsOrdinal θ)
    (u : Dj_iterate_d k δ H W θ θ A G) (v : Dj_iterate_d k d T V θ θ B N)
    (u' : Dj_iterate_d k δ J U θ θ P R)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
    (la : Ja_value_d F a A) (lb : Ja_value_d F b B) (lc : Ja_value_d F c P)
    (ca : Ra_cut_d F A G) (cb : Ra_cut_d F B N) (cr : Ra_cut_d F P R)
    (xj : M.mem x J) (bd : Ra_bounded_d κ x) (xt : ¬ M.mem x T) :
    (∃ p t g, Dj_shift_d Z δ δ H W θ A G p ∧ Dj_shift_d Z d d T V θ B N t ∧
      Dj_copy_square_d m p t g ∧ Dj_shift_d Z κ θ A G θ B N g ∧ Rd_entry_d κ δ g) ∧
    M.MemberSubset a b ∧ M.mem b c ∧ Dj_initial_d A G B N ∧
    Dj_initial_d B N P R ∧ M.mem B P ∧ M.mem x P ∧ ¬ M.mem x B := by
  have od := ot.mem dt
  have od' := od.mem dd
  have kt := od.transitive δ dd κ kd
  have xp := (u'.low_code_l Z (ot.transitive d dt δ dd) od' kd bd).mp xj
  have xb : ¬ M.mem x B := fun h => xt ((v.low_code_l Z dt od kt bd).mpr h)
  have bc : M.mem b c := by
    rcases KP.ordinal_trichotomy_l k ob oc with eq | lt | gt
    · exact (xb (ja_value_mono_l K (eq ▸ fun _ h => h) lc lb x xp)).elim
    · exact lt
    · exact (xb (ja_value_mono_l K (ob.transitive c gt) lc lb x xp)).elim
  obtain_dep ⟨p,t,g,s₀,s₁,sq,s₂,kg⟩ := s.move_copy_l Z hw wh vt kd dd mv u v
  have ab := s₂.level_order_l Z u.stage_l v.stage_l oa ob la lb ca cb
  exact ⟨⟨p,t,g,s₀,s₁,sq,s₂,kg⟩,ab,bc,dj_initial_of_cut_l Z oa ob ab la lb ca cb,
    dj_initial_of_cut_l Z ob oc (oc.transitive b bc) lb lc cb cr,ja_value_mem_l K bc lb lc,xp,xb⟩

end YesMetaZFC.SetTheory.InnerModel
