import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveSampleTruth

/-! # 活动提升保持首个检测等级

归纳命题在每个较低等级上同时保留逐点交换和常值交换。
升到首个检测等级后只需后者。级内任意有限次的 Q、R 调用都由
同一个新点判定引理处理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω θ L V W F G η B j Y P U Y' P' F' G' m T : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_matched_d / dj_matched_m (η W Ξ j D H g n P m F) in M using e :=
  ⟪(m ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(m,n)) →
    ∃ G, rd_entry0_sat_l(m,G,P) ∧ Dj_match_d(η,W,Ξ,j,D,H,g,n,m,F,G)⟫

namespace Dj_regular_lift_d
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_active_lift_m k ω η B j θ V W Y P} (r : Dj_regular_lift_d L h)
  (u : Ra_measured_m k ω θ U h.target.U Y' P') (eq : u.V = h.predicate)
  (pos : M.MemberSubset V L) (pos' : M.MemberSubset U L)
local_alias "Match" => Dj_match_d η W h.Ξ j h.target.F h.target.B h.target.g h.n
include r u eq pos pos'

private theoremₛ sample_l {ret} (mf : Rd_entry_d m F P) (mf' : Rd_entry_d m F' P')
    (same : Match m F F') (gn : Fn0_d W W G) (gn' : Fn0_d h.target.U h.target.U G')
    (src : Dj_sampled_d ret V W F G) (dst : Dj_sampled_d ret U h.target.U F' G') :
    Match m G G' :=
  ⟨r.sample_comm_l C src dst pos pos' (h.toRa_measured_m.bound_l Z mf) (u.bound_l Z mf') gn same.1,
    fun mn => r.sample_tracks_l C u eq src dst pos pos' mf mn (same.2 mn) gn'⟩

variable (st : Dj_stage_d θ T V) (yt : M.MemberSubset Y T) (st' : Dj_stage_d θ Y' U)
include st yt st'

theoremₛ preserve_l (mf : Rd_entry_d m F P) (low : M.mem m h.n ∨ m = h.n) :
    ∃ G, Rd_entry_d m G P' ∧ Match m F G := by
  let t := h.toRa_measured_m
  let p := h.target
  let Ξ := h.Ξ
  let D := p.F
  let H := p.B
  let g := p.g
  let n := h.n
  have wt := yt _ (t.inside_l Z)
  have b := t.base_l Z
  have b' := u.base_l Z
  let Good := Dj_matched_d η W Ξ j D H g n P'
  suffices Good m F from this low
  apply h.ops.induction_l Good ?_ ?_ mf
  · obtainₛ Q,_rel,read := ⟪i,f ∈ Y | rd_entry0_sat_l(i,f,P) ∧ Dj_matched_d(η,W,Ξ,j,D,H,g,n,P',i,f)⟫
      using I
    refine ⟨Q,fun i f => (read i f).trans ⟨fun v => v.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,fy,_⟩ := h.ops.bound_l v.1
    exact ⟨(ja_step_spec_l K h.step).2.1 _ (b.trans _ h.index _ iw),fy,v⟩
  intro Q read i f row rule le
  have iw := (h.ops.bound_l row).1
  have prev {l} (li : M.mem l i) : M.mem l h.n :=
    le.elim (fun lt => (h.omega.members_areOrdinals k h.n h.degree.1).transitive i lt l li)
      (fun e => show M.mem l n from e ▸ li)
  rcases rule with rfl | id | left | right | ⟨A,at',a,op⟩ | ⟨l,li,old⟩
  · exact ⟨u.H,u.eval_l Z iw,h.evaluator_l Z u eq i⟩
  · obtain_dep ⟨G,ig,defG⟩ := u.identity_l Z iw
    obtain ⟨comm,tr⟩ := p.identity_l Z id ⟨u.bound_l Z ig,defG⟩
    exact ⟨G,ig,comm,fun _ => tr⟩
  · obtain_dep ⟨G,ig,defG⟩ := u.coord_l Z iw true
    obtain ⟨comm,tr⟩ := p.coordinate_l Z left defG
    exact ⟨G,ig,comm,fun _ => tr⟩
  · obtain_dep ⟨G,ig,defG⟩ := u.coord_l Z iw false
    obtain ⟨comm,tr⟩ := p.coordinate_l Z right defG
    exact ⟨G,ig,comm,fun _ => tr⟩
  · obtain ⟨ia,good⟩ := (read i A).mp a
    obtain_dep ⟨A',ia',same⟩ := good le
    have fn := t.bound_l Z ia
    have fn' := u.bound_l Z ia'
    have at₂ := u.mem_l Z ia'
    rcases op with q | ret | ⟨B,_,bb,op⟩
    · obtain_dep ⟨G,ig,q'⟩ := u.quant_l Z ia'
      exact ⟨G,ig,r.sample_l C u eq pos pos' ia ia' same q.1 q'.1
        (q.sample_l Z st wt (yt _ at') fn b.trans) (q'.sample_l Z st' (u.inside_l Z) at₂ fn' b'.trans)⟩
    · obtain_dep ⟨G,ig,r'⟩ := u.return_l Z ia'
      exact ⟨G,ig,r.sample_l C u eq pos pos' ia ia' same ret.1 r'.1
        (ret.sample_l Z st wt (yt _ at') fn b.closed h.tall)
        (r'.sample_l Z st' (u.inside_l Z) at₂ fn' b'.closed u.tall)⟩
    · obtain ⟨ib,right⟩ := (read i B).mp bb
      obtain_dep ⟨B',ib',second⟩ := right le
      rcases op with zip | comp
      · obtain_dep ⟨G,ig,zip'⟩ := u.zip_l Z ia' ib'
        exact ⟨G,ig,h.pair_l Z ia ib same second fn' (u.bound_l Z ib') (u.bound_l Z ig) zip zip'⟩
      · obtain_dep ⟨G,ig,comp'⟩ := u.comp_l Z ia' ib'
        exact ⟨G,ig,h.compose_l Z ia ib same second fn' (u.bound_l Z ib') (u.bound_l Z ig) comp comp'⟩
  · rcases old with lift | ⟨A,_,a,min⟩
    · obtain_dep ⟨G,lg,comm,tr⟩ := ((read l f).mp lift).2 (.inl (prev li))
      exact ⟨G,u.ops.lift_l lg iw li,comm,fun _ => tr (prev li)⟩
    · obtain ⟨la,good⟩ := (read l A).mp a
      obtain_dep ⟨A',la',same⟩ := good (.inl (prev li))
      obtain_dep ⟨G,ig,min'⟩ := u.minimum_l Z la' iw li
      exact ⟨G,ig,h.minimum_l Z u eq (prev li) la la' same min min'⟩

end Dj_regular_lift_d
end YesMetaZFC.SetTheory.InnerModel
