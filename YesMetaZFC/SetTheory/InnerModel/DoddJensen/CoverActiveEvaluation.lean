import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveIterable

/-! # 活动层上零级求值的保持

低一级代表可直接对其逐点值调用本级以下的所有无参数函数。
零级解释器对常值保持依靠 Σ₁ 初等性，对任意代表则用同支撑的逐点执行。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B j θ V W Y P m F G A c R U Y' P' : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_match_d / dj_match_m (η W Ξ j D H g n m F G) in M using e :=
  ⟪Ra_comm_d(g,F,G) ∧ (m ∈ n → Dj_tracks_d(η,W,Ξ,j,D,H,F,G))⟫

namespace Dj_active_lift_m
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Dj_active_lift_m k ω η B j θ V W Y P)
local_alias "Match" => Dj_match_d η W h.Ξ j h.target.F h.target.B h.target.g h.n
include h

theoremₛ map_l (eq : A = h.predicate) (s : Spred_d I c h.target.U A R) :
    Spred_s1map_d I h.c h.R c R h.target.g h.model.1 s.1 := by
  subst A
  obtain_dep ⟨_,_,_,_,src,dst,emb⟩ := h.lift.map
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 h.model src
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 s dst
  exact emb

theoremₛ truth_l (mn : M.mem m h.n) (eq : A = h.predicate) (s : Spred_d I c h.target.U A R) :
    Dj_pred_los_d h.target h.model s := by
  subst A
  rcases h.reps with ⟨zero,_⟩ | ⟨_,_,_,_,_,dst,los⟩
  · exact (zero m mn).elim
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 s dst
  exact los

private theoremₛ call_of_l (mn : M.mem m h.n)
    (op : ∀ ⦃l⦄, M.SuccessorOf h.n l → ∀ f, Ra_calc_d W P l f →
      ∃ g, Ra_calc_d W P l g ∧ ∀ i, M.mem i W → Rd_entry_d (f i) (g i) F) :
    Dj_callable_d h.target F := by
  rcases h.reps with ⟨zero,_⟩ | ⟨l,step,s,_⟩
  · exact (zero m mn).elim
  intro a x
  let t := h.toRa_measured_m
  obtain_dep ⟨f,cf,read⟩ := s.program_l Z t ((a.win.pool _).mp x.member).2
  obtain_dep ⟨g,cg,apply⟩ := op step f cf
  obtain_dep ⟨u,ua,fn,row⟩ := s.realize_l Z t (h.target.family.inside _ a.low) cg
  have uw := (a.win.pool u).mpr ⟨fn,ua⟩
  obtain_dep ⟨y,_,out⟩ := h.target.total_l Z a uw
  refine ⟨⟨u,y,uw,out⟩,?_⟩
  intro i iv p q ip iq
  have eq := (fn0_function_l k fn).1.2 i _ _ (row i iv) iq
  exact read ip ▸ eq ▸ apply i (a.inside_l Z iv)

theoremₛ call_l (mn : M.mem m h.n) (mf : Rd_entry_d m F P) : Dj_callable_d h.target F := by
  refine h.call_of_l Z mn ?_
  intro l step f cf
  have lf : Rd_entry_d l F P := by
    rcases (step m).mp mn with ml | eq
    · have lw := (h.omega.isOrdinal k).transitive h.n h.degree.1 l step.predecessor_mem
      exact h.ops.lift_l mf lw ml
    · exact Z.1.eq_of_same_members m l eq ▸ mf
  exact cf.map_l Z h.toRa_measured_m lf

private theoremₛ native_l (mn : M.mem m h.n) : Dj_callable_d h.target h.G := by
  let t := h.toRa_measured_m
  have b := t.base_l Z
  obtain_dep ⟨p,pw,read⟩ := ra_call_program_l k b h.base.functions_l.1
  refine fun {_} x => h.call_of_l Z mn (F := h.G) ?_ x
  intro l _ f cf
  obtain_dep ⟨g,cg,run⟩ := t.run_l Z cf pw
  refine ⟨g,cg,fun i iw => ?_⟩
  obtain_dep ⟨x,_,ix⟩ := h.base.functions_l.1.2.2 _ (cf.into_l Z t iw)
  exact (read _ _ ix).unique_l Z b.trans b.closed h.base.functions_l.1 (run i iw) ▸ ix

variable (u : Ra_measured_m k ω θ U h.target.U Y' P') (eq : u.V = h.predicate)
include u eq

theoremₛ evaluator_l (m : M.Domain) : Match m h.H u.H := by
  have map := h.map_l Z eq u.model
  have b := u.base_l Z
  have first := h.base.zero_l h.zero
  have last := u.base.zero_l u.zero
  constructor
  · have comm := map.sw_flag_l Z h.old h.layer u.old u.layer h.rank h.order u.rank u.order
      h.model u.model first last
    exact (map.s0_l I).tm_graph_l Z h.model u.model (h.target.base_l Z).trans b.trans b.closed
      last.1 comm h.base.unfold_l.2.1 u.base.unfold_l.2.1
  · intro mn
    have law := h.truth_l Z mn eq u.model
    have track := law.flag_l Z h.rank h.order u.old u.layer u.rank u.order first last
    exact track.evaluator_l Z law (h.native_l Z mn) first.1 last.1 h.base.unfold_l.2.1 u.base.unfold_l.2.1

end Dj_active_lift_m
end YesMetaZFC.SetTheory.InnerModel
