import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveTransport

/-! # 商上参数支撑的正像与原像

收集每个商点的全部合法表示。参数支撑避开略过的区间时，
先取该参数的原像，再在原定义域上计算相同程序，就得到实际原像代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω η B j θ T V a W Y P S H D p i l f g b : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_rep_support_d / dj_rep_support_m (η W P n Ξ j F B S y p) in M using e :=
  ⟪∃ v ∈ η, Formula.satisfies_isLimitOrdinal_iff(v) ∧ ∃ δ, rd_entry0_sat_l(v,δ,j) ∧
    ∃ ξ ∈ δ, ∃ f ∈ Ξ, Dj_output_d(F,B,f,ξ,y) ∧
      ∃ A x, Dj_rep_param_d(W,P,n,v,f,A,x) ∧ rd_entry0_sat_l(x,p,S)⟫

def Dj_quot_support_d {k : M.Models KP} (h : Dj_active_lift_m k ω η B j θ V W Y P)
    (S D : M.Domain) : Prop :=
  ∀ y p, Rd_entry_d y p D ↔ ∃ s : Dj_site_m h.target, ∃ f A x, M.mem f s.W ∧
    Dj_output_d h.target.F h.target.B f s.ξ y ∧ Dj_rep_param_d W P h.n s.v f A x ∧ Rd_entry_d x p S

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Dj_active_lift_m k ω η B j θ V W Y P) (gap : Dj_active_gap_d η B θ T V a W Y)
  (sys : Fs_system_d k ω θ T H S)
include h

theoremₛ Dj_active_lift_m.support_l (sys : Fs_system_d k ω θ T H S) :
    ∃ D, Dj_quot_support_d h S D := by
  let F := h.target.F
  let J := h.target.B
  let n := h.n
  let Ξ := h.Ξ
  obtainₛ Q,pow := ⟪𝒫(θ)⟫
  let L := h.target.U
  obtainₛ U,join := ⟪L ∪ Q⟫
  obtainₛ D,_rel,read := ⟪y,p ∈ U | Dj_rep_support_d(η,W,P,n,Ξ,j,F,J,S,y,p)⟫ using I
  refine ⟨D,fun y p => (read y p).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,v,ve,lv,δ,vd,ξ,xd,u,ua,out,A,x,key,xp⟩
    obtain_dep ⟨e,G,w⟩ := h.target.family.window ve lv
    have eq := h.target.family.inject.1.1.2 v δ e vd w.move
    subst e
    exact ⟨⟨v,δ,G,ξ,ve,lv,w,xd⟩,u,A,x,(w.pool u).mpr ⟨key.2.1,ua⟩,out,key,xp⟩
  · rintro ⟨s,u,A,x,uw,out,key,xp⟩
    exact ⟨(join y).mpr (.inl (h.target.value_l Z s out)),
      (join p).mpr (.inr ((pow p).mpr (sys.finite xp).2.2)),
      s.v,s.low,s.limit,s.δ,s.win.move,s.ξ,s.coord,u,((s.win.pool u).mp uw).2,out,A,x,key,xp⟩

namespace Dj_quot_support_d
variable (code : Dj_quot_support_d h S D)
include code

include gap sys in
theoremₛ total_l (y : M.Domain) (yu : M.mem y h.target.U) : ∃ p, Rd_entry_d y p D := by
  obtain_dep ⟨s,u,uw,out⟩ := h.target.onto_l Z yu
  obtain ⟨fn,fa⟩ := (s.win.pool u).mp uw
  obtain_dep ⟨A,x,key⟩ := h.param_l Z fa fn
  have xt := gap.inside x ((ja_step_spec_l (ZF.models_kpi_l Z) gap.step).2.1 x key.1)
  obtain_dep ⟨p,xp⟩ := sys.total x xt
  exact ⟨p,(code y p).mpr ⟨s,u,A,x,uw,out,key,xp⟩⟩

include sys in
theoremₛ finite_l {y} (yp : Rd_entry_d y p D) :
    M.mem y h.target.U ∧ Finite_d I ω p ∧ M.MemberSubset p θ := by
  obtain_dep ⟨s,_,_,_,_,out,_,xp⟩ := (code y p).mp yp
  exact ⟨h.target.value_l Z s out,(sys.finite xp).2⟩

include gap in
theoremₛ action_l (m : Dj_base_d k θ T V θ T V g) (fix : ∀ z, M.mem z η → Rd_entry_d z z g)
    (act : Fs_action_d k θ T S i l f g)
    (q : Dj_shift_quot_d η W h.Ξ j h.target.F h.target.B h.target.U g b) :
    Fs_action_d k θ h.target.U D i l f b := by
  have e := h.shift_l Z gap m fix
  refine ⟨act.shift,q.1,?_,?_,?_⟩
  · intro y p z yp yz
    obtain_dep ⟨s,u,A,x,uw,out,key,xp⟩ := (code y p).mp yp
    obtain_dep ⟨v,vw,uv,vz⟩ := e.represent_l Z h.target q s uw out yz
    obtain_dep ⟨w,_,xw⟩ := e.inject.1.2.2 x (e.sub x key.1)
    obtain_dep ⟨r,wr,pr⟩ := act.push xp xw
    exact ⟨r,(code z r).mpr ⟨s,v,A,w,vw,vz,h.push_l Z gap m fix s.low key xw uv,wr⟩,pr⟩
  · intro z r zr avoid
    obtain_dep ⟨s,v,A,w,vw,vz,key,wr⟩ := (code z r).mp zr
    obtain_dep ⟨x,p,xp,xw,pr⟩ := act.pull wr avoid
    obtain_dep ⟨u,ua,src,uv⟩ := h.pull_l Z gap m fix s.low key xw
    have uw := (s.win.pool u).mpr ⟨src.2.1,ua⟩
    obtain_dep ⟨y,_,uy⟩ := h.target.total_l Z s uw
    have yz := (q.2 y z).mpr ⟨s.v,s.low,s.δ,s.win.move,s.ξ,s.coord,u,ua,v,
      ((s.win.pool v).mp vw).2,src.2.1,key.2.1,uv,uy,vz⟩
    exact ⟨y,p,(code y p).mpr ⟨s,u,A,x,uw,uy,src,xp⟩,yz,pr⟩
  · intro y p yp fixed
    obtain_dep ⟨s,u,A,x,uw,out,key,xp⟩ := (code y p).mp yp
    have ua := ((s.win.pool u).mp uw).2
    obtain_dep ⟨v,_,uv⟩ := e.inject.1.2.2 u (e.stock _ ua)
    have eq := h.unique_l Z (h.push_l Z gap m fix s.low key (act.fixed xp fixed) uv) key
    subst v
    exact (q.2 y y).mpr ⟨s.v,s.low,s.δ,s.win.move,s.ξ,s.coord,u,ua,u,ua,
      key.2.1,key.2.1,uv,out,out⟩

end Dj_quot_support_d
end YesMetaZFC.SetTheory.InnerModel
