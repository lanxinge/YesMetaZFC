import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveShiftTruth

/-! # 代表的支撑只需计算一枚参数

零级直接以函数图作参数。正等级时以无参数图 F 和一个实参 x 表示
限制函数，支撑仅取 x 的支撑。指定 F、x 和定义域后，代表严格唯一。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B j θ T V a W Y P v f g F x y n m : M.Domain}

section
variable (e : Extensional M)

set_predicate Ra_section_graph_d / ra_section_graph_m (W F v x f) in M using e :=
  ⟪∀ i ∈ v, ∀ y ∈ W, rd_entry0_sat_l(i,y,f) → Ra_section_d(W,F,x,i,y)⟫

set_predicate Dj_rep_param_d / dj_rep_param_m (W P n v f F x) in M using e :=
  ⟪x ∈ W ∧ Fn0_d(v,W,f) ∧ ((num0_sat_l[0] (n) ∧ Formula.satisfies_extensionalEq_iff_eq(x,f)) ∨
    ∃ m ∈ n, KP.succ0_sat_l(n,m) ∧ rd_entry0_sat_l(m,F,P) ∧ Ra_section_graph_d(W,F,v,x,f))⟫

end

theoremₛ ra_section_graph_delta_l {r} (W F v x f : Term r) :
    (ra_section_graph_m W F v x f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (ra_section_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Ra_section_graph_d.unique_l (fn : Fn0_d W W F) (ff : Fn0_d v W f) (gg : Fn0_d v W g)
    (l : Ra_section_graph_d W F v x f) (r : Ra_section_graph_d W F v x g) : f = g := by
  apply ff.ext_l Z.1 gg
  intro i iv
  obtain_dep ⟨y,yw,iy⟩ := ff.2.1 i iv
  obtain_dep ⟨z,zw,iz⟩ := gg.2.1 i iv
  obtain_dep ⟨_,_,pair,edge⟩ := l i iv y yw iy
  exact ⟨y,iy,(Ra_section_d.read_l k fn pair edge).mp (r i iv z zw iz) ▸ iz⟩

namespace Dj_active_lift_m
variable (h : Dj_active_lift_m k ω η B j θ V W Y P)
include h

theoremₛ param_l (fa : M.mem f h.Ξ) (fn : Fn0_d v W f) :
    ∃ F x, Dj_rep_param_d W P h.n v f F x := by
  rcases h.reps with ⟨zero,eq⟩ | ⟨m,mn,s,_⟩
  · exact ⟨W,f,eq ▸ fa,fn,.inl ⟨zero,rfl⟩⟩
  · obtain_dep ⟨_,F,mf,x,xw,val⟩ := (s f).mp fa
    exact ⟨F,x,xw,fn,.inr ⟨m,mn.predecessor_mem,mn,mf,fun i _ y _ => val i y⟩⟩

theoremₛ unique_l (left : Dj_rep_param_d W P h.n v f F x)
    (right : Dj_rep_param_d W P h.n v g F x) : f = g := by
  rcases left.2.2 with ⟨zero,rfl⟩ | ⟨m,mn,_,mf,rf⟩
  · exact right.2.2.elim And.right fun ⟨i,il,_⟩ => (zero i il).elim
  rcases right.2.2 with ⟨zero,_⟩ | ⟨_,_,_,_,rg⟩
  · exact (zero m mn).elim
  exact rf.unique_l Z (h.toRa_measured_m.bound_l Z mf) left.2.1 right.2.1 rg

/-- 换掉唯一的实参，仍在相同定义域上取得整张限制图。 -/
theoremₛ section_l (ve : M.mem v η) (xw : M.mem x W)
    (mn : M.SuccessorOf h.n m) (mf : Rd_entry_d m F P) :
    ∃ f, M.mem f h.Ξ ∧ Dj_rep_param_d W P h.n v f F x := by
  rcases h.reps with ⟨zero,_⟩ | ⟨i,step,s,_⟩
  · exact (zero m mn.predecessor_mem).elim
  let t := h.toRa_measured_m
  have mw := (h.ops.bound_l mf).1
  have eq := mn.predecessor_eq Z.1 (h.omega.members_areOrdinals k m mw) step
  subst i
  obtain_dep ⟨q,cq,pair⟩ := (t.constant_l Z mw xw).pair_l Z t (t.var_l Z mw)
  obtain_dep ⟨u,cu,run⟩ := cq.map_l Z t mf
  have vw := h.target.family.inside _ ve
  obtain_dep ⟨f,fa,fn,read⟩ := s.realize_l Z t vw cu
  refine ⟨f,fa,xw,fn,.inr ⟨m,mn.predecessor_mem,mn,mf,?_⟩⟩
  intro j jv y _ jy
  have jw := (t.base_l Z).trans _ vw j jv
  exact ⟨q j,cq.into_l Z t jw,pair j,(fn0_function_l k fn).1.2 _ _ _ (read j jv) jy ▸ run j jw⟩

theoremₛ admit_l (ve : M.mem v η) (key : Dj_rep_param_d W P h.n v f F x) : M.mem f h.Ξ := by
  rcases key.2.2 with ⟨zero,xf⟩ | ⟨_,_,mn,mf,_⟩
  · have fw : M.mem f W := xf ▸ key.1
    exact h.target.family.admit ve fw key.2.1
  · obtain_dep ⟨g,ga,r⟩ := h.section_l Z ve key.1 mn mf
    exact h.unique_l Z r key ▸ ga

end Dj_active_lift_m
end YesMetaZFC.SetTheory.InnerModel
