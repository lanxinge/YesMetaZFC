import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSmallRestriction
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed

/-! # 按一张初等图的值域截取壳

在壳的传递坍塌上检查号码是否在值域内，这样，过渡函数的实际取值
把相邻两壳的截取接成递增链。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ν τ P E H q X Y U B Q i n f j G T d V S Z₀ z : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "L" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (p : M.Models KP) in
set_predicate Dj_embedding_d / dj_embedding_m (ω E H q) in M using p.1,(kp_pair_l p) :=
  ⟪Formula.satisfies_isTransitive_iff(E) ∧ Formula.satisfies_isTransitive_iff(H) ∧
    ∃ a R b S, smem_sat_l(a,E,R) ∧ smem_sat_l(b,H,S) ∧ smap_sat_l(ω,a,b,E,H,q)⟫

variable (a : Extensional M) in
set_predicate Dj_selected_d / dj_selected_m (q X z) in M using a :=
  ⟪z ∈ X ∧ ∃ u y, mc_value_sat_l(X,z,u) ∧ rd_entry0_sat_l(y,u,q)⟫

variable (a : Extensional M) in
set_predicate Dj_projected_d / dj_projected_m (q X Y) in M using a :=
  ⟪∀ z, z ∈ Y ↔ Dj_selected_d(q,X,z)⟫

def Dj_window_hit_d (p : M.Models KP) (ω τ P G T q : M.Domain) : Prop :=
  ∀ i, M.mem i ω → ∃ z t, Rd_entry_d t z q ∧ Dj_window_record_d p τ P G T i z

variable (hw : M.IsOmega ω) (h : Dj_embedding_d k ω E H q)
include hw h

private theoremₛ Dj_embedding_d.triple_l {x a b c} (xz : Rd_entry_d x z q)
    (tag : Rd_triple_d z a b c) :
    (∃ u, Rd_entry_d u a q) ∧ (∃ u, Rd_entry_d u b q) ∧ ∃ u, Rd_entry_d u c q := by
  obtain_dep ⟨te,th,_,_,_,_,src,dst,map⟩ := h
  obtain_dep ⟨p,bc,ap⟩ := tag
  obtain_dep ⟨u,v,_,_,_,ua,vp⟩ := map.kpair_preimage_l Z hw te th src dst xz ap
  obtain_dep ⟨r,s,_,_,_,rb,sc⟩ := map.kpair_preimage_l Z hw te th src dst vp bc
  exact ⟨⟨u,ua⟩,⟨r,rb⟩,s,sc⟩

variable (chain : Dj_window_chain_d k ω ν τ P d V S G T)
  (hit : Dj_window_hit_d k ω τ P G T q)
include chain hit

theoremₛ Dj_window_hit_d.read_l (ix : Rd_entry_d i X T) :
    (∃ U x, Mc_value_d X X U ∧ Rd_entry_d x U q) ∧
    Dj_selected_d q X τ ∧ Dj_selected_d q X P ∧
    ∀ m Y, M.SuccessorOf m i → Rd_entry_d m Y T →
      (∃ r u, Dj_hull_incl_d k X Y r ∧ Rd_entry_d u r q) ∧
      ∃ f, Rd_entry_d i f G ∧ Dj_selected_d q Y f := by
  obtain_dep ⟨_,fn⟩ := chain.graph
  obtain_dep ⟨z,t,tz,n,B,A,f,U,R,a,b,c,l,s,ib,na,edge,xu,inc,ta,pb,fc,tag,row⟩ :=
    hit i (fn.input_mem_of_pairMember ix)
  obtain rfl := fn.1.2 i _ _ ix ib
  obtain_dep ⟨⟨u,uu⟩,⟨r,rr⟩,v,vl⟩ := h.triple_l Z hw tz row
  obtain_dep ⟨⟨x,xa⟩,⟨y,yb⟩,w,wc⟩ := h.triple_l Z hw vl tag
  obtain ⟨_,_,tx,px⟩ := chain.base ix
  refine ⟨⟨U,u,xu,uu⟩,⟨tx,a,x,ta,xa⟩,⟨px,b,y,pb,yb⟩,fun m Y si my => ?_⟩
  have eq := Z.1.eq_of_same_members m n (fun z => (si z).trans (s z).symm)
  subst m
  obtain rfl := fn.1.2 n _ _ na my
  exact ⟨⟨R,r,inc,rr⟩,f,edge,chain.rows s edge na,c,w,fc,wc⟩

variable (tv : M.TransitiveSet V) (model : Smem_d I d V S)
include tv model

theoremₛ Dj_window_hit_d.increasing_l {D} (ix) (jy : Rd_entry_d j Y T)
    (step : M.SuccessorOf j i) (xb : Dj_projected_d q X B) (ya : Dj_projected_d q Y D) :
    M.MemberSubset B D := by
  obtain_dep ⟨⟨R,r,inc,rr⟩,_⟩ := (hit.read_l Z hw h chain ix).2.2.2 j Y step jy
  obtain_dep ⟨U,F,p,cx⟩ := (chain.stage ix).code_l Z hw tv model
  have fn : M.IsSetFunction I R := by
    refine ⟨inc.1,?_⟩
    intro u v w uv uw
    obtain_dep ⟨x,xx,xu,xv⟩ := (inc.2 u v).mp uv
    obtain_dep ⟨y,yx,yu,yw⟩ := (inc.2 u w).mp uw
    obtain rfl := cx.inverse.1.1.1.2 _ _ _ ((cx.entry_l Z).mpr ⟨xx,xu⟩) ((cx.entry_l Z).mpr ⟨yx,yu⟩)
    exact mc_value_unique_l L xv yw
  intro x hx
  obtain_dep ⟨xx,u,y,xu,yu⟩ := (xb x).mp hx
  obtain_dep ⟨v,xv⟩ := mc_value_exists_l L Y x
  obtain_dep ⟨te,th,_,_,_,_,src,dst,map⟩ := h
  obtain_dep ⟨w,_,wv⟩ := map.value_preimage_l Z hw te th src dst yu rr fn
    ((inc.2 u v).mpr ⟨x,xx,xu,xv⟩)
  exact (ya x).mpr ⟨chain.increasing i j X Y step.predecessor_mem ix jy x xx,v,w,xv,wv⟩

theoremₛ Dj_window_hit_d.project_l :
    ∃ J A, M.IsSetFunctionFromTo I J ω A ∧ Cc_increasing_d I J ∧
      ∀ i B, Rd_entry_d i B J → ∃ X, Rd_entry_d i X T ∧ Dj_projected_d q X B := by
  obtain_dep ⟨_,fn⟩ := chain.graph
  obtainₛ A,power := ⟪𝒫(V)⟫
  obtainₛ J,gn,read := ⟪i ∈ ω ↦ B ∈ A | ∃ X, rd_entry0_sat_l(i,X,T) ∧ Dj_projected_d(q,X,B)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨X,_,ix⟩ := fn.2.2 i iw
    obtainₛ B,cut := ⟪x ∈ X | Dj_selected_d(q,X,x)⟫
    exact ⟨B,X,ix,fun x => (cut x).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩
  case unique =>
    rintro i _ B D ⟨X,ix,cut⟩ ⟨Y,iy,cut'⟩
    obtain rfl := fn.1.2 _ _ _ ix iy
    exact Z.1.eq_of_same_members B D fun x => (cut x).trans (cut' x).symm
  case bound =>
    rintro i B _ ⟨X,ix,cut⟩
    obtain_dep ⟨_,_,_,sub,_⟩ := chain.stage ix
    exact (power B).mpr (fun x hx => sub.subset x ((cut x).mp hx).1)
  have row i B (ib : Rd_entry_d i B J) := ((read i B).mp ib).2
  refine ⟨J,A,gn,ZF.cc_increasing_of_successor_l I Z hw gn ?_,row⟩
  intro i j B D step ib jd
  obtain_dep ⟨X,ix,xb⟩ := row i B ib
  obtain_dep ⟨Y,jy,yd⟩ := row j D jd
  exact hit.increasing_l Z hw h chain tv model ix jy step xb yd

end YesMetaZFC.SetTheory.InnerModel
