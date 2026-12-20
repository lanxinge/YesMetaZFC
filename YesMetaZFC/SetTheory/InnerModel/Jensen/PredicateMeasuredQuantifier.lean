import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredTest

/-! # 存在量词与测度量词的等级

把程序的两枚实参打包。展开末坐标后，普通存在量词通过上一级的规范
最小选值判定，测度量词则直接取本级 Q 图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n m F p : M.Domain}
  {f g : M.Domain → M.Domain} {D E : M.Domain → M.Domain → Prop}

def Ra_binary_d (W P n : M.Domain) (D : M.Domain → M.Domain → Prop) : Prop :=
  ∃ F, Rd_entry_d n F P ∧ ∃ a, M.mem a W ∧ ∀ ⦃p x y⦄, M.mem p W → KPair_d M p x y →
    (Ra_pos_d W F a p ↔ D x y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ Ra_measured_m.bind_l (nw : M.mem n ω)
    (test : ∀ f g : M.Domain → M.Domain, Ra_calc_d W P n f → Ra_calc_d W P n g →
      Ra_dec_d W P n (fun x => D (f x) (g x))) : Ra_binary_d W P n D := by
  obtain_dep ⟨l,r,cl,cr,coord⟩ := t.split_l Z nw
  obtain_dep ⟨F,nf,a,aw,val⟩ := test l r cl cr
  refine ⟨F,nf,a,aw,?_⟩
  intro p x y pw pair
  obtain ⟨left,right⟩ := coord p x y pw pair
  simpa only [left,right] using val p pw

namespace Ra_binary_d
variable (h : Ra_binary_d W P n D)
include h

theoremₛ index_l : M.mem n ω := by
  obtain_dep ⟨_,nf,_⟩ := h
  exact (t.ops.bound_l nf).1

theoremₛ lift_l (mw : M.mem m ω) (nm : M.mem n m) : Ra_binary_d W P m D := by
  obtain_dep ⟨F,nf,a,aw,row⟩ := h
  exact ⟨F,t.ops.lift_l nf mw nm,a,aw,row⟩

theoremₛ call_l (cf : Ra_calc_d W P n f) (cg : Ra_calc_d W P n g) :
    Ra_dec_d W P n (fun p => D (f p) (g p)) := by
  obtain_dep ⟨v,hv,pair⟩ := cf.pair_l Z t cg
  obtain_dep ⟨F,nf,a,aw,row⟩ := h
  exact (hv.query_l Z t nf aw).congr_l fun x xw => row (hv.into_l Z t xw) (pair x)

private theoremₛ unpack_l :
    ∃ G, Rd_entry_d n G P ∧ ∃ a, M.mem a W ∧ ∀ ⦃p x y⦄, M.mem p W → KPair_d M p a x →
      M.mem y W → (Ra_pos_d W G p y ↔ D x y) := by
  obtain_dep ⟨F,nf,a,aw,row⟩ := h
  obtain_dep ⟨G,ng,move⟩ := t.curry_l Z nf
  refine ⟨G,ng,a,aw,?_⟩
  intro p x y pw ax yw
  have b := t.base_l Z
  obtain_dep ⟨q,qw,xy⟩ := b.closed.pair_l k (ax.mem_l M b.trans pw).2 yw
  exact (move pw qw ax xy).trans (row qw xy)

theoremₛ ex_l (mw : M.mem m ω) (nm : M.mem n m) :
    Ra_dec_d W P m (fun x => ∃ y, M.mem y W ∧ D x y) := by
  obtain_dep ⟨G,ng,a,aw,row⟩ := h.unpack_l Z t
  obtain_dep ⟨H,mh,ans⟩ := t.minimum_l Z ng mw nm
  refine ⟨H,mh,a,aw,fun x xw => ?_⟩
  obtain_dep ⟨p,pw,ax⟩ := (t.base_l Z).closed.pair_l k aw xw
  obtain_dep ⟨v,_,pv⟩ := ans.1.2.1 p pw
  rw [Ra_pos_d.read_l (t.base_l Z).trans (fn0_function_l k ans.1) ax pv,ans.read_l Z (t.well_l Z) pv]
  exact exists_congr fun _ => and_congr_right fun yw => row pw ax yw

theoremₛ quant_l : Ra_dec_d W P n (fun x => ∃ A, M.mem A U ∧
    ∀ i, M.mem i A ↔ M.mem i d ∧ D x i) := by
  obtain_dep ⟨G,ng,a,aw,row⟩ := h.unpack_l Z t
  obtain_dep ⟨H,nh,ans⟩ := t.quant_l Z ng
  refine ⟨H,nh,a,aw,fun x xw => ?_⟩
  obtain_dep ⟨p,pw,ax⟩ := (t.base_l Z).closed.pair_l k aw xw
  obtain_dep ⟨v,_,pv⟩ := ans.1.2.1 p pw
  rw [Ra_pos_d.read_l (t.base_l Z).trans (fn0_function_l k ans.1) ax pv,ans.read_l pv]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun i =>
    iff_congr Iff.rfl (and_congr_right fun id => row pw ax (t.tall i id))

theoremₛ comp_l (j : Ra_binary_d W P n E) (mw : M.mem m ω) (nm : M.mem n m) :
    Ra_binary_d W P m (fun x y => ∃ z, M.mem z W ∧ D x z ∧ E z y) := by
  have nw := h.index_l Z t
  obtain_dep ⟨l,r,cl,cr,coord⟩ := t.split_l Z nw
  have two : Ra_binary_d W P n (fun p z => D (l p) z ∧ E z (r p)) :=
    t.bind_l Z nw fun _ _ a b =>
      (h.call_l Z t (a.comp_l Z t cl) b).and_l Z t (j.call_l Z t b (a.comp_l Z t cr))
  obtain_dep ⟨F,mf,a,aw,read⟩ := two.ex_l Z t mw nm
  refine ⟨F,mf,a,aw,?_⟩
  intro p x y pw pair
  obtain ⟨left,right⟩ := coord p x y pw pair
  simpa only [left,right] using read p pw

end Ra_binary_d
end YesMetaZFC.SetTheory.InnerModel
