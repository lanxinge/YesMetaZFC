import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredTable

/-! # 在有测度量词的程序上作逐点选值

任意有限族的同级程序先合成一枚实参，零级的坐标项逐个取回各分量。
因而可直接使用原来的带谓词 Σ₁ 见证编译，包括对未给定共同值域界的代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Ra_measured_m
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U W Y P n p : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P) (nw : M.mem n ω) {r : Nat}
include t

theoremₛ run_l {u : M.Domain → M.Domain} (cu : Ra_calc_d W P n u) (pw : M.mem p W) :
    ∃ f : M.Domain → M.Domain, Ra_calc_d W P n f ∧ ∀ i, M.mem i W → Ra_tm_d k W t.G p (u i) (f i) := by
  have h : M.mem n ω := by
    obtain_dep ⟨_,nf,_⟩ := cu
    exact (t.ops.bound_l nf).1
  obtain_dep ⟨v,cv,tag⟩ := (t.constant_l Z h pw).pair_l Z t cu
  obtain_dep ⟨f,cf,val⟩ := cv.map_l Z t (t.eval_l Z h)
  exact ⟨f,cf,fun i iw => (t.base.unfold_l.2.1.2 _ _ (val i iw)).read_l pw (cu.into_l Z t iw) (tag i)⟩

include nw

theoremₛ pack_l (f : Fin r → M.Domain → M.Domain) (cf : ∀ j, Ra_calc_d W P n (f j)) :
    ∃ u : M.Domain → M.Domain, Ra_calc_d W P n u ∧ ∃ a : Fin r → M.Domain, (∀ j, M.mem (a j) W) ∧
      ∀ i, M.mem i W → ∀ j, Ra_tm_d k W t.G (a j) (u i) (f j i) := by
  induction r with
  | zero =>
    exact ⟨_,t.var_l Z nw,Fin.elim0,fun j => j.elim0,fun _ _ j => j.elim0⟩
  | succ r ih =>
    obtain_dep ⟨v,cv,a,aw,values⟩ := ih (fun j => f j.succ) (fun j => cf j.succ)
    obtain_dep ⟨u,cu,pair⟩ := (cf 0).pair_l Z t cv
    obtain_dep ⟨l,lw,left⟩ := t.base.axis_l Z t.omega t.old t.layer
      (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model true
    obtain_dep ⟨s,sw,right⟩ := t.base.axis_l Z t.omega t.old t.layer
      (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model false
    obtain_dep ⟨b,rows⟩ := Classical.axiomOfChoice fun j => (t.base_l Z).comp_l k sw (aw j)
    refine ⟨u,cu,Fin.cases l b,Fin.cases lw (fun j => (rows j).1),?_⟩
    intro i iw
    have uw := cu.into_l Z t iw
    exact Fin.cases (left uw (pair i)) fun j => (rows j).2 (right uw (pair i)) (values i iw j)

theoremₛ truth_l (f : Fin r → M.Domain → M.Domain) (cf : ∀ j, Ra_calc_d W P n (f j))
    {φ : Formula 1 r} (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    Ra_dec_d W P n (fun i => Formula.satisfies (⟨fun j => f j i,fun _ => i⟩ : Env M r) φ) := by
  obtain_dep ⟨u,cu,a,aw,vals⟩ := t.pack_l Z nw f cf
  obtain_dep ⟨p,pw,truth⟩ := t.base.truth_l Z t.omega t.old t.layer
    (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model a aw hd hc
  exact (cu.query_l Z t (t.eval_l Z nw) pw).congr_l fun i iw =>
    truth _ (cu.into_l Z t iw) ⟨fun j => f j i,fun _ => i⟩ (vals i iw)

theoremₛ pick_l (f : Fin r → M.Domain → M.Domain) (cf : ∀ j, Ra_calc_d W P n (f j))
    {φ : Formula 1 (r+1)} (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    let ρ (i : M.Domain) : Env M r := ⟨fun j => f j i,fun _ => i⟩
    Ra_dec_d W P n (fun i => ∃ y, M.mem y W ∧ Formula.satisfies ((ρ i).push y) φ) ∧
      ∃ g : M.Domain → M.Domain, Ra_calc_d W P n g ∧ ∀ i, M.mem i W →
        (∃ y, M.mem y W ∧ Formula.satisfies ((ρ i).push y) φ) → Formula.satisfies ((ρ i).push (g i)) φ := by
  intro ρ
  obtain_dep ⟨u,cu,a,aw,vals⟩ := t.pack_l Z nw f cf
  obtain_dep ⟨p,q,pw,qw,ask⟩ := t.base.pick_l Z t.omega t.old t.layer
    (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model a aw hd hc
  obtain_dep ⟨g,cg,val⟩ := t.run_l Z cu qw
  have row i iw := ask _ (cu.into_l Z t iw) (ρ i) (vals i iw)
  refine ⟨(cu.query_l Z t (t.eval_l Z nw) pw).congr_l fun i iw => (row i iw).1,g,cg,?_⟩
  intro i iw yes
  obtain_dep ⟨y,h,good⟩ := (row i iw).2 yes
  have b := t.base_l Z
  exact h.unique_l Z b.trans b.closed t.base.functions_l.1 (val i iw) ▸ good

end YesMetaZFC.SetTheory.InnerModel.Ra_measured_m
