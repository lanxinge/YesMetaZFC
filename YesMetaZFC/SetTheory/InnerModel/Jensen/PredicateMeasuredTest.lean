import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredExpression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestCoordinates

/-! # 同级有界测试与布尔运算

把两个程序的返回值和一个固定参数代入零级解释器。真值取返回值非空，
所以布尔运算和任意程序的代入都不增加最小选值深度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U W Y P n m F p : M.Domain}
  {f g : M.Domain → M.Domain} {D E : M.Domain → Prop}

theoremₛ Ra_dec_d.congr_l (h : Ra_dec_d W P n D) (eq : ∀ x, M.mem x W → (D x ↔ E x)) :
    Ra_dec_d W P n E := by
  obtain_dep ⟨A,a,p,pw,read⟩ := h
  exact ⟨A,a,p,pw,fun x xw => (read x xw).trans (eq x xw)⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ Ra_dec_d.lift_l (h : Ra_dec_d W P n D) (mw : M.mem m ω) (nm : M.mem n m) :
    Ra_dec_d W P m D := by
  obtain_dep ⟨A,na,a,aw,val⟩ := h
  exact ⟨A,t.ops.lift_l na mw nm,a,aw,val⟩

theoremₛ Ra_dec_d.value_l (h : Ra_dec_d W P n D) :
    ∃ f : M.Domain → M.Domain, Ra_calc_d W P n f ∧
      ∀ x, M.mem x W → ((∃ y, M.mem y (f x)) ↔ D x) := by
  obtain_dep ⟨F,nf,a,aw,read⟩ := h
  have nw := (t.ops.bound_l nf).1
  obtain_dep ⟨p,cp,tag⟩ := (t.constant_l Z nw aw).pair_l Z t (t.var_l Z nw)
  obtain_dep ⟨f,cf,rows⟩ := cp.map_l Z t nf
  refine ⟨f,cf,fun x xw => ?_⟩
  exact (Ra_pos_d.read_l (t.base_l Z).trans (fn0_function_l k (t.bound_l Z nf)) (tag x)
    (rows x xw)).symm.trans (read x xw)

theoremₛ Ra_dec_d.subst_l (h : Ra_dec_d W P n D) (a : Ra_calc_d W P n f) :
    Ra_dec_d W P n (fun x => D (f x)) := by
  obtain_dep ⟨g,cg,val⟩ := h.value_l Z t
  exact ((a.comp_l Z t cg).test_l Z t).congr_l fun _ xw => val _ (a.into_l Z t xw)

theoremₛ Ra_calc_d.query_l (a : Ra_calc_d W P n f) (nf : Rd_entry_d n F P) (pw : M.mem p W) :
    Ra_dec_d W P n (fun x => Ra_pos_d W F p (f x)) :=
  Ra_dec_d.subst_l Z t (D := Ra_pos_d W F p) ⟨F,nf,p,pw,fun _ _ => Iff.rfl⟩ a

theoremₛ Ra_calc_d.bounded_l (a : Ra_calc_d W P n f) (b : Ra_calc_d W P n g)
    (pw : M.mem p W) {φ : Formula 1 3} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (B : M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ B (ρ.bound 2) (ρ.bound 1) (ρ.bound 0)) :
    Ra_dec_d W P n (fun x => B p (f x) (g x)) := by
  have nw : M.mem n ω := by
    obtain_dep ⟨_,nf,_⟩ := a
    exact (t.ops.bound_l nf).1
  obtain_dep ⟨v,hv,pair⟩ := a.pair_l Z t b
  obtain_dep ⟨l,lw,left⟩ := t.base.axis_l Z t.omega t.old t.layer
    (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model true
  obtain_dep ⟨r,rw,right⟩ := t.base.axis_l Z t.omega t.old t.layer
    (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model false
  obtain_dep ⟨c,cw,con⟩ := (t.base_l Z).const_l k pw
  let args : Fin 3 → M.Domain := Fin.cases r (Fin.cases l (fun _ => c))
  obtain_dep ⟨q,qw,val⟩ := t.base.truth_l Z t.omega t.old t.layer
    (ja_value_closed_l K t.old t.layer) (ra_order_coherence_l K t.rank t.order).2.1 t.model args
    (Fin.cases rw (Fin.cases lw (fun _ => cw))) hd hc
  refine (hv.query_l Z t (t.eval_l Z nw) qw).congr_l ?_
  intro x xw
  have vw := hv.into_l Z t xw
  let ρ : Env M 3 := ⟨Fin.cases (g x) (Fin.cases (f x) (fun _ => p)),fun _ => p⟩
  exact (val _ vw ρ (Fin.cases (right vw (pair x)) (Fin.cases (left vw (pair x))
    (fun _ => con vw)))).trans (read ρ)

namespace Ra_dec_d
variable (h : Ra_dec_d W P n D)
include h

theoremₛ neg_l : Ra_dec_d W P n (fun x => ¬ D x) := by
  obtain_dep ⟨f,cf,val⟩ := h.value_l Z t
  have test := cf.bounded_l Z t cf t.index (φ := .neg (Formula.existsMem .newest .truth))
    (.neg (.existsMem _ .truth)) (by simp [Definitional.Formula.FreeClosed]) (fun _ _ x => ¬ ∃ y, M.mem y x)
    (fun ρ => by simp only [Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_truth_iff,and_true]; rfl)
  exact test.congr_l fun x xw => not_congr (val x xw)

theoremₛ and_l (j : Ra_dec_d W P n E) : Ra_dec_d W P n (fun x => D x ∧ E x) := by
  obtain_dep ⟨f,cf,vf⟩ := h.value_l Z t
  obtain_dep ⟨g,cg,vg⟩ := j.value_l Z t
  have test := cf.bounded_l Z t cg t.index
    (φ := .conj (Formula.existsMem (.bound 1) .truth) (Formula.existsMem .newest .truth))
    (.conj (.existsMem _ .truth) (.existsMem _ .truth)) (by simp [Definitional.Formula.FreeClosed])
    (fun _ x y => (∃ i, M.mem i x) ∧ ∃ j, M.mem j y)
    (fun ρ => by simp only [Formula.satisfies_conj_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_truth_iff,and_true]; rfl)
  exact test.congr_l fun x xw => and_congr (vf x xw) (vg x xw)

end Ra_dec_d
end YesMetaZFC.SetTheory.InnerModel
