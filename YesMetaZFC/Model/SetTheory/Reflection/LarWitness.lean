import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.LarTruth
open scoped YesMetaZFC.Tactic.Slim

/-! # 带实参数的相对传递见证在弱测试壳中的反射

对测试壳只反射一条存在断言。证书把相对层号、该层与递归图
都界在一个集合中，因而层号留在壳内，而层的正确性在背景解码。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Descriptive Relative
universe u

theoremₛ st_params_delta_l {n d} (Q : Term d) (x : Fin n → Term d) :
    (st_params_m Q x).IsDelta0 := by
  induction n with
  | zero => exact .truth
  | succ n ih => exact .conj (.mem ..) (ih (fun i => x i.succ))

theoremₛ st_formula_delta_l {n d} (φ : Formula 1 n) (Q : Term d) (x : Fin n → Term d) :
    (st_m φ Q x).IsDelta0 :=
  .conj (.existsMem _ .truth) (.conj (st_params_delta_l ..) (st_rel_delta_l ..))

namespace Relative
variable {M : Structure.{u}}

variable (hKP : M.Models KP) {n : Nat} (φ : Formula 1 (n+2)) (hc : φ.FreeClosed) in
set_predicate Lw_body_d / lw_body_m (ω A B S T Q x:n) in M
    using hKP,hKP.1,φ,hc satisfies lw_body_read_l :=
  ⟪Rf_lar_seed0_d(ω,A,B,S) ∧ la0_sat_l(S,T,Q) ∧ Formula.satisfies_isTransitive_iff(Q) ∧
    st_sat_l(Q,consₛ(A,consₛ(B,x)))⟫

theoremₛ lw_body_delta_l {n d} (φ : Formula 1 (n+2)) (ω A B S T Q : Term d) (x : Fin n → Term d) :
    (lw_body_m φ ω A B S T Q x).IsDelta0 :=
  .conj (rf_lar_seed0_delta_l ..) (.conj (la0_delta_l ..)
    (.conj (Formula.isTransitive_delta0 _) (st_formula_delta_l ..)))

theoremₛ lw_body_sat_l (hKP : M.Models KP) {n d} (φ : Formula 1 (n+2)) (hc : φ.FreeClosed)
    (ρ : Env M d) (ω A B S T Q : Term d) (x : Fin n → Term d) :
    Formula.satisfies ρ (lw_body_m φ ω A B S T Q x) ↔
      Rf_lar_seed0_d (ω.eval ρ) (A.eval ρ) (B.eval ρ) (S.eval ρ) ∧
      La0_d (S.eval ρ) (T.eval ρ) (Q.eval ρ) ∧ M.TransitiveSet (Q.eval ρ) ∧
      St_d (Q.eval ρ) φ (Fin.cases (A.eval ρ) (Fin.cases (B.eval ρ) (fun i => (x i).eval ρ))) := by
  rw [lw_body_read_l hKP φ hc, Lw_body_d]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (St_d (Q.eval ρ) φ)
  rowₛ

/-- 外层的三项见证依次是种子、层递归证书的传递界和相对见证集合。 -/
noncomputable def lw_query_m {n} (φ : Formula 1 (n+2)) : Formula 1 (n+3) :=
  .existsE (.existsE (.existsE
    (lw_body_m φ (.bound 3) (.bound 4) (.bound 5) (.bound 2) (.bound 1) .newest
      (fun i => .bound i.succ.succ.succ.succ.succ.succ))))

theoremₛ lw_query_closed_l {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) :
    (lw_query_m φ).FreeClosed := by
  exact lw_body_m_freeClosed φ _ _ _ _ _ _ _ hc rfl rfl rfl rfl rfl rfl (fun _ => rfl)

theoremₛ lw_query_sat_l (hKP : M.Models KP) {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed)
    (ρ : Env M (n+3)) :
    Formula.satisfies ρ (lw_query_m φ) ↔
    ∃ S T Q, Rf_lar_seed0_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) S ∧
      La0_d S T Q ∧ M.TransitiveSet Q ∧
      St_d Q φ (Fin.cases (ρ.bound 1) (Fin.cases (ρ.bound 2) (fun i => ρ.bound i.succ.succ.succ))) := by
  simp only [lw_query_m, Formula.satisfies_exists_iff, lw_body_sat_l hKP φ hc]
  rfl

end Relative
end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 反射得到的层号属于测试壳。层、种子和传递见证都是背景中的实际集合。 -/
noncomputable def Lw_local_d {n} (P A B : M.Domain) (φ : Formula 1 (n+2)) (x : Fin n → M.Domain) : Prop :=
  (∀ i, M.mem (x i) B) ∧ M.MemberSubset A B ∧ ∃ S, Lar_tc_d A B S ∧
    ∃ α L Q, M.mem α P ∧ Ja_d S α L ∧ M.mem Q L ∧ M.TransitiveSet Q ∧
      St_d Q φ (Fin.cases A (Fin.cases B x))

theoremₛ Rf_hull_d.lar_witness_l {ω T₀ β V d R P c U π : M.Domain} {Φ : List Lr_formula}
    {m} {v : Fin m → M.Domain} (h : Rf_hull_d hZF ω T₀ Φ v β V d R P c U π)
    (hw : M.IsOmega ω) (hω : M.mem ω P)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed)
    (query : (⟨n+3, lw_query_m φ, lw_query_closed_l hc⟩ : Lr_formula) ∈ Φ)
    {A B A' B'} (space : Baire_d I ω B) (reals : Rb_reals_d P ω B')
    (au : Rd_entry_d A' A π) (bb : Rd_entry_d B' B π)
    {x} (params : ∀ i, M.mem (x i) P ∧ Rd_entry_d (x i) (x i) π)
    (truth : Dr_lar_truth_d A B φ x) :
    Lw_local_d P A' B' φ x := by
  let N := smdl_structure_l I (R := U) h.model.1.2.1
  let w : N.Domain := ⟨ω,hω⟩
  let a : N.Domain := ⟨A',h.map.1.1.input_mem_of_pairMember au⟩
  let b : N.Domain := ⟨B',h.map.1.1.input_mem_of_pairMember bb⟩
  let u : Fin n → N.Domain := fun i => ⟨x i,(params i).1⟩
  let ρ : Env N (n+3) := ⟨Fin.cases w (Fin.cases a (Fin.cases b u)), fun _ => w⟩
  let η : Env M (n+3) := ⟨Fin.cases ω (Fin.cases A (Fin.cases B x)), fun _ => ω⟩
  have vt := v_transitive_l I h.rank
  have ww := h.map.omega_l I hZF hw h.transitive vt h.model h.target hω
  have images : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i) π :=
    Fin.cases ww (Fin.cases au (Fin.cases bb (fun i => (params i).2)))
  obtain ⟨hx,sub,S,seed,Q,inside,tr,sat⟩ := truth
  obtain ⟨T,cert⟩ := (la_witness_l S hZF.1 Q).mp inside
  have shape := (rf_lar_seed0_iff_l (ZF.modelsKP hZF) (hw.transitive (ZF.modelsKP hZF))
    (fun r hr => fn0_of_function_l (ZF.modelsKP hZF) ((space.2 r).mp hr)) (lar_baire_ne_l hZF space) sub).mpr seed
  have input := (lw_query_sat_l (ZF.modelsKP hZF) hc η).mpr ⟨S,T,Q,shape,cert,tr,sat⟩
  have moved := (h.formula_l hZF hw _ _ query ρ η images).mpr input
  simp only [lw_query_m, Formula.satisfies_exists_iff] at moved
  obtain ⟨s,t,q,check⟩ := moved
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have full := smem_full_l I h.model h.transitive
  have back := (delta0_image_l (M := N) (N := M) Subtype.val inj full
    (lw_body_delta_l φ (.bound 3) (.bound 4) (.bound 5) (.bound 2) (.bound 1) .newest
      (fun i => .bound i.succ.succ.succ.succ.succ.succ)) (((ρ.push s).push t).push q)).mp check
  obtain ⟨seed',⟨α,L,hα,_,oa,ql,D,F,c₀,ha,af⟩,tq,sq⟩ :=
    (lw_body_sat_l (ZF.modelsKP hZF) φ hc ..).mp back
  have trace := h.pred_trace_l hZF hw hω au bb reals sub
  have sub' : M.MemberSubset A' B' := fun y hy => ((trace y).mp hy).1
  have nonempty : ∃ r, M.mem r B' := by
    have ne := smap_delta_l I hZF hw h.transitive vt h.model h.target h.map (n := 1)
      (Formula.existsMem .newest .truth) (by closedₛ) (.existsMem _ .truth)
      (envₛ[B']) (envₛ[B]) (fun _ => bb)
    simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_truth_iff, and_true] at ne
    exact ne.mpr (lar_baire_ne_l hZF space)
  have tc := (rf_lar_seed0_iff_l (ZF.modelsKP hZF) (hw.transitive (ZF.modelsKP hZF))
    (fun r hr => ((reals r).mp hr).2) nonempty sub').mp seed'
  exact ⟨fun i => (reals _).mpr ⟨(params i).1,fn0_of_function_l (ZF.modelsKP hZF) ((space.2 _).mp (hx i))⟩,
    sub',s.val,tc,α,L,q.val,h.transitive t.val t.property α hα,⟨oa,(rc_value_sat_l hZF.1 ..).mpr
      ⟨t.val,D,F,c₀,ha,af⟩⟩,ql,tq,sq⟩

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 只需目标覆盖测试壳中的序数。目标实数族可为前缀实数并，
不要求它等于整个泛型扩张的实数族。 -/
theoremₛ Lw_local_d.lift_l (hM : M.Models ZF) (hN : N.Models ZF)
    (f : N.Domain → M.Domain) (fi : Function.Injective f)
    (ff : ∀ a y, M.mem y (f a) ↔ ∃ b, N.mem b a ∧ f b = y)
    {ω A B} (wt : N.TransitiveSet ω) (reals : ∀ y, N.mem y B → Fn0_d ω ω y)
    (ne : ∃ y, N.mem y B)
    {P} (cover : ∀ α, M.mem α P → M.IsOrdinal α → ∃ β, N.IsOrdinal β ∧ f β = α)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) {x : Fin n → N.Domain}
    (data : Lw_local_d P (f A) (f B) φ (fun i => f (x i))) :
    Dr_lar_truth_d A B φ x := by
  obtain ⟨params,sub,S,base,α,L,Q,hα,layer,ql,tq,sat⟩ := data
  have sub' := (image_subset_iff_l f fi ff).mp sub
  obtain ⟨T,tc⟩ := lar_tc_exists_l hN A B
  have seed := tc.image_l (ZF.modelsKP hN) hM.1 f fi ff wt reals ne sub'
  have same := lar_tc_unique_l hM.1 base seed
  subst S
  obtain ⟨β,ob,rfl⟩ := cover α hα layer.1
  obtain ⟨L',vL⟩ := ja_value_exists_l T (ZF.models_kpi_l hN) β
  have eq := ja_value_unique_l (f T) (ZF.models_kpi_l hM) layer.2 (ja_value_image_l f fi ff vL)
  subst L
  obtain ⟨q,mem,rfl⟩ := (ff L' Q).mp ql
  have tr : N.TransitiveSet q := fun a ha b hb =>
    (image_member_l f fi ff).mp (tq _ ((image_member_l f fi ff).mpr ha) _ ((image_member_l f fi ff).mpr hb))
  refine ⟨fun i => (image_member_l f fi ff).mp (params i),sub',T,tc,q,⟨β,L',⟨ob,vL⟩,mem⟩,tr,?_⟩
  apply (st_image_l f fi ff q φ hc _).mpr
  have args : Fin.cases (f A) (Fin.cases (f B) (fun i => f (x i))) =
      fun i => f (Fin.cases A (Fin.cases B x) i) := by rowₛ
  exact args ▸ sat

end YesMetaZFC.SetTheory.Internal
