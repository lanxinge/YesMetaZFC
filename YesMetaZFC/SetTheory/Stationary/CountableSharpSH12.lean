import YesMetaZFC.SetTheory.Stationary.CountableSharpIdentification
import YesMetaZFC.SetTheory.Stationary.CountableSharpForce
import YesMetaZFC.SetTheory.Stationary.CountableSharpShortSyntax
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # SH12 在任意实际背景中的决定集与全内部长度项秩 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open Definitional.Project.FirstOrderSemantics
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

structure Sh12_budget_d (Z : M.Models ZF) (ω η L ρ m W P R σ A α μ S : M.Domain) : Prop where
  omega : M.IsOmega ω
  heights : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) η ω L
  woodin : ∀ i a, Rd_entry_d i a η → Woodin_d (kp_pair_l (ZF.modelsKP Z)) a
  step : ∀ i j a b, M.SuccessorOf j i → Rd_entry_d i a η → Rd_entry_d j b η → M.mem a b
  limit : M.IsLimitOrdinal ρ
  bound : ∀ i a, Rd_entry_d i a η → M.mem a ρ
  below : M.mem ρ m
  rank : V_d (kp_pair_l (ZF.modelsKP Z)) m W
  measurable : Measurable_d (kp_pair_l (ZF.modelsKP Z)) m
  product : Fp_product_d Z ω η P R
  name : Rp_name_d Z ω η P σ
  pW : M.mem P W
  rW : M.mem R W
  reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω A
  above : M.mem ω α
  αm : M.mem α m
  regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) α
  μa : M.mem μ α
  psize : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P μ
  asize : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A μ
  support : Supp_d M P S
  sW : M.mem S W
  sσ : M.mem σ S
  ssize : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) S μ

section
variable (Z : M.Models ZF)

set_predicate sh12_budget_native_d / sh12_budget_m (ω η L ρ m W P R σ A α μ S) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) satisfies sh12_budget_native_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isFunctionFromTo_iff(η, ω, L) ∧
    (∀ i a, rd_entry0_sat_l(i, a, η) → woodin_sat_l(a)) ∧
    (∀ i j a b, KP.succ0_sat_l(j, i) → rd_entry0_sat_l(i, a, η) → rd_entry0_sat_l(j, b, η) → a ∈ b) ∧
    KP.limit0_sat_l(ρ) ∧ (∀ i a, rd_entry0_sat_l(i, a, η) → a ∈ ρ) ∧ ρ ∈ m ∧
    v_sat_l(m, W) ∧ Measurable_d(m) ∧
    fp_product_sat_l(ω, η, P, R) ∧ rp_name_sat_l(ω, η, P, σ) ∧
    P ∈ W ∧ R ∈ W ∧ baire_sat_l(ω, A) ∧
    ω ∈ α ∧ α ∈ m ∧ Formula.satisfies_isRegularCardinal_iff(α) ∧
    μ ∈ α ∧ Formula.satisfies_cardinalLessOrEqual_iff(P, μ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A, μ) ∧
    supp_sat_l(P, S) ∧ S ∈ W ∧ σ ∈ S ∧
    Formula.satisfies_cardinalLessOrEqual_iff(S, μ)⟫

end

theorem sh12_budget_sat_l (Z : M.Models ZF) {n} (ξ : Env M n) (ω η L ρ m W P R σ A α μ S : Term n) :
    Formula.satisfies ξ (sh12_budget_m ω η L ρ m W P R σ A α μ S) ↔
    Sh12_budget_d Z (ω.eval ξ) (η.eval ξ) (L.eval ξ) (ρ.eval ξ) (m.eval ξ) (W.eval ξ)
      (P.eval ξ) (R.eval ξ) (σ.eval ξ) (A.eval ξ) (α.eval ξ) (μ.eval ξ) (S.eval ξ) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  simp only [sh12_budget_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOmega_iff, Formula.satisfies_isFunctionFromTo_iff I Z.1,rd_entry0_sat_l Z.1,
    woodin_sat_l I Z.1,KP.succ0_sat_l Z.1,KP.limit0_sat_l (ZF.modelsKP Z),Formula.satisfies_mem_iff,
    v_sat_l I Z.1,measurable_sat_l I Z.1,fp_product_sat_l Z,rp_name_sat_l Z,baire_sat_l I Z.1,
    Formula.satisfies_isRegularCardinal_iff I Z.1,Formula.satisfies_cardinalLessOrEqual_iff I Z.1,
    supp_sat_l M Z.1,Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x⟩

@[simp] private theorem sh12_top_closed_l {n} (ω α P R σ t : Term n)
    (w : ω.freeSupport = []) (a : α.freeSupport = []) (p : P.freeSupport = [])
    (r : R.freeSupport = []) (s : σ.freeSupport = []) (t₀ : t.freeSupport = []) :
    (cr_top_m ω α P R σ t).FreeClosed := cr_top_m_closed_l _ _ _ _ _ _ w a p r s t₀

section
variable (Z : M.Models ZF)

private set_predicate sh12_result_native_d / sh12_result_m (ω A α P R σ) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) satisfies sh12_result_native_sat_l :=
  ⟪∃ J D,
    cr_tasks_sat_l(ω, A, J) ∧ cr_sharp_club_sat_l(ω, A, α, D) ∧
    (∀ r, r ∈ D ↔ cr_top_sat_l(ω, α, P, R, σ, r))⟫

end

private theorem sh12_result_sat_l (Z : M.Models ZF) {n} (η : Env M n) (ω A α P R σ : Term n) :
    Formula.satisfies η (sh12_result_m ω A α P R σ) ↔ ∃ J D,
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP Z)) (ω.eval η) (A.eval η) J ∧
      Cr_sharp_club_d Z (ω.eval η) (A.eval η) (α.eval η) D ∧
      ∀ r, M.mem r D ↔ Cr_top_d (ω.eval η) (α.eval η) (P.eval η) (R.eval η) (σ.eval η) r := by
  simp only [sh12_result_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    cr_tasks_sat_l Z,cr_sharp_club_sat_l Z,cr_top_sat_l Z,Definitional.Term.eval_weaken]
  rfl

/-- 决定等式由可数反例模型反射。实际背景的正规测度为同一决定集提供全内部长度的项秩。 -/
theorem Sh12_budget_d.sharp_l (zC : M.Models ZFC) {ω η L ρ m W P R σ A α μ S : M.Domain}
    (b : Sh12_budget_d (ZFC.models_zf_l zC) ω η L ρ m W P R σ A α μ S)
    (acc : Acc M.mem W) : ∃ J D,
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) ω A J ∧
      Cr_sharp_club_d (ZFC.models_zf_l zC) ω A α D ∧ Cr_sharp_decision_d ω α P R σ J D ∧
      Cr_long_d zC ω A (fun r => M.mem r D) ∧
      ∀ r, M.mem r D ↔ Cr_top_d ω α P R σ r := by
  let Z := ZFC.models_zf_l zC
  let a : Fin 13 → M.Domain := fun i => [ω,η,L,ρ,m,W,P,R,σ,A,α,μ,S].get i
  obtain ⟨U,elem,params,ext,u,onto⟩ := countable_parameters_l M zC.1 a
  let N := reduct U.structure_m
  let nC := (submodel_models_l U elem zC.1 ZFC).mpr zC
  let NZ := ZFC.models_zf_l nC
  let I := kp_pair_l (ZF.modelsKP NZ)
  let ξ : Env N 13 := ⟨fun i => ⟨a i,params i⟩,fun _ => u 0⟩
  let η := submodel_env_l U ξ
  let ψ := sh12_budget_m (.bound 0 : Term 13) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
  have cl : ψ.FreeClosed := sh12_budget_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have sel := (sh12_budget_sat_l NZ ξ ..).mp
    ((submodel_formula_l U elem zC.1 ext ψ cl ξ).mpr ((sh12_budget_sat_l Z η ..).mpr b))
  have na {x : M.Domain} (hx : Acc M.mem x) :
      ∀ p : N.Domain, p.val = x → Acc N.mem p := by
    induction hx with
    | intro x _ ih =>
      intro p eq
      refine .intro p (fun q qp => ih q.val ?_ q rfl)
      change M.mem q.val p.val at qp
      exact eq ▸ qp
  have ax := na acc (ξ.bound 5) rfl
  obtain ⟨o,empty,oω⟩ := sel.omega.1.1
  obtain ⟨δ,_,od⟩ := sel.heights.2.2 o oω
  obtain ⟨V,low⟩ := ZF.v_exists_l I NZ (sel.woodin o δ od |>.elim fun w h =>
    h.elim fun X hs => hs.2.2.1.isCardinal.1)
  obtain ⟨K,rK⟩ := ZF.v_exists_l I NZ sel.limit.1
  obtain ⟨J,D,tasks,sharp,law⟩ := sh12_countable_l nC u onto sel.omega sel.heights sel.woodin sel.step
    empty od low sel.limit rK sel.bound sel.rank sel.below sel.measurable ax sel.product sel.name
    sel.pW sel.rW sel.reals sel.above sel.αm sel.regular sel.μa sel.psize sel.asize sel.support sel.sW sel.sσ sel.ssize
  let φ := sh12_result_m (.bound 0 : Term 13) (.bound 9) (.bound 10) (.bound 6) (.bound 7) (.bound 8)
  have closed : φ.FreeClosed := sh12_result_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have valid := (sh12_result_sat_l NZ ξ ..).mpr ⟨J,D,tasks,sharp,law⟩
  obtain ⟨J,D,tasks,sharp,law⟩ := (sh12_result_sat_l Z η ..).mp
    ((submodel_formula_l U elem zC.1 ext φ closed ξ).mp valid)
  have sub : M.MemberSubset D J := by
    obtain ⟨_,_,_,_,_,_,J',_,_,_,_,_,_,_,t,_,_,_,bp,_⟩ := sharp
    have eq := tasks.unique_l Z.1 t
    exact fun r hr => eq.symm ▸ ((bp r).mp hr).1
  let I₀ := kp_pair_l (ZF.modelsKP Z)
  have wW := ZF.v_ordinal_mem_l I₀ Z b.rank (b.measurable.1.1.transitive α b.αm ω b.above)
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) b.omega).mp (acc.inv wW)
  obtain ⟨S₀,tc⟩ := ZF.tc_exists_l I₀ Z A
  have real x (_ : Relative.La_d S₀ x) : Fn0_d ω ω x ↔ M.mem x A :=
    ⟨fun h => (b.reals.2 x).mpr (fn0_function_l (ZF.modelsKP Z) h),
      fun h => fn0_of_function_l (ZF.modelsKP Z) ((b.reals.2 x).mp h)⟩
  obtain ⟨D₀,measured,long⟩ := cr_measured_sharp_l zC b.omega std tc real b.measurable
    b.αm b.above b.regular b.μa b.asize
  have eq := Cr_sharp_club_d.eq_l Z b.regular measured sharp
  subst D₀
  -- 反射所得的 D 本身给出决定证书，只需恢复顶条件的规范检查名。
  obtain ⟨o,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have top := (b.product.empty_top_l Z b.omega empty).1
  obtain ⟨s,cs,_,_⟩ := zf_check_l M Z top ω
  obtain ⟨t,ct,_,_⟩ := zf_check_l M Z top α
  refine ⟨J,D,tasks,sharp,⟨o,s,t,empty,cs,ct,fun r => ?_⟩,long,law⟩
  have read := cr_top_checks_l Z (P := P) (R := R) (σ := σ) (r := r) empty cs ct
  exact ⟨fun h => ⟨sub r h,read.mp ((law r).mp h)⟩,fun h => (law r).mpr (read.mpr h.2)⟩

end YesMetaZFC.SetTheory.Stationary
