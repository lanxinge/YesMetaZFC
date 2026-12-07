import YesMetaZFC.SetTheory.Stationary.CountableSharpShortSyntax
import YesMetaZFC.Model.Forcing.Order.QueryAttempt
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.SetTheory.Stationary.BadShell
import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.Stationary.SingleTowerSeedCollapse

/-! # R1a 的原小滤子坏壳见证 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 两种符号都要求查询值属于全部实参数的任务域。 -/
noncomputable def cr_query_m (s : Bool) : Formula 1 3 :=
  .existsE (.existsE (.conj
    (baire_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1))
    (.conj (cr_tasks_m (.bound 2) (.bound 1) .newest) (.conj (.mem (.bound 4) .newest)
      (if s then cr_sharp_m (.bound 2) (.bound 1) (.bound 3) (.bound 4)
       else .neg (cr_sharp_m (.bound 2) (.bound 1) (.bound 3) (.bound 4)))))))

theorem cr_query_closed_l (s : Bool) : (cr_query_m s).FreeClosed := by
  cases s <;> simp -implicitDefEqProofs [cr_query_m,Definitional.Formula.FreeClosed,
    cr_tasks_m_freeClosed,cr_sharp_m_freeClosed]

theorem cr_query_sat_l (Z : M.Models ZF) (s : Bool) (ρ : Env M 3) :
    Formula.satisfies ρ (cr_query_m s) ↔ ∃ A J, Baire_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 0) A ∧
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 0) A J ∧ M.mem (ρ.bound 2) J ∧
      (if s then Cr_sharp_d Z (ρ.bound 0) A (ρ.bound 1) (ρ.bound 2)
       else ¬ Cr_sharp_d Z (ρ.bound 0) A (ρ.bound 1) (ρ.bound 2)) := by
  cases s <;> simp only [cr_query_m,Bool.false_eq_true,ite_false,ite_true,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,baire_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1,cr_tasks_sat_l Z,
    Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,cr_sharp_sat_l Z] <;> rfl

noncomputable def cr_query_force_m (s : Bool) : Formula 1 7 :=
  .existsE (.existsE (.conj (check_m (.bound 6) (.bound 4) (.bound 1))
    (.conj (check_m (.bound 6) (.bound 5) .newest)
      (force_at_m (cr_query_m s) (fun i => ([.bound 1,.newest,.bound 7] : List (Term 9)).get i)
        (.bound 2) (.bound 3) (.bound 2) (.bound 8)))))

theorem cr_query_force_closed_l (s : Bool) : (cr_query_force_m s).FreeClosed := by
  simp only [cr_query_force_m,Definitional.Formula.FreeClosed]
  exact ⟨check_m_freeClosed _ _ _ rfl rfl rfl,check_m_freeClosed _ _ _ rfl rfl rfl,
    force_at_closed_l _ _ _ _ _ _ (cr_query_closed_l s)
      (fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i) rfl rfl rfl rfl⟩

theorem cr_query_force_read_l (hE : Extensional M) (s : Bool) (ρ : Env M 7) :
    Formula.satisfies ρ (cr_query_force_m s) ↔ ∃ u v,
      Check_d M (ρ.bound 4) (ρ.bound 2) u ∧ Check_d M (ρ.bound 4) (ρ.bound 3) v ∧
      Forces_d M (ρ.bound 0) (ρ.bound 1) (ρ.bound 0) (cr_query_m s)
        ⟨fun i => [u,v,ρ.bound 5].get i,fun _ => u⟩ (ρ.bound 6) := by
  simp only [cr_query_force_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    check_sat_l M hE,force_at_sat_l]
  apply exists_congr; intro u
  apply exists_congr; intro v
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact forces_env_l hE _ (cr_query_closed_l s) _ _ (fun i => Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i) _

set_option maxHeartbeats 500000 in
/-- 接受原根条件时，直接从原名字的值读取有效查询及其符号。 -/
theorem cr_query_accepted_l (Z : M.Models ZF) {Q T b p w α τ : M.Domain}
    (O : Cond_order_d M Q T Q) {G : M.Domain → Prop} (g : Generic_d M Q T Q G)
    (gb : G b) (gp : G p) (s : Bool)
    (force : Formula.satisfies (⟨fun i => [Q,T,w,α,b,τ,p].get i,fun _ => b⟩ : Env M 7)
      (cr_query_force_m s)) :
    let L := extension_l M Z Q T Q G
    let ZL := preserves_zf_l O Z g
    ∀ {r : L.Domain}, Qval_d M Q T Q G τ r →
      ∃ w' α' A J, Gval_d M Q T Q G w w' ∧ Gval_d M Q T Q G α α' ∧
        Baire_d (kp_pair_l (ZF.modelsKP ZL)) w' A ∧
        Cr_task_domain_d (kp_pair_l (ZF.modelsKP ZL)) w' A J ∧ L.mem r J ∧
        (if s then Cr_sharp_d ZL w' A α' r else ¬ Cr_sharp_d ZL w' A α' r) := by
  dsimp only
  intro r rv
  let arg : Env M 7 := ⟨fun i => [Q,T,w,α,b,τ,p].get i,fun _ => b⟩
  obtain_dep ⟨u,v,cu,cv,f⟩ := (cr_query_force_read_l Z.1 s arg).mp force
  obtain_dep ⟨e,check,_,_⟩ := check_map_l O Z g gb
  let L := extension_l M Z Q T Q G
  let ZL := preserves_zf_l O Z g
  let ρ : Env M 3 := ⟨fun i => [u,v,τ].get i,fun _ => u⟩
  let η : Env L 3 := ⟨fun i => [e w,e α,r].get i,fun _ => e w⟩
  have env : Env_val_d Z ρ η := by
    intro t
    cases t with
    | bound i => exact Fin.cases (check w u cu) (Fin.cases (check α v cv) (Fin.cases rv (fun i => Fin.elim0 i))) i
    | free _ => exact check w u cu
  change Forces_d M Q T Q (cr_query_m s) ρ p at f
  have sat := (forcing_truth_l O Z g (cr_query_m s) (cr_query_closed_l s) ρ η env).mp ⟨p,gp,f⟩
  obtain_dep ⟨A,J,ba,tasks,rJ,h⟩ := (cr_query_sat_l ZL s η).mp sat
  exact_pack ⟨e w,e α,A,J,⟨b,u,gb,cu,check w u cu⟩,⟨b,v,gb,cv,check α v cv⟩,ba,tasks,rJ,h⟩

set_predicate_rule cr_bad_order := cond_order_sat_l
set_predicate_rule cr_bad_generic := gset_sat_l
set_predicate_rule cr_bad_value := nv_value_sat_l
set_predicate_rule cr_bad_support := supp_sat_l

@[simp] private theorem cr_query_rel_closed_l (s : Bool) {n} (X : Term n) (v : Fin 7 → Term n)
    (hX : X.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (lr_rel_m (cr_query_force_m s) X v).FreeClosed :=
  lr_rel_closed_l _ (cr_query_force_closed_l s) _ _ hX hv

set_predicate Cr_bad_witness_d / cr_bad_witness_m (X U w α D) in M using (Extensional M) :=
  ⟪∃ q t b τ p h S x,
    q ∈ U ∧ t ∈ U ∧ q ∈ X ∧ t ∈ X ∧ b ∈ X ∧ τ ∈ X ∧ p ∈ X ∧ w ∈ X ∧ α ∈ X ∧ S ∈ X ∧
    cr_bad_order(q,t,q) ∧ cr_bad_generic(q,t,q,X,h) ∧ b ∈ h ∧ p ∈ h ∧
    cr_bad_support(q,S) ∧ cr_bad_value(h,S,τ,x) ∧
    ((lr_rel_anchor_sat_l[⟨cr_query_force_m true,cr_query_force_closed_l true⟩]
        (X,rowₛ[q,t,w,α,b,τ,p]) ∧ ¬ x ∈ D) ∨
      (lr_rel_anchor_sat_l[⟨cr_query_force_m false,cr_query_force_closed_l false⟩]
        (X,rowₛ[q,t,w,α,b,τ,p]) ∧ x ∈ D))⟫

private set_predicate cr_shell_iso_native_d / cr_shell_iso_m (X Y F) in M using (Extensional M)
    satisfies cr_shell_iso_shape_l :=
  ⟪Formula.satisfies_isTransitive_iff(Y) ∧ fn0_sat_l(X,Y,F) ∧
    (∀ y ∈ Y, ∃ x, rd_entry0_sat_l(x,y,F)) ∧
    (∀ a b x y, rd_entry0_sat_l(a,x,F) → rd_entry0_sat_l(b,y,F) → (a ∈ b ↔ x ∈ y)) ∧
    ∀ a b y, rd_entry0_sat_l(a,y,F) → rd_entry0_sat_l(b,y,F) → Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

theorem cr_shell_iso_sat_l (hE : Extensional M) {n} (ρ : Env M n) (X Y F : Term n) :
    Formula.satisfies ρ (cr_shell_iso_m X Y F) ↔ M.TransitiveSet (Y.eval ρ) ∧
      Mc_iso_d (X.eval ρ) (Y.eval ρ) (F.eval ρ) := by
  rw [cr_shell_iso_shape_l (M := M) hE]
  exact ⟨fun h => ⟨h.1,⟨⟨h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩⟩,
    fun h => ⟨h.1,h.2.function,h.2.onto,h.2.member,h.2.injective⟩⟩

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 坏点同时记录原可数初等壳、传递坍塌、实际小滤子及其相反真值。 -/
set_predicate Cr_bad_shell_d / cr_bad_shell_m (ω χ α W D X) in M using I, (Extensional M) :=
  ⟪Bh_elem_d(ω,W,X) ∧ Formula.satisfies_cardinalLessOrEqual_iff(X,ω) ∧
    ω ∈ X ∧ χ ∈ X ∧ α ∈ X ∧ ∃ Y F w κ β U,
      cr_shell_iso_sat_l(X,Y,F) ∧ rd_entry0_sat_l(ω,w,F) ∧ rd_entry0_sat_l(χ,κ,F) ∧
      rd_entry0_sat_l(α,β,F) ∧ v_sat_l(κ,U) ∧ Cr_bad_witness_d(Y,U,w,β,D)⟫

/-- R1a 中的坏壳族是原幂集上的实际分离。 -/
theorem cr_bad_shell_set_l (Z : M.Models ZF) (ω χ α W D : M.Domain) :
    ∃ A, ∀ X, M.mem X A ↔ Cr_bad_shell_d I ω χ α W D X := by
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z W
  let ρ : Env M 5 := ⟨fun i => [D,W,α,χ,ω].get i,fun _ => W⟩
  let φ : UnarySchema 5 := {
    code := closedₛ cr_bad_shell_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ ρ P
  have law X : φ.denote ρ X ↔ Cr_bad_shell_d I ω χ α W D X :=
    readₛ cr_bad_shell_sat_l I Z.1 (ρ.push X) ..
  refine ⟨A,fun X => (sep X).trans ((and_congr_right fun _ => law X).trans ?_)⟩
  exact ⟨And.right,fun hx => ⟨(power X).mpr (hx.1.subset_l I),hx⟩⟩

omit I in
/-- 任一接受坏壳条件的真实塔滤子，在原塔目标的种子处产生坏见证。
    种子的坍塌与已有坍塌逐字相同，指定参数恢复为地面的检查值。 -/
theorem ct_bad_shell_seed_l (CM : M.Models ZFC) {ω δ V P R χ α X D A : M.Domain}
    (hw : M.IsOmega ω) (woodin : LargeCardinal.Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ V)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    (xV : M.mem X V) (xt : M.TransitiveSet X) (un : M.IsUnionOf X A)
    (params : M.mem ω X ∧ M.mem χ X ∧ M.mem α X)
    (bad : ∀ x, M.mem x A → Cr_bad_shell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω χ α X D x)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (ga : G A) :
    let Z := ZFC.models_zf_l CM
    let E := extension_l M Z P R P G
    let N := ft_structure_l Z order g
    ∀ (i : M.Domain → E.Domain), Function.Injective i →
      (∀ a y, E.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y) →
      (∀ a, Gval_d M P R P G a (i a)) →
    ∀ (π : N.Domain → E.Domain), Function.Injective π →
      (∀ a y, E.mem y (π a) ↔ ∃ x, N.mem x a ∧ π x = y) →
      (∀ p, Ct_copy_d CM order g i p (π p)) →
    ∀ {D₀ : N.Domain}, Ft_image_d Z order g D D₀ →
      ∃ B w k β U : N.Domain, π B = i X ∧ π w = i ω ∧ π k = i χ ∧ π β = i α ∧
        V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l
          (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l _ carrier) order g)))) k U ∧
        Cr_bad_witness_d B U w β D₀ := by
  dsimp only
  intro i ii ifull ic π pi pf copies D₀ di
  let Z := ZFC.models_zf_l CM
  let J := kp_pair_l (ZF.modelsKP Z)
  let N := ft_structure_l Z order g
  let ref := Ct_carrier_d.refines_l J carrier
  let ZN := ZFC.models_zf_l (ft_models_zfc_l CM hw rank ref order g)
  let K := kp_pair_l (ZF.modelsKP ZN)
  obtain_dep ⟨s,B,F,_,tr,iso,be,_,_,fixed,select⟩ :=
    ct_seed_collapse_l CM hw woodin rank carrier order g i ii ifull ic π pi pf copies xV xt
  obtain ⟨A₀,aimage⟩ := ft_image_total_l Z order g A
  have sA := (select A (g.proper A ga).1 un A₀ aimage).mpr ga
  obtain ⟨ω₀,wi⟩ := ft_image_total_l Z order g ω
  obtain ⟨χ₀,ki⟩ := ft_image_total_l Z order g χ
  obtain ⟨α₀,ai⟩ := ft_image_total_l Z order g α
  obtain ⟨X₀,xi⟩ := ft_image_total_l Z order g X
  let ρ : Env M 6 := ⟨fun i => [ω,χ,α,X,D,A].get i,fun _ => X⟩
  let η : Env N 6 := ⟨fun i => [ω₀,χ₀,α₀,X₀,D₀,A₀].get i,fun _ => X₀⟩
  let ψ := Formula.forallMem (.bound (5 : Fin 6)) (cr_bad_shell_m (𝒞 := kpair_convention_l)
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)
  have cl : ψ.FreeClosed := ⟨⟨rfl,rfl⟩,cr_bad_shell_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  have images : ∀ i, Ft_image_d Z order g (ρ.bound i) (η.bound i) :=
    Fin.cases wi (Fin.cases ki (Fin.cases ai (Fin.cases xi (Fin.cases di (Fin.cases aimage (fun k => Fin.elim0 k))))))
  have gp : Formula.satisfies ρ ψ := (Formula.satisfies_forallMem_iff ρ _ _).mpr
    (fun x hx => (cr_bad_shell_sat_l J Z.1 (ρ.push x) ..).mpr (bad x hx))
  have np := (ft_project_elementary_l CM hw rank ref order g ψ cl ρ η images).mpr gp
  have sb : Cr_bad_shell_d K ω₀ χ₀ α₀ X₀ D₀ s :=
    (cr_bad_shell_sat_l K ZN.1 (η.push s) ..).mp ((Formula.satisfies_forallMem_iff η _ _).mp np s sA)
  obtain_dep ⟨_,_,_,_,_,B',F',w,k,β,U,⟨tr',iso'⟩,ww,kk,αβ,vr,witness⟩ := sb
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l ZN) iso.toMc_map_d iso'.toMc_map_d tr tr'
  have points (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
    obtain_dep ⟨_,_,_,_,stat⟩ := ref.valid a (g.proper a ha).1
    exact stat.2.2.1
  have same {u : M.Domain} {v r : N.Domain} (hv : Ft_image_d Z order g u v)
      (hr : Rd_entry_d (M := N) v r F) (uX : M.mem u X) : π r = i u := by
    obtain_dep ⟨q,⟨p,hp,pq⟩,read⟩ := fixed u uX
    have eq := (ft_image_eq_l Z order g points hv hp).mpr rfl
    exact ((fn0_function_l (ZF.modelsKP ZN) iso.function).1.2 v r q hr (eq.symm ▸ pq)) ▸ read
  exact_pack ⟨B,w,k,β,U,be,same wi ww params.1,same ki kk params.2.1,same ai αβ params.2.2,vr,witness⟩

end YesMetaZFC.SetTheory.Stationary
