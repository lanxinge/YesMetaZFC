import YesMetaZFC.SetTheory.Pmax.Condition.FamilyBudget
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessSeed
import YesMetaZFC.SetTheory.Pmax.Parameter.BoundedMatrix
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 同一 Pmax 准备扩张中的带参数见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

noncomputable def Co_witness_in_d (K : M.Models KP) (ψ : Co_matrix_m 2) (Y κ j J A x : M.Domain) : Prop :=
  ∃ u y D f, M.mem u Y ∧ M.mem y Y ∧ M.mem D Y ∧ M.mem f Y ∧
    Rd_entry_d x u j ∧ M.TransitiveSet D ∧ M.mem y D ∧ M.IsSetInjectionFromTo (kp_pair_l K) f D κ ∧
    Co_matrix_truth_d J A ψ (Fin.cases u (fun _ => y))

private noncomputable def co_witness_check_m {d} (ψ : Co_matrix_m 2) (κ j J A x : Term d) : Formula 1 (d+4) :=
  let lift := rt_lift_m 4
  .conj (rd_entry0_m (lift x) (.bound 0) (lift j))
    (.conj (Formula.isTransitive (.bound 2)) (.conj (.mem (.bound 1) (.bound 2))
      (.conj (co_inj0_m (.bound 2) (lift κ) (.bound 3))
        (co_matrix_lower_m ψ (lift J) (lift A) (Fin.cases (.bound 0) fun _ => .bound 1)))))

private theorem co_witness_check_closed_l {d} (ψ : Co_matrix_m 2) (κ j J A x : Term d)
    (hk : κ.freeSupport = []) (hj : j.freeSupport = []) (hJ : J.freeSupport = [])
    (hA : A.freeSupport = []) (hx : x.freeSupport = []) :
    (co_witness_check_m ψ κ j J A x).FreeClosed := by
  have lift (t : Term d) (h : t.freeSupport = []) : (rt_lift_m 4 t).freeSupport = [] := by
    simpa [rt_lift_m] using h
  exact ⟨rd_entry0_m_freeClosed _ _ _ (lift x hx) rfl (lift j hj),
    Formula.isTransitive_freeClosed _ rfl,⟨rfl,rfl⟩,co_inj0_m_freeClosed _ _ _ rfl (lift κ hk) rfl,
    co_matrix_closed_l ψ _ _ _ (lift J hJ) (lift A hA) (Fin.cases rfl fun _ => rfl)⟩

private theorem co_witness_check_delta_l {d} (ψ : Co_matrix_m 2) (κ j J A x : Term d) :
    (co_witness_check_m ψ κ j J A x).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.conj (Formula.isTransitive_delta0 _)
    (.conj (.mem ..) (.conj (co_inj0_delta_l ..) (co_matrix_delta_l ψ ..))))

private theorem co_witness_check_sat_l (K : M.Models KP) {d} (ψ : Co_matrix_m 2)
    (η : Env M (d+4)) (κ j J A x : Term d) :
    Formula.satisfies η (co_witness_check_m ψ κ j J A x) ↔
      Rd_entry_d ((rt_lift_m 4 x).eval η) (η.bound 0) ((rt_lift_m 4 j).eval η) ∧
        M.TransitiveSet (η.bound 2) ∧ M.mem (η.bound 1) (η.bound 2) ∧
        M.IsSetInjectionFromTo (kp_pair_l K) (η.bound 3) (η.bound 2) ((rt_lift_m 4 κ).eval η) ∧
        Co_matrix_truth_d ((rt_lift_m 4 J).eval η) ((rt_lift_m 4 A).eval η) ψ (Fin.cases (η.bound 0) fun _ => η.bound 1) := by
  simp only [co_witness_check_m,Formula.satisfies_conj_iff,rd_entry0_sat_l K.1,
    Formula.satisfies_isTransitive_iff,Formula.satisfies_mem_iff,co_inj0_sat_l K.1,co_matrix_sat_l K.1,
    co_inj0_iff_l K]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (Iff.of_eq (congrArg (Co_matrix_truth_d _ _ ψ) (funext (Fin.cases rfl fun _ => rfl)))))))

/-- 有界矩阵、实际取值和见证大小在同一条有界公式中检查。 -/
noncomputable def co_witness_m {d} (ψ : Co_matrix_m 2) (Y κ j J A x : Term d) : Formula 1 d :=
  rt_bexists_m 4 Y (co_witness_check_m ψ κ j J A x)

theorem co_witness_m_freeClosed {d} (ψ : Co_matrix_m 2) (Y κ j J A x : Term d)
    (hY : Y.freeSupport = []) (hk : κ.freeSupport = []) (hj : j.freeSupport = [])
    (hJ : J.freeSupport = []) (hA : A.freeSupport = []) (hx : x.freeSupport = []) :
    (co_witness_m ψ Y κ j J A x).FreeClosed :=
  rt_bexists_closed_l _ _ hY (co_witness_check_closed_l ψ κ j J A x hk hj hJ hA hx)

theorem co_witness_delta_l {d} (ψ : Co_matrix_m 2) (Y κ j J A x : Term d) :
    (co_witness_m ψ Y κ j J A x).IsDelta0 :=
  rt_bexists_delta_l _ (co_witness_check_delta_l ψ κ j J A x)

theorem co_witness_sat_l (K : M.Models KP) {d} (ψ : Co_matrix_m 2) (ρ : Env M d) (Y κ j J A x : Term d) :
    Formula.satisfies ρ (co_witness_m ψ Y κ j J A x) ↔
      Co_witness_in_d K ψ (Y.eval ρ) (κ.eval ρ) (j.eval ρ) (J.eval ρ) (A.eval ρ) (x.eval ρ) := by
  refine (rt_bexists_sat_l ρ ..).trans ?_
  have read (w : Fin 4 → M.Domain) :
      Formula.satisfies (rt_push_d ρ 4 w) (co_witness_check_m ψ κ j J A x) ↔
      Rd_entry_d (x.eval ρ) (w 0) (j.eval ρ) ∧ M.TransitiveSet (w 2) ∧ M.mem (w 1) (w 2) ∧
        M.IsSetInjectionFromTo (kp_pair_l K) (w 3) (w 2) (κ.eval ρ) ∧
        Co_matrix_truth_d (J.eval ρ) (A.eval ρ) ψ (Fin.cases (w 0) fun _ => w 1) := by
    have h := co_witness_check_sat_l K ψ (rt_push_d ρ 4 w) κ j J A x
    rw [show (rt_push_d ρ 4 w).bound 0 = w 0 from rt_push_new_l ρ w (0 : Fin 4),
      show (rt_push_d ρ 4 w).bound 1 = w 1 from rt_push_new_l ρ w (1 : Fin 4),
      show (rt_push_d ρ 4 w).bound 2 = w 2 from rt_push_new_l ρ w (2 : Fin 4),
      show (rt_push_d ρ 4 w).bound 3 = w 3 from rt_push_new_l ρ w (3 : Fin 4)] at h
    simpa only [rt_lift_eval_l] using h
  constructor
  · rintro ⟨w,inside,wit⟩
    exact_pack ⟨w 0,w 1,w 2,w 3,inside 0,inside 1,inside 2,inside 3,(read w).mp wit⟩
  · rintro ⟨u,y,D,f,hu,hy,hD,hf,proof⟩
    let w : Fin 4 → M.Domain := fun i => [u,y,D,f].get i
    exact ⟨w,Fin.cases hu (Fin.cases hy (Fin.cases hD (Fin.cases hf fun i => i.elim0))),(read w).mpr proof⟩

private noncomputable def co_witness_body_m (ψ : Co_matrix_m 2) : Formula 1 6 :=
  co_witness_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

private theorem co_witness_body_closed_l (ψ : Co_matrix_m 2) : (co_witness_body_m ψ).FreeClosed :=
  co_witness_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

noncomputable def co_witness_hc_m (ψ : Co_matrix_m 2) : Kh_form_m 6 :=
  Kh_form_m.of_formula_l (co_witness_body_m ψ) (co_witness_body_closed_l ψ)

theorem co_witness_hc_truth_l (ψ : Co_matrix_m 2) {A : M.Domain} {S : M.Domain → Prop}
    (tr : ∀ x, S x → ∀ t, M.mem t x → S t) (v : Fin 6 → M.Domain) (hv : ∀ i, S (v i)) :
    Kh_truth_d A S (co_witness_hc_m ψ) v ↔ Co_witness_in_d kp ψ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) :=
  (kh_delta0_truth_l Z.1 A tr (co_witness_body_m ψ) (co_witness_body_closed_l ψ) (co_witness_delta_l ψ ..)
    v hv (hv 0)).trans (co_witness_sat_l kp ψ (⟨v,fun _ => v 0⟩ : Env M 6) ..)

/-- 原取值、大小图和矩阵沿同一条初等腿同时运输。 -/
theorem co_witness_move_l (Z₀ : M.Models ZF) {ω X c R Y d S f κ j J A x k g I' B y : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z₀)) ω c d X Y f)
    (kk : Rd_entry_d κ k f) (jj : Rd_entry_d j g f) (ii : Rd_entry_d J I' f)
    (aa : Rd_entry_d A B f) (xx : Rd_entry_d x y f)
    {ψ : Co_matrix_m 2} (proof : Co_witness_in_d (ZF.modelsKP Z₀) ψ X κ j J A x) :
    Co_witness_in_d (ZF.modelsKP Z₀) ψ Y k g I' B y := by
  obtain_dep ⟨u,v,D,h,hu,hv,hD,hh,wit⟩ := proof
  obtain_dep ⟨u',hu',uu⟩ := map.1.1.2.2 u hu
  obtain_dep ⟨v',hv',vv⟩ := map.1.1.2.2 v hv
  obtain_dep ⟨D',hD',DD⟩ := map.1.1.2.2 D hD
  obtain_dep ⟨h',hh',img⟩ := map.1.1.2.2 h hh
  let ρ : Env M 10 := ⟨fun i => [u,v,D,h,u,κ,j,J,A,x].get i,fun _ => u⟩
  let σ : Env M 10 := ⟨fun i => [u',v',D',h',u',k,g,I',B,y].get i,fun _ => u'⟩
  have entries : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) f :=
    Fin.cases uu (Fin.cases vv (Fin.cases DD (Fin.cases img (Fin.cases uu
      (Fin.cases kk (Fin.cases jj (Fin.cases ii (Fin.cases aa (Fin.cases xx fun i => i.elim0)))))))))
  let t (i : Fin 6) : Term 6 := .bound i
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z₀)) Z₀ hw trX trY src dst map (co_witness_check_m ψ (t 1) (t 2) (t 3) (t 4) (t 5))
    (co_witness_check_closed_l ψ _ _ _ _ _ rfl rfl rfl rfl rfl) (co_witness_check_delta_l ψ ..) ρ σ entries
  exact_pack ⟨u',v',D',h',hu',hv',hD',hh',(co_witness_check_sat_l (ZF.modelsKP Z₀) ψ σ (t 1) (t 2) (t 3) (t 4) (t 5)).mp
    (move.mp ((co_witness_check_sat_l (ZF.modelsKP Z₀) ψ ρ (t 1) (t 2) (t 3) (t 4) (t 5)).mpr wit))⟩

private noncomputable def co_witness_matrix_m (ψ : Co_matrix_m 2) : Formula 1 4 :=
  co_matrix_lower_m ψ (.bound 2) (.bound 3) (Fin.cases .newest (fun _ => .bound 1))

private theorem co_witness_matrix_sat_l (ext : Extensional M) (ψ : Co_matrix_m 2) (u y NS A : M.Domain) :
    Formula.satisfies (⟨fun i => [u,y,NS,A].get i,fun _ => A⟩ : Env M 4) (co_witness_matrix_m ψ) ↔
      Co_matrix_truth_d NS A ψ (Fin.cases u (fun _ => y)) := by
  let ρ : Env M 4 := ⟨fun i => [u,y,NS,A].get i,fun _ => A⟩
  change Formula.satisfies ρ (co_witness_matrix_m ψ) ↔ _
  refine (co_matrix_sat_l ext ψ ρ (.bound 2) (.bound 3) (Fin.cases .newest (fun _ => .bound 1))).trans ?_
  exact Iff.of_eq (congrArg (Co_matrix_truth_d NS A ψ) (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

/-- 从已经实现句子的背景，用同一组实际树和测度准备出严格加强。
    见证、其遗传大小和原历史的指定取值在准备后的同一个条件中成立。 -/
theorem co_witness_prepared_l {ω Ω μ Λ A z p x : M.Domain} (budget : Co_family_budget_d CM ω Ω Λ A)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (hμ : M.IsHartogsNumber I μ Ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (witness : ∀ NS, Ns_ideal_d Ω NS → ∀ u, Hmem_d I μ u →
      ∃ y, Hmem_d I μ y ∧ Co_matrix_truth_d NS A ψ (Fin.cases u (fun _ => y))) :
    ∃ (p₁ s b : M.Domain) (v : Fin 29 → M.Domain) (q : Co_prepared_q_d CM ω Ω A z P.D p s b v),
      ∃ code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p₁,
        v 8 = z ∧ v 9 = P.k.val ∧ v 10 = P.J.val ∧ v 25 = P.c ∧ v 26 = P.a.val ∧
        Kh_counted_in_d q.D ω p ∧ Co_strength_at_d Z P (q.condition_l CM code) (v 23) ∧
        Co_witness_in_d kp ψ q.D q.k.val (v 23) q.J.val q.A₀ x := by
  obtain_dep ⟨b,hb⟩ := P.parameter
  obtain_dep ⟨B,root⟩ := P.row_l Z wf hw
  have wP : M.mem ω P.D := Eq.mp (congrArg (fun u => M.mem u P.D) P.omega_eq) P.w.property
  have ωP : (⟨ω,wP⟩ : (smdl_structure_l I (R := P.R) root.model.1.2.1).Domain) = P.w :=
    Subtype.ext P.omega_eq.symm
  have param : Co_parameter_witness_d root.kp ⟨ω,wP⟩ ⟨P.k.val,root.kappa_mem⟩ P.a b := by
    rw [ωP]
    exact hb
  let cert {NS C : M.Domain} (s : Co_c1_seed_d CM ω Ω z P.c P.D P.k.val P.J.val P.a.val NS C)
      (e : M.Domain) : Prop :=
    ∃ u y D f, Rt_tuple_d (fun i : Fin 6 => [s.p,u,y,A,D,f].get i) e ∧ Rd_entry_d x u (s.v 23) ∧
      M.TransitiveSet D ∧ M.mem y D ∧ M.IsSetInjectionFromTo I f D Ω ∧
      Co_matrix_truth_d NS A ψ (Fin.cases u (fun _ => y))
  have closed : (co_witness_matrix_m ψ).FreeClosed :=
    co_matrix_closed_l ψ _ _ _ rfl rfl (Fin.cases rfl (fun _ => rfl))
  have bounded : (co_witness_matrix_m ψ).IsDelta0 := co_matrix_delta_l ψ ..
  obtain_dep ⟨v,s,q,hz,hk,hJ,hc,ha,proof⟩ := co_prepare_budget_l CM budget (@cert)
    (fun Y κ j J A => Co_witness_in_d kp ψ Y κ j J A x)
    hw wf hΩ zero root wP P.a.property b.property param P.code
    (fun ns pow powC => by
      obtain_dep ⟨s,e,u,y,D,f,eC,code,xu,tr,yd,inj,sat⟩ :=
        co_witness_seed_l CM hw hΩ hμ ns zero root P.count P.a.property P.iterable xP
          budget.regular budget.first_lt budget.layer pow powC budget.parameter_mem (co_witness_matrix_m ψ)
          (fun u hu => (witness _ ns u hu).imp fun y ⟨hy,sat⟩ => ⟨hy,(co_witness_matrix_sat_l Z.1 ψ u y _ A).mpr sat⟩)
      exact_pack ⟨s,e,eC,u,y,D,f,code,xu,tr,yd,inj,(co_witness_matrix_sat_l Z.1 ψ u y _ A).mp sat⟩)
    (by
      intro NS C U cD RD cC RC g e e₀ k j n Y J' A' s trU trC src dst map wU mark ee kΩ jr nNS fix keep oldNS aTrace
      obtain_dep ⟨u,y,D,f,code,xu,trD,yd,inj,sat⟩ := mark
      obtain_dep ⟨v,w,_,_,ve,we,xw,trv,yv,iv,truth⟩ :=
        co_witness_seed_pull_l CM hw trU trC src dst map s code ee (fix x xP) xu trD yd inj closed bounded
          ((co_witness_matrix_sat_l Z.1 ψ u y _ A).mpr sat)
      have eqj := map.1.2 _ _ _ (we 23) jr
      have wk : Rd_entry_d (w 18) Ω g := s.height ▸ we 18
      have wn : Rd_entry_d (w 19) NS g := s.ns ▸ we 19
      have eqk := map.1.2 _ _ _ wk kΩ
      have eqn := map.1.2 _ _ _ wn nNS
      have inside i := map.1.1.input_mem_of_pairMember (ve i)
      have wfix := map.omega_l I Z hw trU trC src dst wU
      have nat := map.natural_l Z hw trU trC src dst wU
      have real (a : M.Domain) (aU : M.mem a U) : M.mem a (v 3) ↔ M.mem a A := by
        obtain_dep ⟨c,_,ac⟩ := map.1.1.2.2 a aU
        have fixed (aReal : Fn0_d ω ω a) : a = c := map.1.1.1.2 a a c
          (map.fixed_function_l Z hw trU trC src dst wfix nat wU aU aReal (fun _ _ h => nat _ (aReal.bound_l h).2)) ac
        have actual t (h : M.mem t A) : Fn0_d ω ω t := by
          obtain_dep ⟨_,_,_,proj⟩ := (budget.pos_eq t).mp h
          exact fn0_of_function_l kp proj.1
        refine (map.member_l I Z hw src dst ac (ve 3)).trans ⟨fun h => ?_,fun h => ?_⟩
        · exact (fixed ((map.function_l Z hw trU trC src dst wfix wfix ac).mpr (actual c h))).symm ▸ h
        · exact (fixed (actual a h)) ▸ h
      have mat := (co_witness_matrix_sat_l Z.1 ψ (v 1) (v 2) (w 19) (v 3)).mp truth
      have same := co_matrix_trace_l (J := n) (J' := J') (A := v 3) (A' := A') trU
        (fun a aU => (oldNS a aU).symm)
        (fun a aU => (real a aU).trans ⟨fun aA => (aTrace a).mpr ⟨aA,keep a aU⟩,
          fun aA => ((aTrace a).mp aA).1⟩) ψ (Fin.cases (v 1) (fun _ => v 2))
        (Fin.cases (inside 1) (fun _ => inside 2))
      exact_pack ⟨v 1,v 2,v 4,v 5,keep _ (inside 1),keep _ (inside 2),keep _ (inside 4),keep _ (inside 5),
        eqj ▸ xw,trv,yv,eqk ▸ iv,same.mp (eqn ▸ mat)⟩)
  obtain ⟨p₁,code⟩ := q.code
  obtain_dep ⟨small,strength⟩ := q.lt_at_l CM P code hz hc hk hJ ha
  exact_pack ⟨p₁,s,b.val,v,q,code,hz,hk,hJ,hc,ha,small,strength,proof⟩

/-- 原生小模型本身含有见证的最小传递闭包、内部大小证书和指定矩阵的真值。 -/
theorem Co_prepared_q_d.witness_l {ω Ω A z X p s b x : M.Domain} {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z X p s b v) {ψ : Co_matrix_m 2}
    (h : Co_witness_in_d kp ψ q.D q.k.val (v 23) q.J.val q.A₀ x) :
    let N := smdl_structure_l I (R := q.R) q.src.1.2.1
    ∃ (u y : N.Domain), Rd_entry_d x u.val (v 23) ∧
      (∃ C, Tc_d y C ∧ N.CardinalLessOrEqual (kp_pair_l q.kpD) C q.k) ∧
      Co_matrix_truth_d q.J (⟨q.A₀,q.A_mem⟩ : N.Domain) ψ (Fin.cases u (fun _ => y)) := by
  let N := smdl_structure_l I (R := q.R) q.src.1.2.1
  obtain_dep ⟨u,y,D,f,hu,hy,hD,hf,xu,tr,yd,inj,sat⟩ := h
  let d : N.Domain := ⟨D,hD⟩
  let a : N.Domain := ⟨u,hu⟩
  let b : N.Domain := ⟨y,hy⟩
  let a₀ : N.Domain := ⟨q.A₀,q.A_mem⟩
  have mem (a b : N.Domain) := smem_member_l I q.src.1 q.src.2 a b
  have td : N.TransitiveSet d := fun x hx y hy => (mem y d).mpr (tr x.val ((mem x d).mp hx) y.val ((mem y x).mp hy))
  obtain_dep ⟨C,tc⟩ := tc_within_l (Co_zf_core_d.separates_l (co_cut_core_l q.theory)) td ((mem b d).mpr yd)
  have injection := (co_injection_inside_l Z q.src q.transitive q.kpD hD q.k.property hf).mpr inj
  have small := co_injection_restrict_l q.kpD (tc.2.2 d td ((mem b d).mpr yd)) injection
  have ei : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have move := co_matrix_image_l q.kpD.1 Z.1 (Subtype.val : N.Domain → M.Domain) ei
    (smem_full_l I q.src q.transitive) (J := q.J) (A := a₀) ψ (Fin.cases a (fun _ => b))
  let σ : Fin 2 → N.Domain := Fin.cases a (fun _ => b)
  let τ : Fin 2 → M.Domain := Fin.cases u (fun _ => y)
  have env : (Subtype.val : N.Domain → M.Domain) ∘ σ = τ := by
    funext i
    exact Fin.cases (motive := fun i : Fin 2 => (σ i).val = τ i) rfl (fun _ => rfl) i
  exact ⟨a,b,xu,⟨C,tc,small⟩,move.mpr (env.symm ▸ sat)⟩

end YesMetaZFC.SetTheory.Pmax
