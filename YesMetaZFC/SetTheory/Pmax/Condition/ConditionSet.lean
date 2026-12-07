import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck
import YesMetaZFC.SetTheory.Pmax.Condition.CircleCode
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

section _merged_0_OrderSet
/-! # 遗传可数条件码上的实际加强关系图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Co_strength_history0_d / co_strength_history0_m (ω z c κ J a D B b) in M using Z, K, I, Z.1 :=
  ⟪∃ α T N G H i d Y S j J',
    KP.succ0_sat_l(α,i) ∧ it_diagram_sat_l(ω,α,T,N,G) ∧
    (∀ l ∈ α, ∀ k ∈ l, rd_entry0_sat_l(k,l,T)) ∧ rd_entry0_sat_l(z,c,N) ∧
    Il_input_successors_d(ω,α,N,G,z,κ,J,H) ∧ Il_input_limits_d(α,N,G) ∧
    rd_entry0_sat_l(i,d,N) ∧ Formula.satisfies_isTransitive_iff(Y) ∧ Smem_d(d,Y,S) ∧
    It_map_d(G,z,i,j) ∧ j ∈ D ∧ Y ∈ D ∧ rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(J,J',j) ∧ Co_ns_trace0_d(J',Y,B)⟫

private theorem co_strength_history0_iff_l {ω z c κ J a D B b : M.Domain} :
    Co_strength_history0_d Z ω z c κ J a D B b ↔ Co_strength_history_d Z ω z c κ J a D B b := by
  constructor
  · rintro ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,lin,rest⟩
    exact_pack ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,fun k l hl hk => lin l hl k hk,rest⟩
  · rintro ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,lin,rest⟩
    exact_pack ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,fun l hl k hk => lin k l hl hk,rest⟩

/-- 原三元组判据只读取根模型、根高度和加强历史，按强条件在前的方向建图。 -/
private set_predicate Co_strength_pair_d / co_strength_pair_m (ω z q p) in M using Z, K, Z.1 :=
  ⟪∃ D J a E B b c R κ,
    rt_tuple_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ rt_tuple_sat_l(consₛ(E,consₛ(B,constₛ(1,b))),q) ∧
    Co_member0_d(c,D,R) ∧ Cl_upper_height_d(D,ω,κ) ∧
    (∃ T ∈ E, ∃ h ∈ E, Kc_cover_d(ω,T,h,p)) ∧ Co_strength_history0_d(ω,z,c,κ,J,a,E,B,b)⟫

private theorem co_strength_pair_iff_l {ω Ω z p q : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q) :
    Co_strength_pair_d Z ω z q p ↔ Co_pmax_lt_d Z P Q := by
  constructor
  · rintro ⟨D,J,a,E,B,b,c,R,κ,hp,hq,root,height,count,hist⟩
    have ep := rt_tuple_inj_l hp P.code
    have eq := rt_tuple_inj_l hq Q.code
    have d : D = P.D := congrFun ep 0
    have j : J = P.J.val := congrFun ep 1
    have ap : a = P.a.val := congrFun ep 2
    have e : E = Q.D := congrFun eq 0
    have u : B = Q.J.val := congrFun eq 1
    have bq : b = Q.a.val := congrFun eq 2
    subst D J a E B b
    have ec := (smem_unique_l I Z.1 ((co_member0_iff_l K).mp root).2 P.src).1
    have ek := cl_upper_height_unique_l Z height (cl_condition_height_l Z P)
    subst c κ
    exact ⟨count,(co_strength_history0_iff_l Z).mp hist⟩
  · rintro ⟨count,hist⟩
    exact_pack ⟨P.D,P.J.val,P.a.val,Q.D,Q.J.val,Q.a.val,P.c,P.R,P.k.val,P.code,Q.code,
      (co_member0_iff_l K).mpr ⟨P.transitive,P.src⟩,cl_condition_height_l Z P,count,(co_strength_history0_iff_l Z).mpr hist⟩

/-- 每个实际条件的原三元组属于同一个背景遗传可数层。 -/
theorem co_condition_hc_l {ω Ω z p H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω H)
    (P : Co_pmax_condition_d Z ω Ω z p) : M.mem p H := by
  have dH := (hc P.D).mpr (ZF.hmem_of_subset_l I Z lim P.transitive (fun _ h => h) wΩ P.count)
  have jH := ZF.h_transitive_l I Z hc P.D dH P.J.val P.J.property
  have aH := ZF.h_transitive_l I Z hc P.D dH P.a.val P.a.property
  obtain_dep ⟨t,dp,u,jp,eq⟩ := P.code
  change u = P.a.val at eq
  subst u
  exact ZF.h_kpair_limit_l Z hw lim wΩ hc dH (ZF.h_kpair_limit_l Z hw lim wΩ hc jH aH jp) dp

/-- 用分离构造原加强关系在 HC 上的实际图。限制到实际条件时，精确读回原严格加强。 -/
theorem co_strength_set_l {ω Ω z H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω H) :
    ∃ L, M.IsSetRelationOn I L H ∧ ∀ p q
      (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q),
      Rd_entry_d q p L ↔ Co_pmax_lt_d Z P Q := by
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => z),fun _ => z⟩
  let φ : BinarySchema 2 := {code := closedₛ co_strength_pair_m (.bound 2) (.bound 3) (.bound 1) .newest}
  obtain_dep ⟨L,rel,rows⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ H
  refine ⟨L,rel,fun p q P Q => (rows q p).trans ?_⟩
  have sat : φ.denote ρ q p ↔ Co_strength_pair_d Z ω z q p :=
    readₛ co_strength_pair_sat_l Z ((ρ.push q).push p) ..
  exact ⟨fun h => (co_strength_pair_iff_l Z P Q).mp (sat.mp h.2.2),
    fun h => ⟨co_condition_hc_l Z hw lim wΩ hc Q,co_condition_hc_l Z hw lim wΩ hc P,
      sat.mpr ((co_strength_pair_iff_l Z P Q).mpr h)⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_OrderSet

section _merged_1_IterabilityCode
/-! # 普通可迭代性的实际分离公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate_rule co_iterable_wf_rel := wf_rel_sat_l

/-- 量化同一原历史、原滤子表和原末行，逐行检查集合论内部良基性。 -/
set_predicate Co_iterable0_d / co_iterable0_m (ω Ω z c κ J) in M using Z, I, Z.1 :=
  ⟪∀ α T N G H,
    (∀ i ∈ α, Formula.satisfies_extensionalEq_iff_eq(i,Ω) ∨ i ∈ Ω) →
    it_diagram_sat_l(ω,α,T,N,G) → (∀ j ∈ α, ∀ i ∈ j, rd_entry0_sat_l(i,j,T)) →
    rd_entry0_sat_l(z,c,N) → Il_input_successors_d(ω,α,N,G,z,κ,J,H) → Il_input_limits_d(α,N,G) →
    ∀ i b X R, rd_entry0_sat_l(i,b,N) → Smdl_d(b,X,R) → co_iterable_wf_rel(X,R)⟫

/-- 良基背景中，一阶分离公式与条件记录中的普通可迭代性等价。 -/
theorem co_iterable0_iff_l (wf : WellFounded M.mem) {ω Ω z c κ J : M.Domain} :
    Co_iterable0_d Z ω Ω z c κ J ↔ Co_iterable_d Z ω Ω z c κ J := by
  constructor
  · intro h α T N G H bound diag linear root steps limits i b X R ib dst
    exact il_relation_external_wf_l Z wf
      (h α T N G H bound diag (fun j hj i hi => linear i j hj hi) root steps limits i b X R ib dst)
  · intro h α T N G H bound diag linear root steps limits i b X R ib dst
    exact co_internal_wf_l Z dst
      (h α T N G H bound diag (fun i j hj hi => linear j hj i hi) root steps limits i b X R ib dst)

/-- 分离直接使用原迭代语义的参数，无需额外迭代见证。 -/
theorem co_iterable_sat_l (wf : WellFounded M.mem) {n} (ρ : Env M n) (ω Ω z c κ J : Term n) :
    Formula.satisfies ρ (co_iterable0_m ω Ω z c κ J) ↔
      Co_iterable_d Z (ω.eval ρ) (Ω.eval ρ) (z.eval ρ) (c.eval ρ) (κ.eval ρ) (J.eval ρ) :=
  (co_iterable0_sat_l Z (ZF.modelsKP Z) ρ ..).trans (co_iterable0_iff_l Z wf)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_IterabilityCode

section _merged_2_ConditionSet
/-! # 从遗传可数层分离出实际 Pmax 条件集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Co_parameter_exists_d / co_parameter_exists_m (ω κ a) in M using K, K.1 :=
  ⟪∃ x, Co_parameter_witness_d(ω,κ,a,x)⟫

noncomputable def co_native_fields_m : Formula 1 4 :=
  .conj (Formula.isOmega (.bound 0)) (.conj (hartogs_m kpair_convention_l (.bound 1) (.bound 0))
    (.conj (co_prepared_ma_m.rename (Fin.castAdd 2)) (.conj (id_ideal_m (.bound 1) (.bound 2))
      (.conj (id_normal_m (.bound 1) (.bound 2)) (co_parameter_exists_m (.bound 0) (.bound 1) (.bound 3))))))

@[local simp] theorem co_native_fields_closed_l : co_native_fields_m.FreeClosed :=
  ⟨Formula.isOmega_freeClosed _ rfl,hartogs_m_freeClosed _ _ _ rfl rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr co_prepared_ma_closed_l,id_ideal_m_freeClosed _ _ rfl rfl,
    id_normal_m_freeClosed _ _ rfl rfl,co_parameter_exists_m_freeClosed _ _ _ rfl rfl rfl⟩

theorem co_native_fields_l (K : M.Models KP) (ω κ J a : M.Domain) :
    Formula.satisfies (⟨fun i : Fin 4 => [ω,κ,J,a].get i,fun _ => ω⟩ : Env M 4) co_native_fields_m ↔
      M.IsOmega ω ∧ M.IsHartogsNumber (kp_pair_l K) κ ω ∧
      Formula.satisfies (⟨Fin.cases ω (fun _ => κ),fun _ => ω⟩ : Env M 2) co_prepared_ma_m ∧
      Id_ideal_d κ J ∧ Id_normal_d κ J ∧ ∃ x, Co_parameter_witness_d K ω κ a x := by
  let η : Env M 4 := ⟨fun i => [ω,κ,J,a].get i,fun _ => ω⟩
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => κ),fun _ => ω⟩
  have ma : Formula.satisfies η (co_prepared_ma_m.rename (Fin.castAdd 2)) ↔ Formula.satisfies ρ co_prepared_ma_m :=
    (Formula.satisfies_rename η (Fin.castAdd 2) co_prepared_ma_m).trans
      (Formula.closed_env_l _ co_prepared_ma_closed_l (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  exact and_congr (Formula.satisfies_isOmega_iff η (.bound 0))
    (and_congr (hartogs_sat_l (kp_pair_l K) K.1 η (.bound 1) (.bound 0))
      (and_congr ma (and_congr (id_ideal_sat_l η (.bound 1) (.bound 2))
        (and_congr (id_normal_sat_l K.1 η (.bound 1) (.bound 2))
          (co_parameter_exists_sat_l K η (.bound 0) (.bound 1) (.bound 3))))))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate_rule co_circle_check := co_circle_check_sat_l

/-- 原三元组的局部条件资格。原迭代性另由实际历史判定。 -/
set_predicate Co_condition_base_d / co_condition_base_m (ω p D J a c R κ) in M using Z, K, I, Z.1 :=
  ⟪rt_tuple_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ Co_member0_d(c,D,R) ∧
    (∃ f, Co_inj0_d(D,ω,f)) ∧ ω ∈ D ∧ κ ∈ D ∧ J ∈ D ∧ a ∈ D ∧
    co_circle_check(ω,D,R,κ) ∧ Sc_trans_cover_d(D) ∧ Sc_rel_collect_d(ω,D) ∧
    rr_truth_sat_l[co_native_fields_m] (D,R,rowₛ[ω,κ,J,a]) ∧ Id_bounded_d(κ,J)⟫

set_predicate Co_condition_code_d / co_condition_code_m (ω Ω z p) in M using Z, K, I, Z.1 :=
  ⟪∃ D J a c R κ, Co_condition_base_d(ω,p,D,J,a,c,R,κ) ∧ Co_iterable0_d(ω,Ω,z,c,κ,J)⟫

/-- 用局部资格和同一根的迭代性恢复条件，保留每个原坐标。 -/
theorem co_condition_base_make_l (wf : WellFounded M.mem) {ω Ω z p D J a c R κ : M.Domain} (hw : M.IsOmega ω)
    (h : Co_condition_base_d Z ω p D J a c R κ) (it : Co_iterable_d Z ω Ω z c κ J) :
    ∃ P : Co_pmax_condition_d Z ω Ω z p, P.D = D ∧ P.c = c ∧ P.R = R ∧
      P.k.val = κ ∧ P.J.val = J ∧ P.a.val = a := by
  obtain_dep ⟨tag,chart,⟨f,inj⟩,wD,kD,jD,aD,circle,cover,collect,fields,bound⟩ := h
  obtain_dep ⟨tr,src⟩ := (co_member0_iff_l K).mp chart
  let L := smdl_structure_l I (R := R) src.1.2.1
  let w : L.Domain := ⟨ω,wD⟩
  let k : L.Domain := ⟨κ,kD⟩
  let j : L.Domain := ⟨J,jD⟩
  let b : L.Domain := ⟨a,aD⟩
  let kp : L.Models KP := co_circle_code_kp_l Z hw src tr kD circle cover collect
  let v : Fin 4 → L.Domain := fun i => [w,k,j,b].get i
  have rows : (fun i => (v i).val) = Surface.sp_cons ω (Surface.sp_cons κ (Surface.sp_cons J (Surface.sp_cons a Fin.elim0))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have eval := (rr_truth_native_l I src.1.2.1 co_native_fields_m co_native_fields_closed_l v).mp (rows.symm ▸ fields)
  obtain_dep ⟨om,height,ma,ideal,normal,parameter⟩ := (co_native_fields_l kp w k j b).mp eval
  exact_pack ⟨{
    D := D,c := c,R := R,src := src,transitive := tr,count := ⟨f,(co_inj0_iff_l K).mp inj⟩,
    kpD := kp,w := w,k := k,J := j,a := b,omega_eq := rfl,omega := om,height := height,
    circle := (co_circle_code_iff_l Z wf hw src tr kD (kp_pair_l kp)).mp circle,
    ma := ma,ideal := ideal,bounded := bound,normal := normal,iterable := it,
    parameter := parameter,code := tag},rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem co_condition_base_of_l (wf : WellFounded M.mem) {ω Ω z p : M.Domain} (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) : Co_condition_base_d Z ω p P.D P.J.val P.a.val P.c P.R P.k.val := by
  obtain_dep ⟨f,inj⟩ := P.count
  have wD : M.mem ω P.D := Eq.mp (congrArg (fun n => M.mem n P.D) P.omega_eq) P.w.property
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let v : Fin 4 → L.Domain := fun i => [P.w,P.k,P.J,P.a].get i
  have rows : (fun i => (v i).val) = Surface.sp_cons ω
      (Surface.sp_cons P.k.val (Surface.sp_cons P.J.val (Surface.sp_cons P.a.val Fin.elim0))) :=
    funext (Fin.cases P.omega_eq (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have eval := (co_native_fields_l P.kpD P.w P.k P.J P.a).mpr
    ⟨P.omega,P.height,P.ma,P.ideal,P.normal,P.parameter⟩
  have fields := (rr_truth_native_l I P.src.1.2.1 co_native_fields_m co_native_fields_closed_l v).mpr eval
  exact_pack ⟨P.code,(co_member0_iff_l K).mpr ⟨P.transitive,P.src⟩,⟨f,(co_inj0_iff_l K).mpr inj⟩,
    wD,P.k.property,P.J.property,P.a.property,
    (co_circle_code_iff_l Z wf hw P.src P.transitive P.k.property (kp_pair_l P.kpD)).mpr P.circle,
    sc_trans_cover_of_kp_l Z wf P.src P.transitive P.kpD,sc_rel_collect_of_kp_l Z wf hw P.src P.transitive P.kpD,
    rows ▸ fields,P.bounded⟩

/-- 一阶检验与原条件记录逐字段等价，包括原 KP 和原相对构造参数。 -/
theorem co_condition_code_iff_l (wf : WellFounded M.mem) {ω Ω z p : M.Domain} (hw : M.IsOmega ω) :
    Co_condition_code_d Z ω Ω z p ↔ Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
  constructor
  · rintro ⟨D,J,a,c,R,κ,h,it⟩
    obtain_dep ⟨P,_⟩ := co_condition_base_make_l Z wf hw h ((co_iterable0_iff_l Z wf).mp it)
    exact ⟨P⟩
  · rintro ⟨P⟩
    exact_pack ⟨P.D,P.J.val,P.a.val,P.c,P.R,P.k.val,co_condition_base_of_l Z wf hw P,
      (co_iterable0_iff_l Z wf).mpr P.iterable⟩

/-- 背景的 HC 中分离出全部实际条件，成员等价式直接提供原条件记录。 -/
theorem co_pmax_carrier_l (wf : WellFounded M.mem) {ω Ω z H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω H) :
    ∃ D, ∀ p, M.mem p D ↔ Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
  let ρ : Env M 3 := ⟨fun i => [ω,Ω,z].get i,fun _ => z⟩
  let φ : UnarySchema 3 := {code := closedₛ co_condition_code_m (.bound 1) (.bound 2) (.bound 3) .newest}
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d Z φ ρ H
  have form p : φ.denote ρ p ↔ Co_condition_code_d Z ω Ω z p :=
    readₛ co_condition_code_sat_l Z co_native_fields_closed_l (ρ.push p) ..
  have read (p : M.Domain) := (form p).trans (co_condition_code_iff_l Z wf (p := p) hw)
  exact ⟨D,fun p => (hD p).trans ⟨fun h => (read p).mp h.2,fun h => h.elim fun P =>
    ⟨co_condition_hc_l Z hw lim wΩ hc P,(read p).mpr ⟨P⟩⟩⟩⟩

/-- ZF 已能同时构造完整载体和原加强的反身关系图。 -/
theorem co_pmax_relation_l {ω Ω z : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) :
    ∃ B R, (∀ p, M.mem p B ↔ Nonempty (Co_pmax_condition_d Z ω Ω z p)) ∧ M.IsSetRelationOn I R B ∧
      ∀ p q (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q),
        Rd_entry_d q p R ↔ p = q ∨ Co_pmax_lt_d Z P Q := by
  obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,id.1⟩
  have card := hΩ.isCardinal Z I
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨card,ZF.exists_inclusionInjection Z I (hΩ.1.transitive.memberSubset wΩ)⟩
  obtain_dep ⟨H,hc⟩ := ZF.h_exists_l I Z card
  obtain_dep ⟨B,carrier⟩ := co_pmax_carrier_l Z wf hw lim wΩ hc (z := z)
  obtain_dep ⟨S,_,strict⟩ := co_strength_set_l Z hw lim wΩ hc (z := z)
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 1)) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  have read q p : φ.denote ρ q p ↔ p = q ∨ Rd_entry_d q p S := by
    apply (BinarySchema.read_open _ _ ρ q p).trans
    exact (Formula.satisfies_disj_iff ..).trans (or_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..) (rd_entry0_sat_l Z.1 ..))
  obtain_dep ⟨R,rel,rows⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ B
  refine ⟨B,R,carrier,rel,fun p q P Q => (rows q p).trans ?_⟩
  have edge := (read q p).trans (or_congr Iff.rfl (strict p q P Q))
  exact ⟨fun h => edge.mp h.2.2,fun h => ⟨(carrier q).mpr ⟨Q⟩,(carrier p).mpr ⟨P⟩,edge.mpr h⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_ConditionSet
