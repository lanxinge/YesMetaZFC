import YesMetaZFC.SetTheory.Pmax.Condition.CircleCode
import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityCode
import YesMetaZFC.SetTheory.Pmax.Condition.OrderSet
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

/-! # 从遗传可数层分离出实际 Pmax 条件集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Co_parameter_exists_d / co_parameter_exists_m (ω κ a) in M using K, K.1 :=
  ⟪∃ x, Co_parameter_witness_d(ω,κ,a,x)⟫

def co_native_fields_m : Formula 1 4 :=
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
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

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
  obtain ⟨tag,chart,⟨f,inj⟩,wD,kD,jD,aD,circle,cover,collect,fields,bound⟩ := h
  obtain ⟨tr,src⟩ := (co_member0_iff_l K).mp chart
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
  obtain ⟨om,height,ma,ideal,normal,parameter⟩ := (co_native_fields_l kp w k j b).mp eval
  exact ⟨{
    D := D,c := c,R := R,src := src,transitive := tr,count := ⟨f,(co_inj0_iff_l K).mp inj⟩,
    kpD := kp,w := w,k := k,J := j,a := b,omega_eq := rfl,omega := om,height := height,
    circle := (co_circle_code_iff_l Z wf hw src tr kD (kp_pair_l kp)).mp circle,
    ma := ma,ideal := ideal,bounded := bound,normal := normal,iterable := it,
    parameter := parameter,code := tag},rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem co_condition_base_of_l (wf : WellFounded M.mem) {ω Ω z p : M.Domain} (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) : Co_condition_base_d Z ω p P.D P.J.val P.a.val P.c P.R P.k.val := by
  obtain ⟨f,inj⟩ := P.count
  have wD : M.mem ω P.D := Eq.mp (congrArg (fun n => M.mem n P.D) P.omega_eq) P.w.property
  let L := smdl_structure_l I (R := P.R) P.src.1.2.1
  let v : Fin 4 → L.Domain := fun i => [P.w,P.k,P.J,P.a].get i
  have rows : (fun i => (v i).val) = Surface.sp_cons ω
      (Surface.sp_cons P.k.val (Surface.sp_cons P.J.val (Surface.sp_cons P.a.val Fin.elim0))) :=
    funext (Fin.cases P.omega_eq (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have eval := (co_native_fields_l P.kpD P.w P.k P.J P.a).mpr
    ⟨P.omega,P.height,P.ma,P.ideal,P.normal,P.parameter⟩
  have fields := (rr_truth_native_l I P.src.1.2.1 co_native_fields_m co_native_fields_closed_l v).mpr eval
  exact ⟨P.code,(co_member0_iff_l K).mpr ⟨P.transitive,P.src⟩,⟨f,(co_inj0_iff_l K).mpr inj⟩,
    wD,P.k.property,P.J.property,P.a.property,
    (co_circle_code_iff_l Z wf hw P.src P.transitive P.k.property (kp_pair_l P.kpD)).mpr P.circle,
    sc_trans_cover_of_kp_l Z wf P.src P.transitive P.kpD,sc_rel_collect_of_kp_l Z wf hw P.src P.transitive P.kpD,
    rows ▸ fields,P.bounded⟩

/-- 一阶检验与原条件记录逐字段等价，包括原 KP 和原相对构造参数。 -/
theorem co_condition_code_iff_l (wf : WellFounded M.mem) {ω Ω z p : M.Domain} (hw : M.IsOmega ω) :
    Co_condition_code_d Z ω Ω z p ↔ Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
  constructor
  · rintro ⟨D,J,a,c,R,κ,h,it⟩
    obtain ⟨P,_⟩ := co_condition_base_make_l Z wf hw h ((co_iterable0_iff_l Z wf).mp it)
    exact ⟨P⟩
  · rintro ⟨P⟩
    exact ⟨P.D,P.J.val,P.a.val,P.c,P.R,P.k.val,co_condition_base_of_l Z wf hw P,
      (co_iterable0_iff_l Z wf).mpr P.iterable⟩

/-- 背景的 HC 中分离出全部实际条件，成员等价式直接提供原条件记录。 -/
theorem co_pmax_carrier_l (wf : WellFounded M.mem) {ω Ω z H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω H) :
    ∃ D, ∀ p, M.mem p D ↔ Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
  let ρ : Env M 3 := ⟨fun i => [ω,Ω,z].get i,fun _ => z⟩
  let φ : UnarySchema 3 := {code := closedₛ co_condition_code_m (.bound 1) (.bound 2) (.bound 3) .newest}
  obtain ⟨D,hD⟩ := ZF.separation_exists_d Z φ ρ H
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
  obtain ⟨e,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,id.1⟩
  have card := hΩ.isCardinal Z I
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨card,ZF.exists_inclusionInjection Z I (hΩ.1.transitive.memberSubset wΩ)⟩
  obtain ⟨H,hc⟩ := ZF.h_exists_l I Z card
  obtain ⟨B,carrier⟩ := co_pmax_carrier_l Z wf hw lim wΩ hc (z := z)
  obtain ⟨S,_,strict⟩ := co_strength_set_l Z hw lim wΩ hc (z := z)
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 1)) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  have read q p : φ.denote ρ q p ↔ p = q ∨ Rd_entry_d q p S := by
    apply (BinarySchema.read_open _ _ ρ q p).trans
    exact (Formula.satisfies_disj_iff ..).trans (or_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..) (rd_entry0_sat_l Z.1 ..))
  obtain ⟨R,rel,rows⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ B
  refine ⟨B,R,carrier,rel,fun p q P Q => (rows q p).trans ?_⟩
  have edge := (read q p).trans (or_congr Iff.rfl (strict p q P Q))
  exact ⟨fun h => edge.mp h.2.2,fun h => ⟨(carrier q).mpr ⟨Q⟩,(carrier p).mpr ⟨P⟩,edge.mpr h⟩⟩

end YesMetaZFC.SetTheory.Pmax
