import YesMetaZFC.SetTheory.Pmax.Condition.ConditionTheory
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMAForce
import YesMetaZFC.SetTheory.Pmax.Condition.ConstructibleParameter
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseNS
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # Pmax 条件数据与实际迭代见证的严格加强关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 条件用实际三元组及相对 Jensen 参数判据呈示。 -/
structure Co_pmax_condition_d (ω Ω z p : M.Domain) where
  D : M.Domain
  c : M.Domain
  R : M.Domain
  src : Smem_d I c D R
  transitive : M.TransitiveSet D
  count : M.CardinalLessOrEqual I D ω
  kpD : (smdl_structure_l I (R := R) src.1.2.1).Models KP
  w : (smdl_structure_l I (R := R) src.1.2.1).Domain
  k : (smdl_structure_l I (R := R) src.1.2.1).Domain
  J : (smdl_structure_l I (R := R) src.1.2.1).Domain
  a : (smdl_structure_l I (R := R) src.1.2.1).Domain
  omega_eq : w.val = ω
  omega : (smdl_structure_l I (R := R) src.1.2.1).IsOmega w
  height : (smdl_structure_l I (R := R) src.1.2.1).IsHartogsNumber (kp_pair_l kpD) k w
  circle : Co_zfc_circle_d (kp_pair_l kpD) k
  ma : Formula.satisfies (⟨Fin.cases w (fun _ => k),fun _ => w⟩ :
    Env (smdl_structure_l I (R := R) src.1.2.1) 2) co_prepared_ma_m
  ideal : Id_ideal_d k J
  bounded : Id_bounded_d k.val J.val
  normal : Id_normal_d k J
  iterable : Co_iterable_d Z ω Ω z c k.val J.val
  parameter : ∃ x, Co_parameter_witness_d kpD w k a x
  code : Rt_tuple_d (fun i : Fin 3 => [D,J.val,a.val].get i) p

/-- 加强由一份真正的迭代见证。末阶段序数及其临界点像由该历史给出。 -/
noncomputable def Co_strength_history_d (ω z c κ J a D B b : M.Domain) : Prop :=
  ∃ α T Q G H i d Y S j J',
    M.SuccessorOf α i ∧ It_diagram_d I ω α T Q G ∧
    (∀ h l, M.mem l α → M.mem h l → Rd_entry_d h l T) ∧
    Rd_entry_d z c Q ∧ Il_input_successors_d Z ω α Q G z κ J H ∧ Il_input_limits_d Z α Q G ∧
    Rd_entry_d i d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d G z i j ∧
    M.mem j D ∧ M.mem Y D ∧ Rd_entry_d a b j ∧ Rd_entry_d J J' j ∧ Co_ns_trace0_d J' Y B

/-- `q < p` 保留原条件的实际 HC 证书和理想迹。 -/
noncomputable def Co_pmax_lt_d {ω Ω z p q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (Q : Co_pmax_condition_d Z ω Ω z q) : Prop :=
  Kh_counted_in_d Q.D ω p ∧ Co_strength_history_d Z ω z P.c P.k.val P.J.val P.a.val Q.D Q.J.val Q.a.val

/-- 在原三元组坐标上保留真实加强的指定末箭头。 -/
noncomputable def Co_strength_at_root_d (ω z c κ J a D B b j : M.Domain) : Prop :=
  ∃ α T N G H i d Y S J',
    M.SuccessorOf α i ∧ It_diagram_d I ω α T N G ∧
    (∀ h l, M.mem l α → M.mem h l → Rd_entry_d h l T) ∧
    Rd_entry_d z c N ∧ Il_input_successors_d Z ω α N G z κ J H ∧ Il_input_limits_d Z α N G ∧
    Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d G z i j ∧
    M.mem j D ∧ M.mem Y D ∧ Rd_entry_d a b j ∧ Rd_entry_d J J' j ∧ Co_ns_trace0_d J' Y B

noncomputable def Co_strength_at_d {ω Ω z p q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (Q : Co_pmax_condition_d Z ω Ω z q) (j : M.Domain) : Prop :=
  Co_strength_at_root_d Z ω z P.c P.k.val P.J.val P.a.val Q.D Q.J.val Q.a.val j

theorem co_strength_at_iff_l {ω Ω z p q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (Q : Co_pmax_condition_d Z ω Ω z q) :
    Co_strength_history_d Z ω z P.c P.k.val P.J.val P.a.val Q.D Q.J.val Q.a.val ↔ ∃ j, Co_strength_at_d Z P Q j := by
  constructor
  · rintro ⟨α,T,N,G,H,i,d,Y,S,j,J',h⟩
    exact_pack ⟨j,α,T,N,G,H,i,d,Y,S,J',h⟩
  · rintro ⟨j,α,T,N,G,H,i,d,Y,S,J',h⟩
    exact_pack ⟨α,T,N,G,H,i,d,Y,S,j,J',h⟩

/-- 严格加强的模型包含原模型为元素。 -/
theorem Co_pmax_lt_d.member_l {ω Ω z p q : M.Domain} {P : Co_pmax_condition_d Z ω Ω z p}
    {Q : Co_pmax_condition_d Z ω Ω z q} (h : Co_pmax_lt_d Z P Q) : M.mem P.D Q.D :=
  Rt_tuple_d.members_l P.code Q.transitive (h.1.mem_l Q.transitive) 0

theorem Co_pmax_lt_d.irrefl_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p) :
    ¬ Co_pmax_lt_d Z P P := fun h => KP.mem_irrefl_d kp P.D (h.member_l Z)

include Z in
/-- 两个有界段都进各自的真理想时，末端迹本身迫使两个载体高度相同。 -/
theorem co_trace_height_l {κ η J B Y : M.Domain} (κo : M.IsOrdinal κ) (ηo : M.IsOrdinal η)
    (κY : M.mem κ Y) (jκ : ¬ M.mem κ J) (bη : ¬ M.mem η B)
    (bdJ : Id_bounded_d κ J) (bdB : Id_bounded_d η B) (trace : Co_ns_trace0_d J Y B) : κ = η := by
  rcases κo.trichotomy Z.1 ηo (KP.difference_exists_d kp) (KP.intersection_exists_d kp κ η) with e | lt | gt
  · exact Z.1.eq_of_same_members _ _ e
  · exact (jκ (trace.2 κ κY (bdB κ lt))).elim
  · exact (bη (trace.1 η (bdJ η gt)).2).elim

/-- 不在加强的定义中指定高度像。由真实末箭头上的理想像和迹等式得到。 -/
theorem co_strength_last_height_l {ω Ω z p q α T Q₀ G i d Y S j J' : M.Domain}
    (hw : M.IsOmega ω) (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (diag : It_diagram_d I ω α T Q₀ G) (root : Rd_entry_d z P.c Q₀) (last : Rd_entry_d i d Q₀)
    (tr : M.TransitiveSet Y) (dst : Smem_d I d Y S) (edge : It_map_d G z i j)
    (jJ : Rd_entry_d P.J.val J' j) (trace : Co_ns_trace0_d J' Y Q.J.val) :
    Rd_entry_d P.k.val Q.k.val j := by
  have e := diag.elementary z i j P.c P.D P.R d Y S edge root last P.src.1 dst.1
  obtain_dep ⟨k,kY,kj⟩ := e.1.1.2.2 P.k.val P.k.property
  let ρ : Env M 2 := ⟨Fin.cases P.k.val (fun _ => P.J.val),fun _ => P.k.val⟩
  let η : Env M 2 := ⟨Fin.cases k (fun _ => J'),fun _ => k⟩
  let φ := id_bounded_m (.bound (0 : Fin 2)) (.bound 1)
  have move := smap_delta_l I Z hw P.transitive tr P.src dst e φ
    (id_bounded_m_freeClosed _ _ rfl rfl) (id_bounded_delta_l ..) ρ η (Fin.cases kj (fun _ => jJ))
  have bJ := (id_bounded_sat_l η (.bound 0) (.bound 1)).mp
    (move.mp ((id_bounded_sat_l ρ (.bound 0) (.bound 1)).mpr P.bounded))
  have ord {D c R} (s : Smem_d I c D R) (tr : M.TransitiveSet D)
      (k : (smdl_structure_l I (R := R) s.1.2.1).Domain)
      (kpD : (smdl_structure_l I (R := R) s.1.2.1).Models KP)
      (o : (smdl_structure_l I (R := R) s.1.2.1).IsOrdinal k) : M.IsOrdinal k.val := by
    let E := smdl_structure_l I (R := R) s.1.2.1
    let ρ : Env E 1 := ⟨fun _ => k,fun _ => k⟩
    exact (KP.ord0_sat_l kp (image_env_l (M := E) (N := M) Subtype.val ρ) .newest).mp
      ((smem_delta_image_l I s tr (KP.ord0_delta_l _) ρ).mp ((KP.ord0_sat_l kpD ρ .newest).mpr o))
  have ok := e.ordinal_l Z hw P.transitive tr P.src dst kj (ord P.src P.transitive P.k P.kpD P.height.1)
  have oq := ord Q.src Q.transitive Q.k Q.kpD Q.height.1
  have pProper : ¬ M.mem P.k.val P.J.val := fun h =>
    P.ideal.2 ((smem_member_l I P.src.1 P.src.2 P.k P.J).mpr h)
  have qProper : ¬ M.mem Q.k.val Q.J.val := fun h =>
    Q.ideal.2 ((smem_member_l I Q.src.1 Q.src.2 Q.k Q.J).mpr h)
  have eq := co_trace_height_l Z ok oq kY
    (fun h => pProper ((e.member_l I Z hw P.src dst kj jJ).mpr h)) qProper bJ Q.bounded trace
  exact eq ▸ kj

end YesMetaZFC.SetTheory.Pmax
