import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryRankBudget
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveGround
import YesMetaZFC.Model.SetTheory.Relations.NumericKeyBound
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite

/-! # 原赋值上的可检验辅助坍缩规格 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u w
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Il_aux_collapse_d / il_aux_collapse_m (ω θ A P X B R) in M using ext :=
  ⟪Formula.satisfies_isTransitive_iff(A) ∧
    (∀ p, p ∈ P ↔ ∃ i ∈ ω, ∃ j ∈ ω, kpair0_sat_l(p,i,j)) ∧
    (∀ p, p ∈ X ↔ p ∈ θ ∨ p ∈ A) ∧
    (∀ p, p ∈ B ↔ ∃ n ∈ ω, fn0_sat_l(n,X,p)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,R) ↔ p ∈ B ∧ q ∈ B ∧ q ⊆ p)⟫

/-- 原顺序用实际反向包含定义；空条件域外的排除值就是条件集合本身。 -/
theorem il_aux_collapse_order_l (kp : M.Models KP) {ω θ A P X B R : M.Domain}
    (h : Il_aux_collapse_d ω θ A P X B R) :
    Fseq_space_d (kp_pair_l kp) ω X B ∧ Cond_order_d M B R B ∧
      ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p := by
  let order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p := h.2.2.2.2
  refine ⟨fun p => (h.2.2.2.1 p).trans (exists_congr fun n => and_congr_right fun _ =>
    ⟨fn0_function_l kp,fn0_of_function_l kp⟩),⟨?_,?_,?_⟩,order⟩
  · exact fun p hp => (order p p).mpr ⟨hp,hp,fun _ h => h⟩
  · intro p q r hp _ hr pq qr
    exact (order p r).mpr ⟨hp,hr,fun x hx => ((order p q).mp pq).2.2 x (((order q r).mp qr).2.2 x hx)⟩
  · intro p _ pB
    exact (KP.mem_irrefl_d kp B ((order p B).mp pB).2.1).elim

def il_archive_key_depth_m : Nat := 23 + il_bad_query_m.height_l

theorem il_archive_key_depth_l : 23 + il_bad_query_m.height_l ≤ il_archive_key_depth_m :=
  Nat.le_refl (23 + il_bad_query_m.height_l)

attribute [irreducible] il_archive_key_depth_m

/-- 原参数以外的八个坐标依次是传递锚、数字平方、三个秩界、坍缩域、条件和顺序。 -/
def Il_ground_frame_d {n} (ω : Fin n) (a : Fin n → M.Domain) (v : Fin 8 → M.Domain) : Prop :=
  Il_aux_collapse_d (a ω) (v 4) (v 0) (v 1) (v 5) (v 6) (v 7) ∧
    Il_archive_budget_d (v 0) (v 2) (v 3) (v 4) ∧
    Nr_pair_tower_d (a ω) (il_archive_key_depth_m+2) (v 0) ∧
    ∀ i, M.mem (a i) (v 0)

set_option maxRecDepth 4096 in
/-- 原参数决定所需闭性。所有通过规格的见证都能用于同一档案真值比较。 -/
theorem il_ground_frame_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (local_rank : Il_local_rank_d (M := M))
    {n} (ω : Fin n) (a : Fin n → M.Domain) (hw : M.IsOmega (a ω)) :
    ∃ v, Il_ground_frame_d ω a v := by
  obtain ⟨D,hD⟩ := kp_finite_cover_l kp (List.ofFn a)
  obtain ⟨A₀,_,_,dA,tr,_,_,_⟩ := local_rank D
  obtain ⟨A,trA,inc,tower⟩ := nr_pair_tower_exists_l kp power tr (hw.isOrdinal kp).transitive
    (il_archive_key_depth_m+2)
  have aA i : M.mem (a i) A := inc _ (tr D dA _ (hD _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2)
  obtain ⟨P,prod⟩ := KP.kprod_exists_l kp (a ω) (a ω)
  obtain ⟨ν,μ,θ,budget⟩ := il_archive_budget_exists_l kp sep local_rank hw A
  obtain ⟨X,hX⟩ := KP.exists_unionOfTwo kp θ A
  obtain ⟨B,R,space,_,order⟩ := wfc_order_l kp (X := X) power hw
  let v : Fin 8 → M.Domain := fun i => [A,P,ν,μ,θ,X,B,R].get i
  exact ⟨v,⟨trA,prod,hX,fun p => (space p).trans (exists_congr fun n => and_congr_right fun _ =>
    ⟨fn0_of_function_l kp,fn0_function_l kp⟩),order⟩,budget,tower,aA⟩

/-- 档案谓词的赋值在原参数末尾追加同一框架中的平方、锚及最高秩界。 -/
def il_frame_values_m {α : Type w} {n} (a : Fin n → α) (v : Fin 8 → α) : Fin (n+3) → α :=
  Fin.addCases a (fun i => [v 1,v 0,v 4].get i)

def il_frame_slots_m {n} (want : List (Fin 22 × Fin n)) : List (Fin 22 × Fin (n+3)) :=
  want.map (fun q => (q.1,q.2.castAdd 3))

def il_frame_test_m {n} (ω : Fin n) (want : List (Fin 22 × Fin n)) : Formula 1 (n+3) :=
  il_archive_test_m (ω.castAdd 3) ((0 : Fin 3).natAdd n) ((2 : Fin 3).natAdd n) ((1 : Fin 3).natAdd n)
    (il_frame_slots_m want)

theorem il_frame_test_closed_l {n} (ω : Fin n) (want : List (Fin 22 × Fin n)) :
    (il_frame_test_m ω want).FreeClosed :=
  il_archive_test_closed_l ..

private def il_frame_coord_m {d} (i : Fin 8) : Term (d+8) :=
  .bound ⟨i.val,by omega⟩

/-- 量化统一秩预算和真实坍缩，只把原赋值留作自由参数。 -/
def il_bad_ground_m {d n} (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → Term d) : Formula 1 d :=
  let v := il_frame_coord_m (d := d)
  let b (i : Fin n) := rt_lift_m 8 (a i)
  rt_exists_m 8 <|
    .conj (il_aux_collapse_m (b ω) (v 4) (v 0) (v 1) (v 5) (v 6) (v 7)) <|
    .conj (il_archive_budget_m (v 0) (v 2) (v 3) (v 4)) <|
    .conj (nr_pair_tower_m (il_archive_key_depth_m+2) (b ω) (v 0)) <|
    .conj (rb_conj_m (fun i => .mem (b i) (v 0))) <|
      some_check_forces_m (il_frame_test_m ω want) (il_frame_values_m b v) (v 6) (v 7) (v 6)

set_option maxRecDepth 4096 in
theorem il_bad_ground_closed_l {d n} (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → Term d)
    (closed : ∀ i, (a i).freeSupport = []) : (il_bad_ground_m ω want a).FreeClosed := by
  have lift i : (rt_lift_m 8 (a i)).freeSupport = [] := by simpa [rt_lift_m] using closed i
  apply (rt_exists_closed_l _).mpr
  refine ⟨il_aux_collapse_m_freeClosed _ _ _ _ _ _ _ (lift ω) rfl rfl rfl rfl rfl rfl,
    il_archive_budget_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    nr_pair_tower_closed_l _ _ _ (lift ω) rfl,?_,?_⟩
  · exact (rb_conj_closed_l _).mpr (fun i => ⟨lift i,rfl⟩)
  · apply some_check_forces_closed_l _ _ _ _ _ (il_frame_test_closed_l ω want) ?_ rfl rfl rfl
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [il_frame_values_m,Fin.addCases_left] using lift j
    · simp only [il_frame_values_m,Fin.addCases_right]
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) j

set_option maxRecDepth 4096 in
/-- 正文精确读作一份预算见证和一个强迫坏档案存在的非零条件。 -/
theorem il_bad_ground_sat_l (kp : M.Models KP) {d n} (ρ : Env M d)
    (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → Term d) :
    Formula.satisfies ρ (il_bad_ground_m ω want a) ↔ ∃ v : Fin 8 → M.Domain,
      Il_ground_frame_d ω (fun i => (a i).eval ρ) v ∧
      Some_check_forces_d (v 6) (v 7) (v 6) (il_frame_test_m ω want)
        (il_frame_values_m (fun i => (a i).eval ρ) v) := by
  rw [il_bad_ground_m,rt_exists_sat_l]
  apply exists_congr
  intro v
  have value (i : Fin 8) : (il_frame_coord_m i).eval (rt_push_d ρ 8 v) = v i :=
    rt_push_new_l ρ v i
  have all : (fun i => (il_frame_values_m (fun i => rt_lift_m 8 (a i))
        il_frame_coord_m i).eval (rt_push_d ρ 8 v)) =
      il_frame_values_m (fun i => (a i).eval ρ) v := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [il_frame_values_m,Fin.addCases_left,rt_lift_eval_l]
    · simp only [il_frame_values_m,Fin.addCases_right]
      exact Fin.cases (value 1) (Fin.cases (value 0) (Fin.cases (value 4) (fun j => Fin.elim0 j))) i
  have check := some_check_forces_sat_l kp.1 (rt_push_d ρ 8 v) (il_frame_test_m ω want)
    (il_frame_test_closed_l ω want)
    (il_frame_values_m (fun i => rt_lift_m 8 (a i)) il_frame_coord_m)
    (il_frame_coord_m 6) (il_frame_coord_m 7) (il_frame_coord_m 6)
  rw [all] at check
  change Formula.satisfies (rt_push_d ρ 8 v) _ ↔
    Some_check_forces_d (v 6) (v 7) (v 6) (il_frame_test_m ω want)
      (il_frame_values_m (fun i => (a i).eval ρ) v) at check
  simp only [Formula.satisfies_conj_iff,il_aux_collapse_sat_l kp.1,il_archive_budget_sat_l kp,
    nr_pair_tower_sat_l kp.1,rb_conj_sat_l,Formula.satisfies_mem_iff,rt_lift_eval_l,value,
    check,Il_ground_frame_d,and_assoc]

end YesMetaZFC.SetTheory.Pmax
