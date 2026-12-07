import YesMetaZFC.SetTheory.InnerModel.Recursion.Existence
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Recursion
/-! # 模型内部的隶属坍塌递归

固定集合 X，递归定义 π(a)={π(b) : b∈a∩X}。算子只从前段图读取 X 中的
索引；全部递归证书由已有 KPi 成员递归构造，不假定模型外部良基。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Mc_op_d (X F Y : M.Domain) : Prop := ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ Rd_entry_d x y F

set_predicate Mc_op_native_d / mc_op_m (X F Y) in M satisfies mc_op_native_l :=
  ⟪(∀ y ∈ Y, ∃ x ∈ X, rd_entry0_sat_l(x, y, F)) ∧ ∀ x ∈ X, ∀ p ∈ F, ∀ w ∈ p, ∀ y ∈ w,
    kpair0_sat_l(p, x, y) → y ∈ Y⟫

theorem mc_op_delta_l {n} (X F Y : Term n) : (mc_op_m X F Y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..) (.mem _ _))))))

theorem mc_op_formula_l (hE : Extensional M) {n} (ρ : Env M n) (X F Y : Term n) :
    Formula.satisfies ρ (mc_op_m X F Y) ↔ Mc_op_d (X.eval ρ) (F.eval ρ) (Y.eval ρ) := by
  simp only [mc_op_m, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, rd_entry0_sat_l hE, Formula.satisfies_imp_iff,
    kpair0_sat_l hE, Formula.satisfies_mem_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨h, g⟩ y
    refine ⟨h y, fun ⟨x, hx, p, hp, hpF⟩ => ?_⟩
    obtain_dep ⟨q, hq, hy⟩ := (kpair_union_l M hp y).mpr (Or.inr rfl)
    exact g x hx p hpF q hq y hy hp
  · intro h
    exact ⟨fun y => (h y).mp, fun x hx p hp _ _ y _ hpair => (h y).mpr ⟨x, hx, p, hpair, hp⟩⟩

noncomputable def mc_op_s : S1_binary 1 := .of_delta0 {
  code := closedₛ mc_op_m (.bound 2) (.bound 1) .newest, delta0 := deltaₛ mc_op_delta_l .. }
theorem mc_op_sat_l (hE : Extensional M) (ρ : Env M 1) (F Y : M.Domain) :
    mc_op_s.schema.denote ρ F Y ↔ Mc_op_d (ρ.bound 0) F Y :=
  (S1_binary.of_delta0_sat_l _ ρ F Y).trans (mc_op_formula_l hE ((ρ.push F).push Y) (.bound 2) (.bound 1) .newest)

theorem mc_op_exists_l (hKP : M.Models KP) (X F : M.Domain) : ∃ Y, Mc_op_d X F Y := by
  obtain_dep ⟨R, hr⟩ := rd_fun_exists_l hKP .range F F F
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => F), fun _ => X⟩
  have sat y : φ.toUnarySchema.denote ρ y ↔ ∃ x, M.mem x X ∧ Rd_entry_d x y F := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hKP.1]; rfl
  obtain_dep ⟨Y, hy⟩ := KP.separation_exists_d hKP φ ρ R
  exact ⟨Y, fun y => (hy y).trans ((and_congr_right fun _ => sat y).trans
    ⟨And.right, fun ⟨x, hx, he⟩ => ⟨(hr y).mpr ⟨x, he⟩, x, hx, he⟩⟩)⟩

theorem mc_op_unique_l (hE : Extensional M) {X F Y Z : M.Domain} (h : Mc_op_d X F Y) (g : Mc_op_d X F Z) : Y = Z :=
  hE.eq_of_same_members Y Z (fun y => (h y).trans (g y).symm)

noncomputable def mc_env_l (X : M.Domain) : Env M 1 := ⟨fun _ => X, fun _ => X⟩
noncomputable def Mc_value_d (X x y : M.Domain) : Prop := Rc_value_d mc_op_s (mc_env_l X) x y
set_predicate Mc_schema_value_d / mc_value_m (X x y) in M using ((rc_value_s mc_op_s).schema) satisfies mc_schema_value_l :=
  ⟪binary_pred_anchor_l(rowₛ[X], x, y, X)⟫

theorem mc_value_sat_l (hE : Extensional M) {n} (ρ : Env M n) (X x y : Term n) :
    Formula.satisfies ρ (mc_value_m X x y) ↔ Mc_value_d (X.eval ρ) (x.eval ρ) (y.eval ρ) := by
  refine (mc_schema_value_l ρ X x y).trans ?_
  apply Iff.trans ?_ (rc_value_sat_l hE mc_op_s (mc_env_l (X.eval ρ)) (x.eval ρ) (y.eval ρ))
  apply Iff.of_eq
  apply congrArg (Definitional.ClosedFormula.denote (M := M) (rc_value_s mc_op_s).schema.code)
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i

theorem mc_value_exists_l (hM : M.Models KPi) (X x : M.Domain) : ∃ y, Mc_value_d X x y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  exact rc_value_exists_l hM mc_op_s (mc_env_l X)
    (fun F => (mc_op_exists_l hKP X F).imp fun y hy => (mc_op_sat_l hKP.1 _ F y).mpr hy)
    (fun _ _ _ h g => mc_op_unique_l hKP.1 ((mc_op_sat_l hKP.1 ..).mp h) ((mc_op_sat_l hKP.1 ..).mp g)) x

theorem mc_value_unique_l (hM : M.Models KPi) {X x y z : M.Domain} (h : Mc_value_d X x y) (g : Mc_value_d X x z) : y = z :=
  rc_value_unique_l hM mc_op_s (mc_env_l X) (fun _ _ _ h g => mc_op_unique_l (KPi.models_iff_l.mp hM).1.1
    ((mc_op_sat_l (KPi.models_iff_l.mp hM).1.1 ..).mp h) ((mc_op_sat_l (KPi.models_iff_l.mp hM).1.1 ..).mp g)) h g

theorem mc_value_equation_l (hM : M.Models KPi) {X a Y : M.Domain} (h : Mc_value_d X a Y) (y : M.Domain) :
    M.mem y Y ↔ ∃ x, M.mem x a ∧ M.mem x X ∧ Mc_value_d X x y := by
  let hE := (KPi.models_iff_l.mp hM).1.1
  obtain_dep ⟨F, _, hf, he⟩ := rc_value_equation_l hM mc_op_s (mc_env_l X)
    (fun _ _ _ h g => mc_op_unique_l hE ((mc_op_sat_l hE ..).mp h) ((mc_op_sat_l hE ..).mp g)) h
  rw [(mc_op_sat_l hE _ F Y).mp hf y]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, ((he x y).mp hp).1, hx, ((he x y).mp hp).2⟩,
    fun ⟨x, hxa, hx, hy⟩ => ⟨x, hx, (he x y).mpr ⟨hxa, hy⟩⟩⟩

end YesMetaZFC.SetTheory
end _merged_0_Recursion

section _merged_1_Congruence
/-! # 坍塌核与成员同余

源成员结构不必外延。只要求有相同前驱的点在成员关系中可替换；
内部成员归纳便证明：两个点坍塌为同一集合，当且仅当它们有相同前驱。
该条件是一条原语言句子，传递见证自动满足它。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mc_same_d / mc_same_m (X a b) in M :=
  ⟪∀ z ∈ X, z ∈ a ↔ z ∈ b⟫

noncomputable def Mc_congr_d (X : M.Domain) : Prop := ∀ a, M.mem a X → ∀ b, M.mem b X →
  Mc_same_d X a b → ∀ z, M.mem z X → (M.mem a z ↔ M.mem b z)

noncomputable def Mc_ext_d (X : M.Domain) : Prop := ∀ a, M.mem a X → ∀ b, M.mem b X → Mc_same_d X a b → a = b

theorem Mc_ext_d.congr_l {X : M.Domain} (h : Mc_ext_d X) : Mc_congr_d X :=
  fun a ha b hb eq _ _ => h a ha b hb eq ▸ Iff.rfl

theorem mc_transitive_ext_l (hE : Extensional M) {X : M.Domain} (ht : M.TransitiveSet X) : Mc_ext_d X := by
  intro a ha b hb eq
  exact hE.eq_of_same_members a b fun z =>
    ⟨fun hz => (eq z (ht a ha z hz)).mp hz, fun hz => (eq z (ht b hb z hz)).mpr hz⟩

/-- 此句使用原语言的外延等同，不声称源的代表元具有字面唯一性。 -/
set_predicate mc_congr_native_d / mc_congr_m () in M satisfies mc_congr_native_sat_l :=
  ⟪∀ x0 x1, x0 = x1 → ∀ x2, x0 ∈ x2 ↔ x1 ∈ x2⟫

theorem mc_congr_closed_l {n} : (mc_congr_m (d := n)).FreeClosed := mc_congr_m_freeClosed

theorem mc_congr_sat_l {n} (ρ : Env M n) : Formula.satisfies ρ mc_congr_m ↔
    ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → ∀ z, M.mem a z ↔ M.mem b z := by
  simp only [mc_congr_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_extensionalEq_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff]
  rfl

theorem mc_value_kernel_l (hM : M.Models KPi) {X a b y : M.Domain} (hc : Mc_congr_d X)
    (ha : M.mem a X) (hb : M.mem b X) (h : Mc_value_d X a y) (g : Mc_value_d X b y) : Mc_same_d X a b := by
  let hE := (KPi.models_iff_l.mp hM).1.1
  let φ : UnarySchema 1 := { code := closedₛ (.forallE <| .forallE <| .imp (.mem (.bound 2) (.bound 3)) <|
    .imp (.mem (.bound 1) (.bound 3)) <| .imp (mc_value_m (.bound 3) (.bound 2) .newest) <|
      .imp (mc_value_m (.bound 3) (.bound 1) .newest) (mc_same_m (.bound 3) (.bound 2) (.bound 1))) }
  have sat a : φ.denote (mc_env_l X) a ↔
      ∀ b y, M.mem a X → M.mem b X → Mc_value_d X a y → Mc_value_d X b y → Mc_same_d X a b := by
    simp only [schema_eval,φ,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff,mc_value_sat_l hE,mc_same_sat_l]; rfl
  apply (sat a).mp ((KPi.models_iff_l.mp hM).2 φ (mc_env_l X) ?_ a) b y ha hb h g
  intro a ih
  apply (sat a).mpr
  intro b y ha hb h g z hz
  constructor
  · intro hza
    obtain_dep ⟨v,hv⟩ := mc_value_exists_l hM X z
    obtain_dep ⟨w,hwb,hw,hwv⟩ := (mc_value_equation_l hM g v).mp
      ((mc_value_equation_l hM h v).mpr ⟨z,hza,hz,hv⟩)
    exact (hc z hz w hw ((sat z).mp (ih z hza) w v hz hw hv hwv) b hb).mpr hwb
  · intro hzb
    obtain_dep ⟨v,hv⟩ := mc_value_exists_l hM X z
    obtain_dep ⟨w,hwa,hw,hwv⟩ := (mc_value_equation_l hM h v).mp
      ((mc_value_equation_l hM g v).mpr ⟨z,hzb,hz,hv⟩)
    exact (hc w hw z hz ((sat w).mp (ih w hwa) z v hw hz hwv hv) a ha).mp hwa

/-- 同前驱蕴含同坍塌值，不使用成员同余。 -/
theorem mc_value_same_l (hM : M.Models KPi) {X a b x y : M.Domain}
    (hs : Mc_same_d X a b) (h : Mc_value_d X a x) (g : Mc_value_d X b y) : x = y := by
  apply (KPi.models_iff_l.mp hM).1.1.eq_of_same_members
  intro z
  rw [mc_value_equation_l hM h z,mc_value_equation_l hM g z]
  exact ⟨fun ⟨t,ht,hX,hv⟩ => ⟨t,(hs t hX).mp ht,hX,hv⟩,
    fun ⟨t,ht,hX,hv⟩ => ⟨t,(hs t hX).mpr ht,hX,hv⟩⟩

end YesMetaZFC.SetTheory
end _merged_1_Congruence
