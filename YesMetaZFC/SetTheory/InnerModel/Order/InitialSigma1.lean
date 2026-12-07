import YesMetaZFC.SetTheory.InnerModel.Order.InternalState
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Initial
/-! # Jensen 序的精确初段及其层内集合化

含端点的微层已经包含全部前驱。读取它的实际关系表后，只需 Δ₀ 分离；
局部状态证书同时给出所有分离参数的层内传递界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Js_pred_d (U R x I : M.Domain) : Prop := ∀ y, M.mem y I ↔ M.mem y U ∧ Rd_entry_d y x R
noncomputable def Js_initial_d (x I : M.Domain) : Prop := L_d x ∧ ∀ y, M.mem y I ↔ Js_lt_d y x

set_predicate Js_pred_bounds_d / js_pred_m (U R x I) in M satisfies js_pred_read_l :=
  ⟪(∀ y ∈ I, y ∈ U ∧ rd_entry0_sat_l(y, x, R)) ∧
    (∀ y ∈ U, rd_entry0_sat_l(y, x, R) → y ∈ I)⟫
theorem js_pred_delta_l {n} (U R x I : Term n) : (js_pred_m U R x I).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem _ _) (rd_entry0_delta_l ..)))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem _ _)))

theorem js_pred_sat_l (hE : Extensional M) {n} (ρ : Env M n) (U R x I : Term n) :
    Formula.satisfies ρ (js_pred_m U R x I) ↔ Js_pred_d (U.eval ρ) (R.eval ρ) (x.eval ρ) (I.eval ρ) := by
  rw [js_pred_read_l hE, Js_pred_bounds_d, Js_pred_d]
  exact ⟨fun ⟨h, g⟩ y => ⟨h y, fun hy => g y hy.1 hy.2⟩,
    fun h => ⟨fun y => (h y).mp, fun y hy hxy => (h y).mpr ⟨hy, hxy⟩⟩⟩

theorem js_initial_at_l (hM : M.Models KPi) {a U R x I : M.Domain} (ha : M.IsOrdinal a)
    (h : Js_value_d a U R) (hx : M.mem x U) : Js_initial_d x I ↔ Js_pred_d U R x I := by
  have slice y : Js_lt_d y x ↔ M.mem y U ∧ Rd_entry_d y x R :=
    ⟨fun hy => let hyU := js_less_initial_l hM ha h hx hy
      ⟨hyU, (js_less_at_l hM ha h hyU hx).mp hy⟩,
     fun ⟨hy, hyx⟩ => (js_less_at_l hM ha h hy hx).mpr hyx⟩
  exact ⟨fun hi y => (hi.2 y).trans (slice y), fun hi =>
    ⟨l_transitive_l hM (js_value_constructible_l hM ha h).1 hx, fun y => (hi y).trans (slice y).symm⟩⟩

theorem js_initial_unique_l (hE : Extensional M) {x I K : M.Domain}
    (hi : Js_initial_d x I) (hk : Js_initial_d x K) : I = K :=
  hE.eq_of_same_members I K (fun y => (hi.2 y).trans (hk.2 y).symm)

/-- 可见微层内作分离，得到的是真正全局初段；输出本身属于所选闭包。 -/
theorem js_initial_in_l (hM : M.Models KPi) {C x : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hx : Js_access_d C x) : ∃ I, M.mem I C ∧ Js_initial_d x I := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, U, R, ha, hu, hUC, hx⟩ := hx
  obtain_dep ⟨p, hp, hpUR⟩ := hu
  obtain_dep ⟨T, hTC, ht, hpT, _⟩ := js_state_in_l hM hC hc (js_env_l x) ha hp hpUR hUC
  have bounds := po_pair_bound_l ht hpT hpUR
  let φ : Delta0UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2), delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ := ((js_env_l x).push R).push x
  obtain_dep ⟨I, hIC, hi⟩ := rd_separation_l hKP hC hc hTC ht φ ρ
    (Fin.cases (ht U bounds.1 x hx) (Fin.cases bounds.2 (fun i => Fin.elim0 i))) bounds.1
  have pred : Js_pred_d U R x I := fun y => (hi y).trans
    (and_congr_right fun _ => rd_entry0_sat_l hKP.1 (ρ.push y) .newest (.bound 1) (.bound 2))
  exact ⟨I, hIC, (js_initial_at_l hM ha ⟨p, hp, hpUR⟩ hx).mpr pred⟩

/-- 每个端点的全局前驱集合留在包含该端点的每一个原 J 层中。 -/
theorem jh_initial_in_l (hM : M.Models KPi) {a C x : M.Domain} (ha : M.IsOrdinal a)
    (h : Jh_value_d a C) (hx : M.mem x C) : ∃ I, M.mem I C ∧ Js_initial_d x I :=
  js_initial_in_l hM (jh_value_closed_l hM ha h) (jh_value_transitive_l hM h)
    (js_rep_access_l hM (jh_value_closed_l hM ha h) (jh_order_rep_l hM ha h) x hx)

theorem js_initial_exists_l (hM : M.Models KPi) {x : M.Domain} (hx : L_d x) : ∃ I, L_d I ∧ Js_initial_d x I := by
  obtain_dep ⟨a, C, ha, hx⟩ := hx
  obtain_dep ⟨I, hi, hI⟩ := jh_initial_in_l hM ha.1 ha.2 hx
  exact ⟨I, ⟨a, C, ha, hi⟩, hI⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Initial

section _merged_1_InitialSigma1
/-! # 初段函数的统一局部 Σ₁ 图

猜测完整微层状态后，用有界的双向成员条件检查整个初段。状态证书的局部性
保证同一公式在每个原 J 层内既可靠又完备，输出也是该层中的实际集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Js_initial_cert_d (ρ : Env M 0) (T x I : M.Domain) : Prop :=
  ∃ a, M.mem a T ∧ ∃ p, M.mem p T ∧ ∃ U, M.mem U T ∧ ∃ R, M.mem R T ∧
    M.IsOrdinal a ∧ KPair_d M p U R ∧
    (rc_value_s rw_op_s).matrix.toUnarySchema.denote ((ρ.push a).push p) T ∧
    M.mem x U ∧ Js_pred_d U R x I

noncomputable def js_initial_s : S1_binary 0 where
  matrix := {
    -- 量词后的槽位为 R,U,p,a,T,I,x；完整输出 I 由双向有界成员条件核验。
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
        (.conj (KP.ord0_m (.bound 3)) (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
          (.conj (js_wit_m (.bound 3) (.bound 2) (.bound 4))
            (.conj (.mem (.bound 6) (.bound 1)) (js_pred_m (.bound 1) .newest (.bound 6) (.bound 5)))))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (KP.ord0_delta_l _) (.conj (kpair0_delta_l ..) (.conj (js_wit_delta_l ..)
        (.conj (.mem _ _) (js_pred_delta_l ..)))))))) }

theorem js_initial_matrix_l (hKP : M.Models KP) (ρ : Env M 0) (x I T : M.Domain) :
    js_initial_s.matrix.toUnarySchema.denote ((ρ.push x).push I) T ↔ Js_initial_cert_d ρ T x I := by
  simp only [schema_read, js_initial_s, Js_initial_cert_d, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    KP.ord0_sat_l hKP, kpair0_sat_l hKP.1, js_wit_sat_l ρ, Formula.satisfies_mem_iff, js_pred_sat_l hKP.1]; rfl

theorem Js_initial_cert_d.sound_l (hM : M.Models KPi) {ρ : Env M 0} {T x I : M.Domain}
    (h : Js_initial_cert_d ρ T x I) : Js_initial_d x I := by
  obtain_dep ⟨a, _, p, _, U, _, R, _, ha, hp, hm, hx, hi⟩ := h
  have state := (js_state_env_l ρ a p).mp ((S1_binary.sat_l _ ρ a p).mpr ⟨T, hm⟩)
  exact (js_initial_at_l hM ha ⟨p, state, hp⟩ hx).mpr hi

theorem js_initial_cert_in_l (hM : M.Models KPi) {C x I : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hx : Js_access_d C x) (hi : Js_initial_d x I) (ρ : Env M 0) :
    ∃ T, M.mem T C ∧ Js_initial_cert_d ρ T x I := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨a, U, R, ha, hu, hUC, hx⟩ := hx
  have pred := (js_initial_at_l hM ha hu hx).mp hi
  obtain_dep ⟨p, hp, hpUR⟩ := hu
  obtain_dep ⟨T, hTC, ht, hpT, hm⟩ := js_state_in_l hM hC hc ρ ha hp hpUR hUC
  obtain_dep ⟨A, F, hf, haA, _⟩ := (rc_matrix_sat_l hKP.1 rw_op_s ρ a p T).mp hm
  have bounds := po_pair_bound_l ht hpT hpUR
  exact_pack ⟨T, hTC, a, ht A hf.domain a haA, p, hpT, U, bounds.1, R, bounds.2, ha, hpUR, hm, hx, pred⟩

theorem js_initial_sat_l (hM : M.Models KPi) (ρ : Env M 0) (x I : M.Domain) :
    js_initial_s.schema.denote ρ x I ↔ Js_initial_d x I := by
  rw [S1_binary.sat_l]; simp only [js_initial_matrix_l (KPi.models_iff_l.mp hM).1]
  refine ⟨fun ⟨_, h⟩ => h.sound_l hM, fun hi => ?_⟩
  obtain_dep ⟨a, C, ha, hx⟩ := hi.1
  have hC := jh_value_closed_l hM ha.1 ha.2
  obtain_dep ⟨T, _, ht⟩ := js_initial_cert_in_l hM hC (jh_value_transitive_l hM ha.2)
    (js_rep_access_l hM hC (jh_order_rep_l hM ha.1 ha.2) x hx) hi ρ
  exact ⟨T, ht⟩

theorem js_initial_local_l (hM : M.Models KPi) {C : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (cover : ∀ x, M.mem x C → Js_access_d C x)
    (hn : Nonempty {x : M.Domain // M.mem x C}) (ρ : Env (rt_model_l C hn) 0)
    (x I : (rt_model_l C hn).Domain) : js_initial_s.schema.denote ρ x I ↔ Js_initial_d x.val I.val := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let η := image_env_l Subtype.val ρ
  have matrix (T : (rt_model_l C hn).Domain) :
      js_initial_s.matrix.toUnarySchema.denote ((ρ.push x).push I) T ↔ Js_initial_cert_d η T.val x.val I.val := by
    rw [UnarySchema.denote_iff]
    apply (rt_model_delta_l hc hn js_initial_s.matrix.delta0 _).trans
    have read := js_initial_matrix_l hKP η x.val I.val T.val
    rw [UnarySchema.denote_iff] at read
    apply Iff.trans ?_ read
    exact Formula.closed_env_l _ js_initial_s.matrix.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))
  rw [S1_binary.sat_l]; simp only [matrix]
  refine ⟨fun ⟨_, h⟩ => h.sound_l hM, fun hi => ?_⟩
  obtain_dep ⟨T, hTC, ht⟩ := js_initial_cert_in_l hM hC hc (cover x.val x.property) hi η
  exact ⟨⟨T, hTC⟩, ht⟩

/-- 端点和输出属于 Jₐ 时，层内公式等价于背景中的完整全局初段规格。 -/
theorem jh_initial_local_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a) (h : Jh_value_d a C)
    (hn : Nonempty {x : M.Domain // M.mem x C}) (ρ : Env (rt_model_l C hn) 0) (x I : (rt_model_l C hn).Domain) :
    js_initial_s.schema.denote ρ x I ↔ Js_initial_d x.val I.val :=
  js_initial_local_l hM (jh_value_closed_l hM ha h) (jh_value_transitive_l hM h)
    (js_rep_access_l hM (jh_value_closed_l hM ha h) (jh_order_rep_l hM ha h)) hn ρ x I

/-- 单层内部的初段图是实际总函数；不要求该层满足任何收集模式。 -/
theorem jh_initial_function_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a) (h : Jh_value_d a C)
    (hn : Nonempty {x : M.Domain // M.mem x C}) (ρ : Env (rt_model_l C hn) 0) (x : (rt_model_l C hn).Domain) :
    ∃ I : (rt_model_l C hn).Domain, js_initial_s.schema.denote ρ x I ∧
      ∀ K, js_initial_s.schema.denote ρ x K → K = I := by
  obtain_dep ⟨I, hIC, hi⟩ := jh_initial_in_l hM ha h x.property
  refine ⟨⟨I, hIC⟩, (jh_initial_local_l hM ha h hn ρ x ⟨I, hIC⟩).mpr hi, fun K hk => ?_⟩
  exact Subtype.ext (js_initial_unique_l (KPi.models_iff_l.mp hM).1.1 ((jh_initial_local_l hM ha h hn ρ x K).mp hk) hi)

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_InitialSigma1
