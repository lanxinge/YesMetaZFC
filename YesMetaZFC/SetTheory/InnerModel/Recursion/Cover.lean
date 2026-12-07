import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.KP.Transitive
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Certificate
/-! # Σ₁ 算子的内部成员递归证书

证书载体是传递集合 A。所有值、函数图和前段限制有同一个传递界 T，
因此证书检查是 Δ₀，存在一个证书的值关系是实际 Σ₁ 正规形。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

structure Rc_cert_d {n} (φ : S1_binary n) (ρ : Env M n) (A F T : M.Domain) : Prop where
  trans : M.TransitiveSet T
  domain : M.mem A T
  graph : M.mem F T
  hereditary : M.TransitiveSet A
  function : Fn0_d A T F
  step : ∀ a, M.mem a A → ∃ R, M.mem R T ∧ Res0_d R F a T ∧
    ∀ y, M.mem y T → Rd_entry_d a y F → ∃ w, M.mem w T ∧ φ.matrix_binary.toBinarySchema.denote (ρ.push R) y w

variable {n : Nat} (φ : S1_binary n) in
set_predicate Rc_cert_fields_d / rc_cert_m (e:assign[n] A F T) in M using φ satisfies rc_cert_read_l :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ A ∈ T ∧ F ∈ T ∧ Formula.satisfies_isTransitive_iff(A) ∧
    Fn0_d(A, T, F) ∧ (∀ a ∈ A, ∃ R ∈ T, res0_sat_l(R, F, a, T) ∧
      (∀ y ∈ T, rd_entry0_sat_l(a, y, F) → (∃ w ∈ T, S1_binary.matrix_sat_l(e, R, y, w))))⟫

@[simp] theorem rc_cert_closed_l {n d} (φ : S1_binary n) (e : Fin n → Term d) (A F T : Term d)
    (he : ∀ i, (e i).freeSupport = []) (hA : A.freeSupport = []) (hF : F.freeSupport = []) (hT : T.freeSupport = []) :
    (rc_cert_m φ e A F T).FreeClosed :=
  rc_cert_m_freeClosed φ e A F T he hA hF hT

theorem rc_cert_delta_l {n d} (φ : S1_binary n) (e : Fin n → Term d) (A F T : Term d) :
    (rc_cert_m φ e A F T).IsDelta0 := by
  refine .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (.mem _ _) (.conj (.mem _ _)
    (.conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (fn0_delta_l ..)
      (.forallMem _ (.existsMem _ (.conj (res0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ ?_))))))))))
  exact φ.matrix.delta0.bind_l _

theorem rc_cert_sat_l (hE : Extensional M) {n d} (φ : S1_binary n) (η : Env M d)
    (e : Fin n → Term d) (A F T : Term d) :
    Formula.satisfies η (rc_cert_m φ e A F T) ↔
      Rc_cert_d φ ⟨fun i => (e i).eval η, η.free⟩ (A.eval η) (F.eval η) (T.eval η) := by
  rw [rc_cert_read_l φ hE, Rc_cert_fields_d]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.trans, h.domain, h.graph, h.hereditary, h.function, h.step⟩⟩

noncomputable def Rc_value_d {n} (φ : S1_binary n) (ρ : Env M n) (x y : M.Domain) : Prop :=
  ∃ T A F, Rc_cert_d φ ρ A F T ∧ M.mem x A ∧ Rd_entry_d x y F

noncomputable def rc_value_s {n} (φ : S1_binary n) : S1_binary n where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj (rc_cert_m φ (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 1) .newest (.bound 2))
        (.conj (.mem (.bound 4) (.bound 1)) (rd_entry0_m (.bound 4) (.bound 3) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rc_cert_delta_l ..) (.conj (.mem _ _) (rd_entry0_delta_l ..)))) }

theorem rc_matrix_sat_l (hE : Extensional M) {n} (φ : S1_binary n) (ρ : Env M n) (x y T : M.Domain) :
    (rc_value_s φ).matrix.toUnarySchema.denote ((ρ.push x).push y) T ↔
      ∃ A F, Rc_cert_d φ ρ A F T ∧ M.mem x A ∧ Rd_entry_d x y F := by
  simp only [schema_read, rc_value_s,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rc_cert_sat_l hE, Formula.satisfies_mem_iff,
    rd_entry0_sat_l hE]
  change (∃ A, M.mem A T ∧ ∃ F, M.mem F T ∧ Rc_cert_d φ ρ A F T ∧ M.mem x A ∧ Rd_entry_d x y F) ↔ _
  exact ⟨fun ⟨A, _, F, _, h, hx, hy⟩ => ⟨A, F, h, hx, hy⟩,
    fun ⟨A, F, h, hx, hy⟩ => ⟨A, h.domain, F, h.graph, h, hx, hy⟩⟩

/-- 闭合递归证书只读取有限参数；自由坐标可以由任一实际项锚定。 -/
theorem rc_matrix_anchor_sat_l (hE : Extensional M) {n d} (φ : S1_binary n) (ρ : Env M d)
    (e : Fin n → Term d) (x y T o : Term d) :
    Formula.satisfies ρ ((rc_value_s φ).matrix_m e x y T) ↔
      ∃ A F, Rc_cert_d φ ⟨fun i => (e i).eval ρ, fun _ => o.eval ρ⟩ A F (T.eval ρ) ∧
        M.mem (x.eval ρ) A ∧ Rd_entry_d (x.eval ρ) (y.eval ρ) F := by
  rw [S1_binary.matrix_anchor_l (rc_value_s φ) ρ e x y T o]
  exact rc_matrix_sat_l hE φ ⟨fun i => (e i).eval ρ, fun _ => o.eval ρ⟩ (x.eval ρ) (y.eval ρ) (T.eval ρ)

theorem rc_value_sat_l (hE : Extensional M) {n} (φ : S1_binary n) (ρ : Env M n) (x y : M.Domain) :
    (rc_value_s φ).schema.denote ρ x y ↔ Rc_value_d φ ρ x y := by
  rw [S1_binary.sat_l]
  exact exists_congr (fun T => rc_matrix_sat_l hE φ ρ x y T)

/-- 同一递归证书的每个实际条目都给出 Σ₁ 值关系。 -/
theorem Rc_cert_d.value_l {n} {φ : S1_binary n} {ρ : Env M n} {A F T x y : M.Domain}
    (h : Rc_cert_d φ ρ A F T) (hy : Rd_entry_d x y F) : Rc_value_d φ ρ x y :=
  ⟨T, A, F, h, (h.function.bound_l hy).1, hy⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Certificate

section _merged_1_Uniqueness
/-! # 内部成员递归的一致性

两个传递域上的证书在公共输入处具有同一值。归纳只施加于实际的值关系公式，
所以不要求背景成员关系在 Lean 中良基。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rc_value_unique_l (hM : M.Models KPi) {n} (φ : S1_binary n) (ρ : Env M n)
    (hu : ∀ F y z, φ.schema.denote ρ F y → φ.schema.denote ρ F z → y = z)
    {x y z : M.Domain} (hy : Rc_value_d φ ρ x y) (hz : Rc_value_d φ ρ x z) : y = z := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  let ψ : UnarySchema n := {
    code := closedₛ .forallE (.forallE (.imp
      (.conj (binary_pred_m (rc_value_s φ).schema (fun i => .bound ⟨i.val + 3, by omega⟩) (.bound 2) (.bound 1))
        (binary_pred_m (rc_value_s φ).schema (fun i => .bound ⟨i.val + 3, by omega⟩) (.bound 2) .newest))
      (Formula.extensionalEq (.bound 1) .newest))) }
  have hψ a : ψ.denote ρ a ↔ ∀ b c, Rc_value_d φ ρ a b → Rc_value_d φ ρ a c → b = c := by
    simp only [schema_eval, ψ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff, binary_pred_sat_l, rc_value_sat_l hKP.1, Formula.satisfies_extensionalEq_iff_eq hKP.1]
    exact ⟨fun h b c hb hc => h b c ⟨hb, hc⟩, fun h b c ⟨hb, hc⟩ => h b c hb hc⟩
  apply (hψ x).mp (hi ψ ρ ?_ x) y z hy hz
  intro a ih
  apply (hψ a).mpr
  rintro b c ⟨T, A, F, hF, ha, hb⟩ ⟨U, B, G, hG, ha', hc⟩
  obtain_dep ⟨R, _, hR, hr⟩ := hF.step a ha
  obtain_dep ⟨S, _, hS, hs⟩ := hG.step a ha'
  have hRF := res0_restriction_l hKP hF.function hR
  have hSG := res0_restriction_l hKP hG.function hS
  have he : R = S := by
    apply hRF.1.eq_of_pairMember_iff hKP.1 hSG.1
    intro t v
    rw [hRF.2, hSG.2]
    apply and_congr_right
    intro ht
    have hf := hF.hereditary a ha t ht
    have hg := hG.hereditary a ha' t ht
    constructor
    · intro hv
      obtain_dep ⟨w, _, hw⟩ := hG.function.2.1 t hg
      have he := (hψ t).mp (ih t ht) v w (hF.value_l hv) (hG.value_l hw)
      exact he.symm ▸ hw
    · intro hv
      obtain_dep ⟨w, _, hw⟩ := hF.function.2.1 t hf
      have he := (hψ t).mp (ih t ht) v w (hG.value_l hv) (hF.value_l hw)
      exact he.symm ▸ hw
  subst S
  obtain_dep ⟨w, _, hw⟩ := hr b (hF.function.bound_l hb).2 hb
  obtain_dep ⟨v, _, hv⟩ := hs c (hG.function.bound_l hc).2 hc
  exact hu R b c ((φ.sat_l ρ R b).mpr ⟨w, hw⟩) ((φ.sat_l ρ R c).mpr ⟨v, hv⟩)

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Uniqueness

section _merged_2_Cover
/-! # 将实际递归图装配为有界证书

先用 Δ₀ 收集所需限制及算子的见证，再与函数图放入一个实际传递容器。
这一步把纸面递归方程恢复为前一层可供 Σ₁ 收集调用的正规形。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rc_cert_cover_l (hM : M.Models KPi) {n} (φ : S1_binary n) (ρ : Env M n)
    {A B F : M.Domain} (hA : M.TransitiveSet A) (hF : Fn0_d A B F)
    (hs : ∀ a, M.mem a A → ∀ y, Rd_entry_d a y F →
      ∃ R, M.IsRestrictionOf (kp_pair_l (KPi.models_iff_l.mp hM).1) R F a ∧ φ.schema.denote ρ R y) :
    ∃ T, Rc_cert_d φ ρ A F T := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let η := (ρ.push F).push B
  let ψ : Delta0BinarySchema (n + 2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 4)
      (.conj (res0_m (.bound 2) (.bound 6) (.bound 4) (.bound 5))
        (.conj (rd_entry0_m (.bound 4) .newest (.bound 6))
          (φ.matrix_m (fun i => .bound ⟨i.val + 7, by omega⟩) (.bound 2) .newest (.bound 1))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (res0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (φ.matrix.delta0.bind_l _))))) }
  have hψ a p : ψ.toBinarySchema.denote η a p ↔ ∃ R, M.mem R p ∧ ∃ w, M.mem w p ∧
      ∃ y, M.mem y B ∧ Res0_d R F a B ∧ Rd_entry_d a y F ∧
        φ.matrix_binary.toBinarySchema.denote (ρ.push R) y w := by
    simp only [schema_eval, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      res0_sat_l hKP.1, rd_entry0_sat_l hKP.1, S1_binary.matrix_sat_l]
    rfl
  obtain ⟨D, hD⟩ := KP.collection_exists_d hKP ψ η A (by
    intro a ha
    obtain_dep ⟨y, hyB, hy⟩ := hF.2.1 a ha
    obtain_dep ⟨R, hR, hr⟩ := hs a ha y hy
    obtain_dep ⟨w, hw⟩ := (φ.sat_l ρ R y).mp hr
    obtain_dep ⟨p, hp⟩ := KP.exists_pair hKP R w
    exact ⟨p, (hψ a p).mpr ⟨R, (hp R).mpr (Or.inl rfl), w, (hp w).mpr (Or.inr rfl),
      y, hyB, res0_of_restriction_l hKP hF hR, hy, hw⟩⟩)
  obtain_dep ⟨P, hP⟩ := KP.exists_pair hKP A F
  obtain_dep ⟨Q, hQ⟩ := KP.exists_pair hKP P D
  obtain_dep ⟨T, ht, hQT⟩ := KPi.transitive_cover_l hM Q
  have hPT := ht Q hQT P ((hQ P).mpr (Or.inl rfl))
  have hDT := ht Q hQT D ((hQ D).mpr (Or.inr rfl))
  have hAT := ht P hPT A ((hP A).mpr (Or.inl rfl))
  have hFT := ht P hPT F ((hP F).mpr (Or.inr rfl))
  have hf := fn0_function_l hKP hF
  have hfT : Fn0_d A T F := fn0_of_function_l hKP ⟨hf.1, hf.2.1, fun a ha => by
    obtain_dep ⟨y, _, hy⟩ := hF.2.1 a ha
    exact ⟨y, (rd_entry_transitive_l ht hFT hy).2, hy⟩⟩
  refine_pack ⟨T, ht, hAT, hFT, hA, hfT, fun a ha => ?_⟩
  obtain_dep ⟨p, hpD, hp⟩ := hD a ha
  obtain_dep ⟨R, hRp, w, hwp, y, _, hR, hy, hw⟩ := (hψ a p).mp hp
  have hpT := ht D hDT p hpD
  have hr := res0_restriction_l hKP hF hR
  refine ⟨R, ht p hpT R hRp, res0_of_restriction_l hKP hfT hr, fun z _ hz => ?_⟩
  have he := hF.2.2 a ha y (hF.bound_l hy).2 z (hF.bound_l hz).2 hy hz
  exact ⟨w, ht p hpT w hwp, he ▸ hw⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Cover
