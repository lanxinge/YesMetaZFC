import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Graph
import YesMetaZFC.SetTheory.KP.Sigma1

section _merged_0_Program
/-! # 集合程序及独立求值语义

程序有 n 个集合寄存器。局部绑定压栈；有界循环对源集合的每个成员求值，
形成模型内部的结果族，再取并。程序中没有公式求值或可定义性预言机。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

inductive Cp_code : Nat → Type where
  | var {n} : Fin n → Cp_code n
  | zero {n} : Cp_code n
  | op {n} : Rd_sym → Cp_code n → Cp_code n → Cp_code n → Cp_code n
  | let1 {n} : Cp_code n → Cp_code (n + 1) → Cp_code n
  | bunion {n} : Cp_code n → Cp_code (n + 1) → Cp_code n

noncomputable def Cp_eval_d : {n : Nat} → Cp_code n → Env M n → M.Domain → Prop
  | _, .var i, ρ, y => y = ρ.bound i
  | _, .zero, _, y => ∀ t, ¬ M.mem t y
  | _, .op k p q r, ρ, y => ∃ a b c,
      Cp_eval_d p ρ a ∧ Cp_eval_d q ρ b ∧ Cp_eval_d r ρ c ∧ Rd_fun_d k a b c y
  | _, .let1 p q, ρ, y => ∃ a, Cp_eval_d p ρ a ∧ Cp_eval_d q (ρ.push a) y
  | _, .bunion p q, ρ, y => ∃ X R, Cp_eval_d p ρ X ∧
      (∀ z, M.mem z X → ∃ v, Cp_eval_d q (ρ.push z) v) ∧
      (∀ v, M.mem v R ↔ ∃ z, M.mem z X ∧ Cp_eval_d q (ρ.push z) v) ∧ M.IsUnionOf y R

theorem cp_eval_unique_l (hE : Extensional M) {n} (p : Cp_code n) (ρ : Env M n)
    {y z : M.Domain} (hy : Cp_eval_d p ρ y) (hz : Cp_eval_d p ρ z) : y = z := by
  induction p generalizing y z with
  | var i => exact hy.trans hz.symm
  | zero => exact hE.eq_of_same_members y z (fun t => iff_of_false (hy t) (hz t))
  | op k p q r ih jh kh =>
    obtain_dep ⟨a, b, c, ha, hb, hc, hy⟩ := hy
    obtain_dep ⟨a', b', c', ha', hb', hc', hz⟩ := hz
    have he := ih ρ ha ha'; subst a'
    have he := jh ρ hb hb'; subst b'
    have he := kh ρ hc hc'; subst c'
    exact rd_fun_unique_l hE hy hz
  | let1 p q ih jh =>
    obtain_dep ⟨a, ha, hy⟩ := hy
    obtain_dep ⟨b, hb, hz⟩ := hz
    have he := ih ρ ha hb; subst b
    exact jh (ρ.push a) hy hz
  | bunion p q ih _ =>
    obtain_dep ⟨X, R, hx, _, hr, hy⟩ := hy
    obtain_dep ⟨X', R', hx', _, hr', hz⟩ := hz
    have he := ih ρ hx hx'; subst X'
    have he := hE.eq_of_same_members R R' (fun t => (hr t).trans (hr' t).symm); subst R'
    exact hE.eq_of_same_members y z (fun t => (hy t).trans (hz t).symm)

/-- 计算证书的所有中间对象都在同一个内部集合界中。 -/
noncomputable def Cp_cert_d : {n : Nat} → Cp_code n → Env M n → M.Domain → M.Domain → Prop
  | _, .var i, ρ, y, _ => y = ρ.bound i
  | _, .zero, _, y, _ => ∀ t, ¬ M.mem t y
  | _, .op k p q r, ρ, y, T => ∃ a, M.mem a T ∧ ∃ b, M.mem b T ∧ ∃ c, M.mem c T ∧
      Cp_cert_d p ρ a T ∧ Cp_cert_d q ρ b T ∧ Cp_cert_d r ρ c T ∧ Rd_fun_d k a b c y
  | _, .let1 p q, ρ, y, T => ∃ a, M.mem a T ∧ Cp_cert_d p ρ a T ∧ Cp_cert_d q (ρ.push a) y T
  | _, .bunion p q, ρ, y, T => ∃ X, M.mem X T ∧ ∃ R, M.mem R T ∧ Cp_cert_d p ρ X T ∧
      (∀ z, M.mem z X → ∃ v, M.mem v R ∧ Cp_cert_d q (ρ.push z) v T) ∧
      (∀ v, M.mem v R → ∃ z, M.mem z X ∧ Cp_cert_d q (ρ.push z) v T) ∧ M.IsUnionOf y R

theorem cp_cert_sound_l (hE : Extensional M) {n} (p : Cp_code n) (ρ : Env M n)
    {y T : M.Domain} (h : Cp_cert_d p ρ y T) : Cp_eval_d p ρ y := by
  induction p generalizing y with
  | var i => exact h
  | zero => exact h
  | op k p q r ih jh kh =>
    obtain_dep ⟨a, _, b, _, c, _, ha, hb, hc, hy⟩ := h
    exact_pack ⟨a, b, c, ih ρ ha, jh ρ hb, kh ρ hc, hy⟩
  | let1 p q ih jh =>
    obtain_dep ⟨a, _, ha, hy⟩ := h
    exact ⟨a, ih ρ ha, jh (ρ.push a) hy⟩
  | bunion p q ih jh =>
    obtain_dep ⟨X, _, R, _, hx, ht, hr, hy⟩ := h
    refine_pack ⟨X, R, ih ρ hx, fun z hz => (ht z hz).imp (fun v hv => jh (ρ.push z) hv.2), fun v => ?_, hy⟩
    refine ⟨fun hv => (hr v hv).imp (fun z hz => ⟨hz.1, jh (ρ.push z) hz.2⟩), fun ⟨z, hz, hv⟩ => ?_⟩
    obtain_dep ⟨w, hwR, hw⟩ := ht z hz
    exact cp_eval_unique_l hE q (ρ.push z) (jh (ρ.push z) hw) hv ▸ hwR

theorem cp_cert_mono_l {n} (p : Cp_code n) (ρ : Env M n) {y T U : M.Domain}
    (htu : M.MemberSubset T U) (h : Cp_cert_d p ρ y T) : Cp_cert_d p ρ y U := by
  induction p generalizing y with
  | var i => exact h
  | zero => exact h
  | op k p q r ih jh kh =>
    obtain_dep ⟨a, haT, b, hbT, c, hcT, ha, hb, hc, hy⟩ := h
    exact_pack ⟨a, htu a haT, b, htu b hbT, c, htu c hcT, ih ρ ha, jh ρ hb, kh ρ hc, hy⟩
  | let1 p q ih jh =>
    obtain_dep ⟨a, haT, ha, hy⟩ := h
    exact ⟨a, htu a haT, ih ρ ha, jh (ρ.push a) hy⟩
  | bunion p q ih jh =>
    obtain_dep ⟨X, hXT, R, hRT, hx, ht, hr, hy⟩ := h
    exact_pack ⟨X, htu X hXT, R, htu R hRT, ih ρ hx,
      fun z hz => (ht z hz).imp (fun v hv => ⟨hv.1, jh (ρ.push z) hv.2⟩),
      fun v hv => (hr v hv).imp (fun z hz => ⟨hz.1, jh (ρ.push z) hz.2⟩), hy⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Program

section _merged_1_Formula
/-! # 程序到 Σ₁ 公式的可执行编译

矩阵只检查有界的计算证书。中间寄存器和循环结果族都显式受同一集合界约束。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def cp_cert_m : {n d : Nat} → Cp_code n → (Fin n → Term d) → Term d → Term d → Formula 1 d
  | _, _, .var i, e, y, _ => Formula.extensionalEq y (e i)
  | _, _, .zero, _, y, _ => Formula.forallMem y .falsum
  | _, _, .op k p q r, e, y, T =>
      Formula.existsMem T (Formula.existsMem T.weaken (Formula.existsMem T.weaken.weaken
        (.conj (cp_cert_m p (fun i => (e i).weaken.weaken.weaken) (.bound 2) T.weaken.weaken.weaken)
          (.conj (cp_cert_m q (fun i => (e i).weaken.weaken.weaken) (.bound 1) T.weaken.weaken.weaken)
            (.conj (cp_cert_m r (fun i => (e i).weaken.weaken.weaken) .newest T.weaken.weaken.weaken)
              (rd_graph_m k (.bound 2) (.bound 1) .newest y.weaken.weaken.weaken))))))
  | _, _, .let1 p q, e, y, T => Formula.existsMem T
      (.conj (cp_cert_m p (fun i => (e i).weaken) .newest T.weaken)
        (cp_cert_m q (Fin.cases .newest (fun i => (e i).weaken)) y.weaken T.weaken))
  | _, _, .bunion p q, e, y, T => Formula.existsMem T (Formula.existsMem T.weaken
      (.conj (cp_cert_m p (fun i => (e i).weaken.weaken) (.bound 1) T.weaken.weaken)
        (.conj (Formula.forallMem (.bound 1) (Formula.existsMem (.bound 1)
          (cp_cert_m q (Fin.cases (.bound 1) (fun i => (e i).weaken.weaken.weaken.weaken)) .newest T.weaken.weaken.weaken.weaken)))
          (.conj (Formula.forallMem .newest (Formula.existsMem (.bound 2)
            (cp_cert_m q (Fin.cases .newest (fun i => (e i).weaken.weaken.weaken.weaken)) (.bound 1) T.weaken.weaken.weaken.weaken)))
            (rd_graph_m .union .newest .newest .newest y.weaken.weaken)))))

@[simp] theorem cp_cons_closed_l {n d} (t : Term d) (e : Fin n → Term d) :
    (∀ i : Fin (n + 1), (Fin.cases t e i : Term d).freeSupport = []) ↔ t.freeSupport = [] ∧ ∀ i, (e i).freeSupport = [] :=
  ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h => Fin.cases h.1 h.2⟩

@[simp] theorem cp_cert_closed_l {n d} (p : Cp_code n) (e : Fin n → Term d) (y T : Term d)
    (he : ∀ i, (e i).freeSupport = []) (hy : y.freeSupport = []) (hT : T.freeSupport = []) :
    (cp_cert_m p e y T).FreeClosed := by
  induction p generalizing d with
  | var i => simp -implicitDefEqProofs [cp_cert_m, he, hy]
  | zero => simp -implicitDefEqProofs [cp_cert_m, Definitional.Formula.FreeClosed, hy]
  | op k p q r ih jh kh =>
    simp -implicitDefEqProofs [cp_cert_m, Definitional.Formula.FreeClosed, ih, jh, kh, he, hy, hT]
  | let1 p q ih jh | bunion p q ih jh =>
    simp -implicitDefEqProofs [cp_cert_m, Definitional.Formula.FreeClosed, ih, jh, he, hy, hT]

theorem cp_cert_delta_l {n d} (p : Cp_code n) (e : Fin n → Term d) (y T : Term d) :
    (cp_cert_m p e y T).IsDelta0 := by
  induction p generalizing d with
  | var i => exact .atom _ _ _
  | zero => exact .forallMem _ .falsum
  | op k p q r ih jh kh => exact .existsMem _ (.existsMem _ (.existsMem _
      (.conj (ih ..) (.conj (jh ..) (.conj (kh ..) (rd_graph_delta_l ..))))))
  | let1 p q ih jh => exact .existsMem _ (.conj (ih ..) (jh ..))
  | bunion p q ih jh => exact .existsMem _ (.existsMem _ (.conj (ih ..)
      (.conj (.forallMem _ (.existsMem _ (jh ..)))
        (.conj (.forallMem _ (.existsMem _ (jh ..))) (rd_graph_delta_l ..)))))

theorem cp_env_cons_l {n d} (ρ : Env M d) (t : Term d) (e : Fin n → Term d) :
    (⟨fun i => (Fin.cases t e i : Term d).eval ρ, ρ.free⟩ : Env M (n + 1)) =
      (⟨fun i => (e i).eval ρ, ρ.free⟩ : Env M n).push (t.eval ρ) := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩

theorem cp_cert_sat_l (hKP : M.Models KP) {n d} (p : Cp_code n) (ρ : Env M d)
    (e : Fin n → Term d) (y T : Term d) :
    Formula.satisfies ρ (cp_cert_m p e y T) ↔
      Cp_cert_d p ⟨fun i => (e i).eval ρ, ρ.free⟩ (y.eval ρ) (T.eval ρ) := by
  induction p generalizing d with
  | var i => exact Formula.satisfies_extensionalEq_iff_eq hKP.1 _ _ _
  | zero => simp only [cp_cert_m, Cp_cert_d, Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff]
  | op k p q r ih jh kh =>
    simp only [cp_cert_m, Cp_cert_d, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      ih, jh, kh, rd_graph_sat_l hKP, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    rfl
  | let1 p q ih jh | bunion p q ih jh =>
    simp only [cp_cert_m, Cp_cert_d, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_conj_iff, ih, jh, cp_env_cons_l, rd_graph_sat_l hKP,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    rfl

noncomputable def cp_graph_s {n} (p : Cp_code (n + 1)) : S1_binary n where
  matrix := {
    code := closedₛ[cp_cert_closed_l _ _ _ _ (fun _ => rfl) rfl rfl] cp_cert_m p (fun i => .bound ⟨i.val + 2, by omega⟩) (.bound 1) .newest
    delta0 := deltaₛ cp_cert_delta_l .. }

theorem cp_matrix_sat_l (hKP : M.Models KP) {n} (p : Cp_code (n + 1)) (ρ : Env M n) (x y T : M.Domain) :
    (cp_graph_s p).matrix.toUnarySchema.denote ((ρ.push x).push y) T ↔ Cp_cert_d p (ρ.push x) y T := by
  simp only [schema_eval, cp_graph_s]
  exact cp_cert_sat_l hKP _ _ _ _ _

theorem cp_graph_sound_l (hKP : M.Models KP) {n} (p : Cp_code (n + 1)) (ρ : Env M n) {x y : M.Domain}
    (h : (cp_graph_s p).schema.denote ρ x y) : Cp_eval_d p (ρ.push x) y := by
  obtain_dep ⟨T, ht⟩ := ((cp_graph_s p).sat_l ρ x y).mp h
  exact cp_cert_sound_l hKP.1 p _ ((cp_matrix_sat_l hKP p ρ x y T).mp ht)

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Formula
