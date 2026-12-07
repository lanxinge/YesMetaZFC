import YesMetaZFC.Model.Forcing.Proper.Generic.Elementary
import YesMetaZFC.SetTheory.FinitarySlice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 以阶段编号索引的共同泛型选择图

阶段编号是内部有限参数列的末项，条件集和关系由两张实际阶段图读取。
名称环境的泛型像由唯一的 Ng_name_d 确定；判定和选择共用同一个解码式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Ng_index_d / ng_index_m (ω δ F G X k i B R μ a) in M using I :=
  ⟪i ∈ δ ∧ entry_sat_l(i, B, F) ∧ entry_sat_l(i, R, G) ∧ ng_name_sat_l(B, X, μ) ∧
    (∃ l f s, kpair_sat_l(k, l, s) ∧ fseq_end_sat_l(ω, s, f, i) ∧ kpair_sat_l(a, l, f))⟫


theorem ng_index_unique_l (hE : Extensional M) {ω δ F G X k i B R μ a j C S ν d}
    (hF : ∀ i B C, Entry_d M i B F → Entry_d M i C F → B = C)
    (hG : ∀ i R S, Entry_d M i R G → Entry_d M i S G → R = S)
    (h : Ng_index_d I ω δ F G X k i B R μ a) (h' : Ng_index_d I ω δ F G X k j C S ν d) :
    i = j ∧ B = C ∧ R = S ∧ μ = ν ∧ a = d := by
  obtain_dep ⟨hi, hiB, hiR, hμ, l, f, s, hk, hs, ha⟩ := h
  obtain_dep ⟨hj, hjC, hjS, hν, l', f', s', hk', hs', hd⟩ := h'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hk hk'
  obtain ⟨rfl, rfl⟩ := fseq_end_unique_l I hE hs hs'
  have hBC := hF i B C hiB hjC
  have hRS := hG i R S hiR hjS
  subst C S
  exact ⟨rfl, rfl, rfl, ng_name_unique_l M hE hμ hν, kpair_unique_l M hE ha hd⟩

noncomputable def Ng_index_op_d (k : Bool) (B R b ω X w μ u a t : M.Domain) : Prop :=
  if k then Ng_select_op_d I (ssk_mem_s kpair_convention_l) (ng_elementary_env_l w μ u) B R B b ω X u a t
  else Ng_dense_op_d (ssk_mem_s kpair_convention_l) (ng_elementary_env_l w μ u) B R B b X a t

private theorem ng_dense_anchor_sat_l (hE : Extensional M) {n d} (φ : UnarySchema (n+3)) (ρ : Env M d)
    (e : Fin n → Term d) (B R z b X k D u : Term d) :
    Formula.satisfies ρ (ng_dense_op_m φ e B R z b X k D) ↔
      Ng_dense_op_d φ ⟨fun i => (e i).eval ρ, fun _ => u.eval ρ⟩
        (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (X.eval ρ) (k.eval ρ) (D.eval ρ) :=
  (ng_dense_op_sat_l hE φ ρ e B R z b X k D).trans
    (ng_dense_env_l hE φ ⟨fun i => (e i).eval ρ, ρ.free⟩
      ⟨fun i => (e i).eval ρ, fun _ => u.eval ρ⟩ (fun _ => rfl) ..)

private theorem ng_select_anchor_sat_l (hE : Extensional M) {n d} (φ : UnarySchema (n+3)) (ρ : Env M d)
    (e : Fin n → Term d) (B R z b ω X u k t : Term d) :
    Formula.satisfies ρ (ng_select_op_m φ e B R z b ω X u k t) ↔
      Ng_select_op_d I φ ⟨fun i => (e i).eval ρ, fun _ => u.eval ρ⟩
        (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (ω.eval ρ) (X.eval ρ) (u.eval ρ) (k.eval ρ) (t.eval ρ) :=
  (ng_select_op_sat_l I hE φ ρ e B R z b ω X u k t).trans
    (ng_select_env_l I hE φ ⟨fun i => (e i).eval ρ, ρ.free⟩
      ⟨fun i => (e i).eval ρ, fun _ => u.eval ρ⟩ (fun _ => rfl) ..)

variable (hE : Extensional M) (k : Bool) in
set_predicate Ng_index_op_check_d / ng_index_op_m (B R b ω X w μ u a t) in M
    using I, hE, (ssk_mem_s kpair_convention_l) satisfies ng_index_op_read_l :=
  ⟪if k then ng_select_anchor_sat_l(rowₛ[u,μ,w], B, R, B, b, ω, X, u, a, t)
    else ng_dense_anchor_sat_l(rowₛ[u,μ,w], B, R, B, b, X, a, t, u)⟫

theorem ng_index_op_sat_l (hE : Extensional M) {n} (k : Bool) (ρ : Env M n)
    (B R b ω X w μ u a t : Term n) :
    Formula.satisfies ρ (ng_index_op_m k B R b ω X w μ u a t) ↔
      Ng_index_op_d I k (B.eval ρ) (R.eval ρ) (b.eval ρ) (ω.eval ρ) (X.eval ρ)
        (w.eval ρ) (μ.eval ρ) (u.eval ρ) (a.eval ρ) (t.eval ρ) := by
  rw [ng_index_op_read_l I hE k]
  cases k <;> simp only [Ng_index_op_check_d, Ng_index_op_d, Bool.false_eq_true, ↓reduceIte]
  · exact ng_dense_env_l hE _ _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) ..
  · exact ng_select_env_l I hE _ _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) ..

set_predicate Ng_index_exists_d / ng_index_exists_m (ω δ F G X p) in M using I :=
  ⟪∃ i B R μ a, ng_index_sat_l(ω, δ, F, G, X, p, i, B, R, μ, a)⟫

variable (hE : Extensional M) (k : Bool) in
set_predicate Ng_joint_d / ng_joint_m (ω δ F G b X w u p t) in M using I, hE, k :=
  ⟪(∃ i B R μ a, ng_index_sat_l(ω, δ, F, G, X, p, i, B, R, μ, a) ∧
    ng_index_op_sat_l(B, R, b, ω, X, w, μ, u, a, t)) ∨
      ¬ Ng_index_exists_d(ω, δ, F, G, X, p) ∧ Formula.satisfies_extensionalEq_iff_eq(t, u)⟫

end YesMetaZFC.Model.Forcing.Internal
