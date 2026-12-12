import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.CumulativeRank

/-! # 传递集上的秩函数证书

以有界矩阵验证递归等式。秩值严格大于各成员的秩，且它的每个成员都被某个
成员秩达到或超过。这个等式只用函数图、传递定义域及序数值域为界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Rk_label_d / rk_label_m (D f x r) in M using hE :=
  ⟪(∀ y ∈ x, ∀ s ∈ D, rd_entry0_sat_l(y,s,f) → s ∈ r) ∧
    (∀ a ∈ r, ∃ y ∈ x, ∃ s ∈ D, rd_entry0_sat_l(y,s,f) ∧ (a ∈ s ∨ Formula.satisfies_extensionalEq_iff_eq(a,s)))⟫

theorem rk_label_delta_l {n} (D f x r : Term n) : (rk_label_m D f x r).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))
    (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.disj (.mem ..) (.atom ..))))))

variable (k : M.Models KP) in
set_predicate Rk_table_d / rk_table_m (T D f) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ KP.ord0_sat_l(D) ∧ Fn0_d(T,D,f) ∧
    ∀ x ∈ T, ∀ r ∈ D, rd_entry0_sat_l(x,r,f) → Rk_label_d(D,f,x,r)⟫

theorem rk_table_delta_l {n} (T D f : Term n) : (rk_table_m T D f).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rk_label_delta_l ..))))))

/-- 同一批成员的秩只能给出一个上确界。 -/
theorem Rk_label_d.unique_l (k : M.Models KP) {D f x r s : M.Domain}
    (o : M.IsOrdinal r) (p : M.IsOrdinal s)
    (hr : Rk_label_d D f x r) (hs : Rk_label_d D f x s) : r = s := by
  have sub {a b : M.Domain} (ob : M.IsOrdinal b) (ha : Rk_label_d D f x a) (hb : Rk_label_d D f x b) :
      M.MemberSubset a b := by
    intro u hu
    obtain_dep ⟨y, hy, v, hv, yv, h⟩ := ha.2 u hu
    have vb := hb.1 y hy v hv yv
    exact h.elim (ob.transitive v vb u) (fun eq => eq.symm ▸ vb)
  exact k.1.eq_of_same_members r s (fun x => ⟨sub p hr hs x, sub o hs hr x⟩)

variable (k : M.Models KP) in
private set_predicate Rk_agrees_d / rk_agrees_m (f x) in M using (kp_pair_l k), k.1 :=
  ⟪∀ r b V, rd_entry0_sat_l(x,r,f) → v_sat_l(b,V) → (x ∈ V ↔ r ∈ b)⟫

/-- 证书中的秩与原背景累积层完全一致。 -/
theorem Rk_table_d.rank_mem_l (Z : M.Models ZF) {T D f x r b V : M.Domain}
    (h : Rk_table_d T D f) (xr : Rd_entry_d x r f)
    (bv : V_d (kp_pair_l (ZF.modelsKP Z)) b V) : M.mem x V ↔ M.mem r b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let η : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  let φ : UnarySchema 1 := ⟨closedₛ rk_agrees_m (.bound 1) .newest⟩
  have sat x : φ.denote η x ↔ Rk_agrees_d k f x := by
    simp only [φ, schema_eval, rk_agrees_sat_l k]; rfl
  have all := ZF.mem_ind_l M Z I φ η
  apply (sat x).mp (all ?_ x) r b V xr bv
  intro x ih
  apply (sat x).mpr
  intro r b V xr bv
  have ⟨xt, rd⟩ := h.2.2.1.bound_l xr
  have lab := h.2.2.2 x xt r rd xr
  have ob := v_ordinal_l I bv
  constructor
  · intro hx
    obtain_dep ⟨β, W, βb, w, hx⟩ := (ZF.v_unfold_l I Z bv x).mp hx
    refine ordinal_down_l k (h.2.1.mem rd) ob (fun u hu => ?_) βb
    obtain_dep ⟨y, hy, s, _, ys, l⟩ := lab.2 u hu
    have sb := ((sat y).mp (ih y hy) s β W ys w).mp (hx y hy)
    exact l.elim ((ob.mem βb).transitive s sb u) (fun eq => eq.symm ▸ sb)
  · intro rb
    obtain_dep ⟨W, w⟩ := ZF.v_exists_l I Z (h.2.1.mem rd)
    refine (ZF.v_unfold_l I Z bv x).mpr ⟨r, W, rb, w, fun y hy => ?_⟩
    obtain_dep ⟨s, sd, ys⟩ := h.2.2.1.2.1 y (h.1 x xt y hy)
    exact ((sat y).mp (ih y hy) s r W ys w).mpr (lab.1 y hy s sd ys)

/-- 两个秩证书在共同的定义域上给出同一个值。 -/
theorem Rk_table_d.agrees_l (Z : M.Models ZF) {T U D E f g x r s : M.Domain}
    (h : Rk_table_d T D f) (h' : Rk_table_d U E g)
    (xr : Rd_entry_d x r f) (xs : Rd_entry_d x s g) : r = s := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have or := h.2.1.mem (h.2.2.1.bound_l xr).2
  have os := h'.2.1.mem (h'.2.2.1.bound_l xs).2
  rcases KP.ordinal_trichotomy_l k or os with eq | lt | gt
  · exact eq
  · obtain_dep ⟨W, w⟩ := ZF.v_exists_l I Z os
    exact (KP.mem_irrefl_d k s ((h'.rank_mem_l Z xs w).mp ((h.rank_mem_l Z xr w).mpr lt))).elim
  · obtain_dep ⟨W, w⟩ := ZF.v_exists_l I Z or
    exact (KP.mem_irrefl_d k r ((h.rank_mem_l Z xr w).mp ((h'.rank_mem_l Z xs w).mpr gt))).elim

end YesMetaZFC.SetTheory.InnerModel
