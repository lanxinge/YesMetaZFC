import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.SetTheory.FinitaryHull

/-! # 规范 Skolem 函数的内部图

规则号编码原生公式及见证变量，有限实参列的末项为默认赋值。定义域恰是存在
规范返回值的输入集合。因而可以对同一张图作内部 ω 递归。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_sw_closed_d / ra_sw_closed_m (ω A C L H) in M using k, k.1, (kp_pair_l k) :=
  ⟪H ⊆ C ∧ ∀ u ∈ H, ∀ a n F r, Ss1_formula_d(ω, a, n, F, r) → ∀ i ∈ ω, ∀ b ∈ ω, ∀ s,
    Formula.satisfies_isFunctionFromTo_iff(s, b, H) → ∀ x ∈ C, Ra_sw_val_d(A, C, L, u, a, i, s, x) → x ∈ H⟫

variable (k : M.Models KP) in
set_predicate Ra_sw_hull_d / ra_sw_hull_m (ω A C L T H) in M using k, k.1 :=
  ⟪T ⊆ H ∧ Ra_sw_closed_d(ω, A, C, L, H) ∧ ∀ D, T ⊆ D → Ra_sw_closed_d(ω, A, C, L, D) → H ⊆ D⟫

variable (k : M.Models KP) in
/-- 一次规范选值，输入由有限实参及一份真实的 Σ₁ 公式码指定。 -/
set_predicate Ra_sw_value_d / ra_sw_value_m (ω A C L H x) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ u ∈ H, ∃ a n F r, Ss1_formula_d(ω,a,n,F,r) ∧ ∃ i ∈ ω, ∃ b ∈ ω, ∃ s,
    Formula.satisfies_isFunctionFromTo_iff(s,b,H) ∧ x ∈ C ∧ Ra_sw_val_d(A,C,L,u,a,i,s,x)⟫

variable (k : M.Models KP) in
set_predicate Ra_sw_label_d / ra_sw_label_m (ω t a i) in M using (kp_pair_l k) :=
  ⟪i ∈ ω ∧ ∃ z n F r, Oc_pair_d(z, i, t) ∧ Sc_num_d(ω, a, z) ∧ Ss1_formula_d(ω, a, n, F, r)⟫

variable (k : M.Models KP) in
set_predicate Ra_sw_args_d / ra_sw_args_m (ω C v s b u e) in M using k.1, (kp_pair_l k) :=
  ⟪b ∈ ω ∧ e ∈ ω ∧ KP.succ0_sat_l(e, b) ∧
    Formula.satisfies_isFunctionFromTo_iff(v, e, C) ∧ Formula.satisfies_isFunctionFromTo_iff(s, b, C) ∧
    s ⊆ v ∧ rd_entry0_sat_l(b, u, v)⟫

variable (k : M.Models KP) in
set_predicate Ra_sw_eval_d / ra_sw_eval_m (ω A C L q x) in M using k, k.1 :=
  ⟪∃ t v a i s b u e, kpair_sat_l(q, t, v) ∧ Ra_sw_label_d(ω, t, a, i) ∧
    Ra_sw_args_d(ω, C, v, s, b, u, e) ∧ x ∈ C ∧ Ra_sw_val_d(A, C, L, u, a, i, s, x)⟫

private theorem Ra_sw_label_d.natural_l (Z : M.Models ZF) {ω t a i : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_sw_label_d (ZF.modelsKP Z) ω t a i) : M.mem t ω := by
  obtain_dep ⟨iw, z, n, F, r, ht, hz, _⟩ := h
  let I := kp_pair_l (ZF.modelsKP Z)
  balance [oc_pair_natural_l, sc_num_natural_l]

private theorem Ra_sw_eval_d.unique_l (Z : M.Models ZF) {ω A β C L q x y : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L)
    (h : Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x) (g : Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q y) :
    x = y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨t, v, a, i, s, b, u, e, ht, hl, hf, _, hx⟩ := h
  obtain_dep ⟨t', v', a', i', s', b', u', e', ht', hl', hf', _, hy⟩ := g
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ht ht'
  obtain_dep ⟨_, z, _, _, _, hz, ha, _⟩ := hl
  obtain_dep ⟨_, z', _, _, _, hz', ha', _⟩ := hl'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I Z hz hz'
  have ea := sc_num_injective_l I Z hw ha ha'
  subst a'
  obtain ⟨bw, _, hbe, fv, fs, sv, vu⟩ := hf
  obtain ⟨_, _, hbe', fv', fs', sv', vu'⟩ := hf'
  have ee := fv.2.1.eq Z.1 fv'.2.1
  subst e'
  have eb := hbe.predecessor_eq Z.1 (hw.members_areOrdinals k b bw) hbe'
  subst b'
  have eu := fv.1.2 b u u' vu vu'
  subst u'
  have incl {s₀ s₁} (f₀ : M.IsSetFunctionFromTo I s₀ b C) (f₁ : M.IsSetFunctionFromTo I s₁ b C)
      (h₀ : M.MemberSubset s₀ v) (h₁ : M.MemberSubset s₁ v) : M.MemberSubset s₀ s₁ := by
    intro p hp
    obtain_dep ⟨j, w, h⟩ := f₀.1.1 p hp
    obtain_dep ⟨w', _, p', h', hp'⟩ := f₁.2.2 j (f₀.input_mem_of_pairMember ⟨p, h, hp⟩)
    have eq := fv.1.2 j w w' ⟨p, h, h₀ p hp⟩ ⟨p', h', h₁ p' hp'⟩
    exact I.unique (eq ▸ h) h' ▸ hp'
  have es := Z.1.eq_of_same_members s s' fun p => ⟨incl fs fs' sv sv' p, incl fs' fs sv' sv p⟩
  subst s'
  exact hx.unique_l hy (ra_order_coherence_l (ZF.models_kpi_l Z) ob hL).2.1

/-- 将实际 Skolem 选值图收集成以自然规则号和内部有限实参列为输入的偏函数。 -/
theorem ra_sw_table_l (Z : M.Models ZF) {ω A β C L : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L) :
    ∃ D G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G D C ∧
      ∀ q x, Rd_entry_d q x G ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I Z hw C
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I ω S
  let ρ : Env M 4 := ⟨fun j => [L, C, A, ω].get j, fun _ => C⟩
  let φ : BinarySchema 4 := {code := closedₛ (ra_sw_eval_m (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ψ : UnarySchema 4 := {code := closedₛ .existsE φ.code.erase}
  have sat q x : φ.denote ρ q x ↔ Ra_sw_eval_d k ω A C L q x :=
    readₛ ra_sw_eval_sat_l k ..
  have src q : ψ.denote ρ q ↔ ∃ x, Ra_sw_eval_d k ω A C L q x := by
    simp only [ψ, schema_read, Formula.satisfies_exists_iff]
    exact exists_congr fun x => (φ.denote_iff ρ q x).symm.trans (sat q x)
  have bound {q x} (h : Ra_sw_eval_d k ω A C L q x) : M.mem q P ∧ M.mem x C := by
    obtain_dep ⟨t, v, a, i, s, b, u, e, ht, hl, hs, xC, _⟩ := h
    exact ⟨(hP q).mpr ⟨t, hl.natural_l Z hw, v, (hS v).mpr ⟨e, hs.2.1, hs.2.2.2.1⟩, ht⟩, xC⟩
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d Z ψ ρ P
  have dom q : M.mem q D ↔ ∃ x, Ra_sw_eval_d k ω A C L q x :=
    ((hD q).trans (and_congr_right fun _ => src q)).trans
      ⟨And.right, fun h => ⟨h.elim (fun _ v => (bound v).1), h⟩⟩
  obtain_dep ⟨G, fn, read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := C)
    (fun q h => ((dom q).mp h).imp fun x => (sat q x).mpr)
    (fun q _ x y h g => ((sat q x).mp h).unique_l Z hw ob hL ((sat q y).mp g))
    (fun q x _ h => (bound ((sat q x).mp h)).2)
  exact ⟨D, G, fn, fun q x => ((read q x).trans (and_congr_right fun _ => sat q x)).trans
    ⟨And.right, fun h => ⟨(dom q).mpr ⟨x, h⟩, h⟩⟩⟩

/-- 偏函数的一步运算值恰是规范选值，保留原公式和有限实参。 -/
theorem ra_sw_table_value_l (Z : M.Models ZF) {ω A C L G H x : M.Domain} (hw : M.IsOmega ω)
    (read : ∀ q x, Rd_entry_d q x G ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x)
    (hH : M.MemberSubset H C) :
    Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω ω G H x ↔ Ra_sw_value_d (ZF.modelsKP Z) ω A C L H x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  constructor
  · rintro ⟨m, v, t, q, _, fv, _, hq, hx⟩
    obtain_dep ⟨t', v', a, i, s, b, u, e, hq', hl, hs, xC, hx⟩ := (read q x).mp hx
    obtain ⟨rfl, rfl⟩ := I.injective hq hq'
    obtain_dep ⟨iw, z, n, F, r, _, _, ha⟩ := hl
    obtain ⟨bw, _, _, _, fs, sub, bu⟩ := hs
    have fs' : M.IsSetFunctionFromTo I s b H := ⟨fs.1, fs.2.1, fun j hj => by
      obtain_dep ⟨w, _, p, hp, hs⟩ := fs.2.2 j hj
      exact ⟨w, fv.output_mem_of_pairMember ⟨p, hp, sub p hs⟩, p, hp, hs⟩⟩
    exact ⟨u, fv.output_mem_of_pairMember bu, a, n, F, r, ha, i, iw, b, bw, s, fs', xC, hx⟩
  · rintro ⟨u, hu, a, n, F, r, ha, i, iw, b, bw, s, fs, xC, hx⟩
    have ord {j} (hj : M.mem j ω) := hw.members_areOrdinals k j hj
    obtain_dep ⟨z, hz⟩ := sc_num_exists_l I Z hw ha.1
    have zw := sc_num_natural_l I Z hw hz
    obtain_dep ⟨t, ht⟩ := oc_pair_exists_l I Z (ord zw) (ord iw)
    obtain_dep ⟨e, he, ew⟩ := hw.1.2 b bw
    obtain_dep ⟨v, fv, app⟩ := Combinatorics.tr_append_l I k (ord bw) he fs hu
    obtain_dep ⟨q, hq⟩ := I.total t v
    have args : Ra_sw_args_d k ω C v s b u e := ⟨bw, ew, he, fv.mono_target_l I hH, fs.mono_target_l I hH,
      (fun p hp => by
        obtain_dep ⟨j, w, hj⟩ := fs.1.1 p hp
        obtain_dep ⟨p', hj', hv⟩ := (app j w).mpr (Or.inl ⟨p, hj, hp⟩)
        exact I.unique hj' hj ▸ hv), (app b u).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    exact ⟨e, v, t, q, ew, fv, oc_pair_natural_l I Z hw zw iw ht, hq,
      (read q x).mpr ⟨t, v, a, i, s, b, u, e, hq, ⟨iw, z, n, F, r, ht, hz, ha⟩, args, xC, hx⟩⟩

theorem ra_sw_table_closed_l (Z : M.Models ZF) {ω A C L G H : M.Domain} (hw : M.IsOmega ω)
    (read : ∀ q x, Rd_entry_d q x G ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x)
    (hH : M.MemberSubset H C) :
    Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω ω G H ↔ Ra_sw_closed_d (ZF.modelsKP Z) ω A C L H := by
  have val (x : M.Domain) := ra_sw_table_value_l Z hw (x := x) read hH
  exact ⟨fun h => ⟨hH, fun u hu a n F r hF i hi b hb s hs x hx hₓ =>
    h x ((val x).mpr ⟨u, hu, a, n, F, r, hF, i, hi, b, hb, s, hs, hx, hₓ⟩)⟩, fun h x v => by
      obtain_dep ⟨u, hu, a, n, F, r, hF, i, hi, b, hb, s, hs, hx, hₓ⟩ := (val x).mp v
      exact h.2 u hu a n F r hF i hi b hb s hs x hx hₓ⟩

/-- 最小规范壳是同一张偏函数图的 ω 步闭包，每一步在原模型内可读。 -/
theorem Ra_sw_hull_d.chain_l (Z : M.Models ZF) {ω A β C L T H : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ D G P Q, M.IsSetFunctionFromTo I G D C ∧
      (∀ q x, Rd_entry_d q x G ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω A C L q x) ∧
      M.IsPowerSetOf P C ∧ M.IsSetFunctionFromTo I Q ω P ∧
      (∀ e, (∀ x, ¬ M.mem x e) → M.PairMember I e T Q) ∧
      (∀ i j B E, M.SuccessorOf j i → M.PairMember I i B Q → M.PairMember I j E Q → Fc_step_d I ω ω G B E) ∧
      Cc_union_d I Q H ∧ Fc_hull_d I ω C ω G T H := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨D, G, fn, read⟩ := ra_sw_table_l Z hw ob hL
  have sub : M.MemberSubset T C := fun x hx => h.2.1.1 x (h.1 x hx)
  obtain_dep ⟨P, Q, N, hP, hQ, zero, step, un, hull⟩ := ZF.fc_hull_chain_l I Z hw (T := ω) fn sub
  have eq : N = H := Z.1.eq_of_same_members N H fun x =>
    ⟨hull.2.2.2 H h.1 ((ra_sw_table_closed_l Z hw read h.2.1.1).mpr h.2.1) x,
      h.2.2 N hull.1 ((ra_sw_table_closed_l Z hw read hull.2.1).mp hull.2.2.1) x⟩
  subst N
  exact ⟨D, G, P, Q, fn, read, hP, hQ, zero, step, un, hull⟩

end YesMetaZFC.SetTheory.InnerModel
