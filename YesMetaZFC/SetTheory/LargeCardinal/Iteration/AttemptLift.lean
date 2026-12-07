import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 末结点嵌入确定唯一的联合行图

这里只编码既有节点构造的逐行值方程。完整节点仍由原构造给出；唯一性
使随后收集各结点的秩值可以直接使用替代，而不选择有限行或节点。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Ja_lift_d / ja_lift_m (T G U k π P) in M using I :=
  ⟪esp_function(P) ∧
    (∀ i, (∃ p, esp_entry(i, p, P)) ↔ esp_entry(i, k, T)) ∧
    (∀ i p, esp_entry(i, p, P) → st_rel(p) ∧
    (∀ n y, esp_entry(n, y, p) ↔ n ∈ k ∧ Ja_value_d(G, U, k, π, i, n, y)))⟫

theorem Ja_lift_d.unique_l (hKP : M.Models KP) {T G U k π P Q : M.Domain}
    (h : Ja_lift_d (kp_pair_l hKP) T G U k π P) (g : Ja_lift_d (kp_pair_l hKP) T G U k π Q) : P = Q := by
  have sub {P Q} (h : Ja_lift_d (kp_pair_l hKP) T G U k π P) (g : Ja_lift_d (kp_pair_l hKP) T G U k π Q)
      i p (hp : Rd_entry_d i p P) : Rd_entry_d i p Q := by
    obtain ⟨q, hq⟩ := (g.2.1 i).mpr ((h.2.1 i).mp ⟨p, hp⟩)
    have eq := (h.2.2 i p hp).1.eq_of_pairMember_iff hKP.1 (g.2.2 i q hq).1
      (fun n y => ((h.2.2 i p hp).2 n y).trans ((g.2.2 i q hq).2 n y).symm)
    exact eq.symm ▸ hq
  exact h.1.1.eq_of_pairMember_iff hKP.1 g.1.1 (fun i p => ⟨sub h g i p, sub g h i p⟩)

theorem Ja_node_d.lift_l (hZF : M.Models ZF) {ω T Q G U G₀ U₀ A S o q k P π : M.Domain}
    (tree : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω ω T Q G) (en : Ja_enum_d (kp_pair_l (ZF.modelsKP hZF)) ω ω Q U)
    (node : Ja_node_d (kp_pair_l (ZF.modelsKP hZF)) ω T Q G U A S o q k P)
    (values : ∀ i p, Rd_entry_d i p P → ∀ n y, Rd_entry_d n y p ↔ M.mem n k ∧ Ja_value_d G₀ U₀ k π i n y) :
    Ja_lift_d (kp_pair_l (ZF.modelsKP hZF)) T G₀ U₀ k π P := by
  refine ⟨node.function, node.domain, fun i p hp => ⟨?_, values i p hp⟩⟩
  have hi := (tree.order.bound i k ((node.domain i).mp ⟨p, hp⟩)).1
  obtain_dep ⟨c, X, R, hc, mx⟩ := tree.model_l hZF hi
  obtain ⟨e, he⟩ := (en.domain i).mp hi
  have fn := (node.rows i p c X R e hp hc mx.1 he).1
  exact fun r hr => (fn.1 r hr).elim fun x hx => hx.2.elim fun y hy => ⟨x, y, hy.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
