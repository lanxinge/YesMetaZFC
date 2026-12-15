import YesMetaZFC.SetTheory.LargeCardinal.Game.OddBranch
import YesMetaZFC.SetTheory.LargeCardinal.Game.EvenTrace

/-! # 传递模型运行的偶数枝

用传递模型中的恒等数字图解释自然数，把外部包含读回本行的成员关系。
此后直接使用同一份请求记录的极限与下降链证明。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private theorem Tg_sequence_d.even_trace_l {ω c o C γ Z A D f : M.Domain} {U : Fin 6 → M.Domain}
    (h : Tg_sequence_d hZF ω c o C γ Z A D f)
    (tree : It_tree_d hZF ω c ω (U 0) (U 1) (U 2) (U 3))
    (columns : ∀ a x, M.mem x (U a) ↔ Tg_run_value_d (n := 63) ⟨8+a.val, by omega⟩ f x) :
    Tg_even_trace_d I 18 ω D f (U 1) (U 2) := by
  refine ⟨h.function, ?_, ?_⟩
  · intro i s hs
    obtain_dep ⟨_, _, v, ps, row, _⟩ := h.rows i s hs
    have src := row.source.source
    obtain_dep ⟨z, chart, _⟩ := rr_layer_mem_l I hZF row.model src.transitive src.omega_mem
      (tree.omega.isOrdinal (ZF.modelsKP hZF)).transitive
    obtain_dep ⟨p, pair, hp⟩ := row.node
    exact ⟨v, ps, row.finite, ⟨p, pair, (columns 1 p).mpr ⟨v, i, s, hs, ps, hp⟩⟩,
      fun p hp => (columns 2 p).mpr ⟨v, i, s, hs, ps, hp⟩,
      row.model.1, ⟨ω, z, row.context, chart⟩, row.record, row.values⟩
  · intro i j s t succ hs ht
    obtain_dep ⟨_, _, v, ps, _⟩ := h.rows i s hs
    obtain_dep ⟨_, _, w, pt, row, _⟩ := h.rows j t ht
    obtain_dep ⟨_, _, _, _, _, _, _, k, z, _, _, _, _, _, edge, control, hz, sub, ne, _⟩ :=
      (h.steps i j s t succ hs ht).read_l hZF ps pt
    refine ⟨v, w, ps, pt, k, z, edge, control, hz, ne, ?_⟩
    intro x hx hzx
    have mem := ((row.model.2 x z).mp hzx).2.2
    have bound := row.values.elim fun bounds _ => bounds 21
    exact (row.model.2 x (w 38)).mpr ⟨hx, bound, sub x mem⟩

theoremₛ Tg_sequence_d.limit_values_l {ω c o C γ Z A D f B d N W P : M.Domain} {U : Fin 6 → M.Domain}
    (h : Tg_sequence_d hZF ω c o C γ Z A D f)
    (tree : It_tree_d hZF ω c ω (U 0) (U 1) (U 2) (U 3))
    (columns : ∀ a x, M.mem x (U a) ↔ Tg_run_value_d (n := 63) ⟨8+a.val,by omega⟩ f x)
    (branch : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 64) f (U 0) x)
    (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω B (U 1) (U 2) d N W P) (a : Fin 46) :
    ∃ F, Fn0_d ω N F ∧ ∀ i x, Rd_entry_d i x F ↔ Tg_limit_value_d (7 : Fin 64) (Fin.natAdd 18 a) f P i x :=
  (h.even_trace_l hZF tree columns).limit_values_l hZF tree branch cone a

theoremₛ Tg_sequence_d.control_const_l {ω c o C γ Z A D f B d N W P : M.Domain} {U : Fin 6 → M.Domain}
    (h : Tg_sequence_d hZF ω c o C γ Z A D f)
    (tree : It_pnice_d hZF ω c ω (U 0) (U 1) (U 2) (U 3) (U 4))
    (columns : ∀ a x, M.mem x (U a) ↔ Tg_run_value_d (n := 63) ⟨8+a.val, by omega⟩ f x)
    (branch : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 64) f (U 0) x)
    (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω B (U 1) (U 2) d N W P) (a : Fin 19) :
    ∃ z, M.mem z N ∧ ∀ i x, Tg_limit_value_d (7 : Fin 64) (Fin.natAdd 18 (a.castAdd 27)) f P i x → x = z :=
  (h.even_trace_l hZF tree.tree columns).control_const_l hZF tree.tree branch cone a

theoremₛ Tg_sequence_d.even_illfounded_l {ω c o C γ Z A D f B : M.Domain} {U : Fin 6 → M.Domain}
    (h : Tg_sequence_d hZF ω c o C γ Z A D f)
    (tree : It_pnice_d hZF ω c ω (U 0) (U 1) (U 2) (U 3) (U 4))
    (columns : ∀ a x, M.mem x (U a) ↔ Tg_run_value_d (n := 63) ⟨8+a.val, by omega⟩ f x)
    (branch : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 64) f (U 0) x) :
    ¬ It_wf_branch_d hZF ω ω (U 0) (U 1) (U 2) B :=
  (h.even_trace_l hZF tree.tree columns).illfounded_l hZF tree.tree branch

/-- 同一共尾枝的原始直接极限实际存在，其商关系不良基。 -/
theoremₛ Tg_sequence_d.even_limit_l ..
    (h) (tree : slotTypeₛ(tree from Tg_sequence_d.even_illfounded_l))
    (columns : slotTypeₛ(columns from Tg_sequence_d.even_illfounded_l))
    (b : It_branch_d ω (U 0) B) (branch) :
    It_ill_branch_d hZF ω ω (U 0) (U 1) (U 2) B :=
  (h.even_trace_l hZF tree.tree columns).limit_l hZF tree.tree branch b

end YesMetaZFC.SetTheory.LargeCardinal
