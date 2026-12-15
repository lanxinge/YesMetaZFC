import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 从奇数枝的继续边得到档案像列

从尾段起点出发，逐个取枝上的直接后继。每个节点都是一条实际继续边的
左端点，因此首项也由下一条边提供。相邻两行重叠的节点由像的唯一性识别。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 五坐标同时增长。最后一张恢复图恰好追加一个有序对。 -/
def Tg_image_growth_d (v w : Fin 5 → M.Domain) : Prop :=
  v 1 = w 1 ∧ M.SuccessorOf (w 0) (v 0) ∧
    (∀ a : Fin 3, M.MemberSubset (v ([2,3,4].get a)) (w ([2,3,4].get a))) ∧
    ∃ x, Rd_entry_d (v 0) x (w 4) ∧ ∀ p, M.mem p (w 4) ↔ M.mem p (v 4) ∨ KPair_d M p (v 0) x

/-- 读出第 i 个节点的档案像，并把五元组编码为 r。 -/
def Tg_image_entry_d (tr : M.Domain → M.Domain → (Fin 5 → M.Domain) → Prop)
    (J i r : M.Domain) : Prop :=
  ∃ k, Rd_entry_d i k J ∧ ∃ m v, tr m k v ∧ Rt_tuple_d v r

/-- 两种档案的行码不同，各自用原来的对象语言公式构图。
其余证明只用同节点像的唯一性和每条继续边的两个真实端点。 -/
theorem It_branch_d.archive_chain_l {ω T b z N : M.Domain}
    (hw : M.IsOmega ω) (order : It_order_d ω T) (branch : It_branch_d ω T b)
    (hz : M.mem z b) (nt : M.TransitiveSet N)
    (tr : M.Domain → M.Domain → (Fin 5 → M.Domain) → Prop)
    (unique : ∀ {m n k v w}, tr m k v → tr n k w → v = w)
    (edge : ∀ x y, M.mem y b → M.mem z y → It_pred_d T x y →
      ∃ m n v w, tr m x v ∧ tr n y w ∧ M.mem (v 0) ω ∧ (∀ a, M.mem (v a) N) ∧
        Tg_node_d I (v 0) (v 1) (v 2) (v 3) (v 4) ∧ Tg_image_growth_d (M := M) v w)
    (graph : ∀ J, (∀ i, M.mem i ω → ∃ r, Tg_image_entry_d (M := M) tr J i r) →
      (∀ i, M.mem i ω → ∀ r s, Tg_image_entry_d (M := M) tr J i r → Tg_image_entry_d (M := M) tr J i s → r = s) →
      ∃ L F, Fn0_d ω L F ∧ ∀ i r, Rd_entry_d i r F → Tg_image_entry_d (M := M) tr J i r) :
    ∃ L J F, Tg_node_sequence_d I ω N L F ∧ Fn0_d ω b J ∧
      (∀ i r v, Rd_entry_d i r F → Rt_tuple_d v r → ∃ k m, Rd_entry_d i k J ∧ tr m k v) ∧
      ∀ i j r s (v w : Fin 5 → M.Domain), M.SuccessorOf j i → Rd_entry_d i r F → Rd_entry_d j s F →
        Rt_tuple_d v r → Rt_tuple_d w s → v 1 = w 1 ∧
          ∃ x, Rd_entry_d (v 0) x (w 4) ∧ ∀ p, M.mem p (w 4) ↔ M.mem p (v 4) ∨ KPair_d M p (v 0) x := by
  obtain_dep ⟨J, jf, _, adjacent, above⟩ := branch.successor_sequence_l hZF hw order hz
  have pair i j x y (succ : M.SuccessorOf j i) (hx : Rd_entry_d i x J) (hy : Rd_entry_d j y J) :
      ∃ m n v w, tr m x v ∧ tr n y w ∧ M.mem (v 0) ω ∧ (∀ a, M.mem (v a) N) ∧
        Tg_node_d I (v 0) (v 1) (v 2) (v 3) (v 4) ∧ Tg_image_growth_d (M := M) v w := by
    have pred := adjacent i j x y succ hx hy
    have mem := (jf.bound_l hy).2
    have zy : M.mem z y := (above i x hx).elim (fun eq => eq.symm ▸ pred.1)
      (fun zx => (order.ordinal.mem (branch.subset y mem)).transitive x pred.1 z zx)
    exact edge x y mem zy pred
  -- 从每个位置的出边读其左端，连起点也不需要单独反查档案。
  have left i k (hk : Rd_entry_d i k J) :
      ∃ m v, tr m k v ∧ M.mem (v 0) ω ∧ (∀ a, M.mem (v a) N) ∧ Tg_node_d I (v 0) (v 1) (v 2) (v 3) (v 4) := by
    obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i (jf.bound_l hk).1
    obtain_dep ⟨y, _, hy⟩ := jf.2.1 j hj
    obtain_dep ⟨m, _, v, _, trace, _, finite, members, node, _⟩ := pair i j k y succ hk hy
    exact ⟨m, v, trace, finite, members, node⟩
  have total i (hi : M.mem i ω) : ∃ r, Tg_image_entry_d (M := M) tr J i r := by
    obtain_dep ⟨k, _, hk⟩ := jf.2.1 i hi
    obtain_dep ⟨m, v, trace, _⟩ := left i k hk
    obtain_dep ⟨r, code⟩ := rt_tuple_exists_l (ZF.modelsKP hZF) v
    exact ⟨r, k, hk, m, v, trace, code⟩
  obtain_dep ⟨L, F, ff, fs⟩ := graph J total (fun i _ r s hr hs => by
    obtain_dep ⟨k, hk, m, v, trace, code⟩ := hr
    obtain_dep ⟨l, hl, n, w, trace', code'⟩ := hs
    have eq := (fn0_function_l (ZF.modelsKP hZF) jf).1.2 i l k hl hk
    subst l
    exact rt_tuple_unique_l hZF.1 code ((unique trace trace').symm ▸ code'))
  have read i r (v : Fin 5 → M.Domain) (hr : Rd_entry_d i r F) (code : Rt_tuple_d v r) :
      ∃ k m, Rd_entry_d i k J ∧ tr m k v := by
    obtain_dep ⟨k, hk, m, w, trace, pack⟩ := fs i r hr
    exact ⟨k, m, hk, rt_tuple_inj_l pack code ▸ trace⟩
  have growth i j r s (v w : Fin 5 → M.Domain) (succ : M.SuccessorOf j i)
      (hr : Rd_entry_d i r F) (hs : Rd_entry_d j s F) (code : Rt_tuple_d v r) (pack : Rt_tuple_d w s) :
      Tg_image_growth_d (M := M) v w := by
    obtain_dep ⟨x, _, hx, hv⟩ := read i r v hr code
    obtain_dep ⟨y, _, hy, hw⟩ := read j s w hs pack
    obtain_dep ⟨_, _, _, _, hv', hw', _, _, _, grow⟩ := pair i j x y succ hx hy
    exact unique hv' hv ▸ unique hw' hw ▸ grow
  refine ⟨L, J, F, ⟨hw, nt, ff, ?_, ?_, ?_⟩, jf, read, ?_⟩
  · intro i r hr
    obtain_dep ⟨_, _, _, v, _, code⟩ := fs i r hr
    exact ⟨v, code⟩
  · intro i r v hr code
    obtain_dep ⟨k, _, hk, trace⟩ := read i r v hr code
    obtain_dep ⟨_, _, trace', data⟩ := left i k hk
    exact unique trace' trace ▸ data
  · intro i j r s v w succ hr hs code pack
    have grow := growth i j r s v w succ hr hs code pack
    exact ⟨grow.2.1, grow.2.2.1⟩
  · intro i j r s v w succ hr hs code pack
    have grow := growth i j r s v w succ hr hs code pack
    exact ⟨grow.1, grow.2.2.2⟩

end YesMetaZFC.SetTheory.LargeCardinal
