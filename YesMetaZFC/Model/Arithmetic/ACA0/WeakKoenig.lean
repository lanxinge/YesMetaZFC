import YesMetaZFC.Model.Arithmetic.ACA0.Tree
import YesMetaZFC.Model.Arithmetic.ACA0.Rules
import YesMetaZFC.Model.Arithmetic.ACA0.Expansion
import YesMetaZFC.Model.Arithmetic.Z2.Completeness

/-! # ACA₀ 推出弱 König 引理

任意长延拓的节点至少有一个同样可延拓的孩子，否则两个子树的高度有共同上界。
在模型内沿确定性选枝关系归纳出每个长度的 β 历史，再用算术理解收集方向位。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Tree
open Logic FirstOrder Logic.Arithmetic.ACA0 Logic.Arithmetic.ACA0.Tree
set_option autoImplicit false
universe u
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {𝒩 : Structure.{0,0,0,u} τ}
local_alias "D" => Z2.num_l 𝒩
local_alias "M" => Z2.reduct_m 𝒩
local_alias "PA₀" => Logic.Arithmetic.PA.theory_m

theorem unbounded_child_m (hPA : Theory.Models M PA₀) {T : Z2.set_l 𝒩} {a : D}
    (ha : Inf_d T a) : Inf_d T (left_l a) ∨ Inf_d T (right_l a) := by
  classical
  apply Classical.byContradiction
  intro bad
  have bound (s : D) (dead : ¬ Inf_d T s) :
      ∃ k, ∀ z, Z2.mem_l s T → ¬ PA.Walk.walk_l (ℳ := M) (fun _ => Edge_d T) s k z := by
    by_cases hs : Z2.mem_l s T
    · have hn : ¬ ∀ k, ∃ z, PA.Walk.walk_l (ℳ := M) (fun _ => Edge_d T) s k z :=
        fun h => dead ⟨hs, h⟩
      obtain_dep ⟨k, hk⟩ := Classical.not_forall.mp hn
      exact ⟨k, fun z _ hz => hk ⟨z, hz⟩⟩
    · exact ⟨zero_l M, fun _ h _ => hs h⟩
  obtain_dep ⟨l, hl⟩ := bound (left_l a) (fun h => bad (.inl h))
  obtain_dep ⟨r, hr⟩ := bound (right_l a) (fun h => bad (.inr h))
  let n := add_l (ℳ := M) l r
  obtain_dep ⟨y, hy⟩ := ha.2 (succ_l (ℳ := M) n)
  obtain_dep ⟨z, hz, tail⟩ := PA.Walk.tail_m hPA hy
  rcases hz.2 with e | e <;> subst z
  · obtain_dep ⟨w, hw⟩ := PA.Walk.prefix_m hPA tail (show le_l (ℳ := M) l n from ⟨r, rfl⟩)
    exact hl w hz.1 hw
  · obtain_dep ⟨w, hw⟩ := PA.Walk.prefix_m hPA tail (show le_l (ℳ := M) r n from ⟨l, PA.add_comm_m (PA.qf_models_m hPA) r l⟩)
    exact hr w hz.1 hw

private theorem reachable_m (hA : Theory.Models 𝒩 theory_m) (T : Z2.set_l 𝒩)
    (hr : Inf_d T (root_l 𝒩)) (n : D) :
    ∃ y, PA.Walk.walk_l (ℳ := M) (Choose_d T) (root_l 𝒩) n y ∧ Inf_d T y := by
  let φ : OpenFormula τ [N, S] :=
    .existsE N (.conj (walk_m (choose_m (.there .here)) root_m (.fvar .here) (.bvar .here))
      (infinite_m (.there .here) (.bvar .here)))
  let η : Env 𝒩 [] [S] := Env.empty.pushFree T
  have hφ (k : D) : φ.satisfies (η.pushFree k) ↔
      ∃ y, PA.Walk.walk_l (ℳ := M) (Choose_d T) (root_l 𝒩) k y ∧ Inf_d T y := by
    simp only [φ, Formula.satisfies, choose_walk_sat_m, infinite_sat_m]
    rfl
  have hPA := reduct_models_m hA
  apply arith_induct_m hA φ (by rfl) η _ hφ ?_ ?_ n
  · exact ⟨root_l 𝒩, PA.History.zero_m _ _ hPA rfl, hr⟩
  · rintro i ⟨a, hw, ha⟩
    by_cases hl : Inf_d T (left_l a)
    · exact ⟨_, PA.History.step_m _ _ hPA hw (show Choose_d T i a (left_l a) from
        ⟨hl.1, Or.inl ⟨hl, rfl⟩⟩), hl⟩
    · have hd := (unbounded_child_m hPA ha).resolve_left hl
      exact ⟨_, PA.History.step_m _ _ hPA hw (show Choose_d T i a (right_l a) from
        ⟨hd.1, Or.inr ⟨hl, rfl⟩⟩), hd⟩

private theorem unique_node_m (hPA : Theory.Models M PA₀) {T : Z2.set_l 𝒩} {x n a b : D}
    (ha : PA.Walk.walk_l (ℳ := M) (Choose_d T) x n a)
    (hb : PA.Walk.walk_l (ℳ := M) (Choose_d T) x n b) : a = b := by
  apply PA.History.unique_m hPA (fun _ _ _ h k => h.trans k.symm) _ ha hb
  intro _ i v d e hd he
  by_cases h : Inf_d T (left_l v) <;> simp [Choose_d, h] at hd he <;> exact hd.2.trans he.2.symm

/-- 方向位组成模型集域中的一个集合，且其所有内部长度的前缀均落在树中。 -/
theorem path_exists_m (hA : Theory.Models 𝒩 theory_m) (T : Z2.set_l 𝒩)
    (hr : Inf_d T (root_l 𝒩)) : ∃ B : Z2.set_l 𝒩, Path_d T B := by
  let χ : OpenFormula τ [N, S] :=
    .existsE N (.conj (walk_m (choose_m (.there .here)) root_m (.fvar .here) (.bvar .here))
      (.neg (infinite_m (.there .here) (left_m (.bvar .here)))))
  let η : Env 𝒩 [] [S] := Env.empty.pushFree T
  have hχ (i : D) : χ.satisfies (η.pushFree i) ↔
      ∃ a, PA.Walk.walk_l (ℳ := M) (Choose_d T) (root_l 𝒩) i a ∧ ¬ Inf_d T (left_l a) := by
    simp only [χ, Formula.satisfies, choose_walk_sat_m, infinite_sat_m]
    rfl
  obtain ⟨B, hB⟩ := collect_m hA χ (by rfl) η
  have hPA := reduct_models_m hA
  have bit {i a : D} (ha : PA.Walk.walk_l (ℳ := M) (Choose_d T) (root_l 𝒩) i a) :
      Z2.mem_l i B ↔ ¬ Inf_d T (left_l a) := by
    rw [hB i, hχ]
    constructor
    · rintro ⟨v, hv, hl⟩
      rwa [unique_node_m hPA hv ha] at hl
    · exact fun hl => ⟨a, ha, hl⟩
  refine ⟨B, hr.1, fun n => ?_⟩
  obtain_dep ⟨y, ⟨b, c, h₀, hy, hs⟩, _⟩ := reachable_m hA T hr n
  refine_pack ⟨y, b, c, h₀, hy, ?_⟩
  intro i hi
  obtain_dep ⟨a, d, ha, hd, h⟩ := hs i hi
  have hp : PA.Walk.walk_l (ℳ := M) (Choose_d T) (root_l 𝒩) i a :=
    ⟨b, c, h₀, ha, fun j hj => hs j (PA.lt_trans_m (PA.qf_models_m hPA) hj hi)⟩
  refine_pack ⟨a, d, ha, hd, h.1, ?_⟩
  rcases h.2 with ⟨hl, e⟩ | ⟨hl, e⟩
  · exact Or.inl ⟨fun hb => (bit hp).mp hb hl, e⟩
  · exact Or.inr ⟨(bit hp).mpr hl, e⟩

theorem wkl_models_m (hA : Theory.Models 𝒩 theory_m) : wkl_m.TrueIn 𝒩 :=
  wkl_iff_m.mpr (path_exists_m hA)

/-- 双排序 Hilbert 核中由 ACA₀ 推导的闭句。 -/
theorem wkl_derives_m : Derives theory_m [] wkl_m :=
  FirstOrder.Completeness.strong_completeness (Automation.SyntaxNatCoding.schedule Z2.Completeness.coding_m)
    (fun _ h => wkl_models_m h)

end YesMetaZFC.Model.Arithmetic.ACA0.Tree
