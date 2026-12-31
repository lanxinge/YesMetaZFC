import YesMetaZFC.Model.Forcing.Applications.Laver.Names
import YesMetaZFC.Model.Forcing.External.Valuation
import YesMetaZFC.Model.Boolean.Maximum

/-! # 将布尔矩阵实现为一幅带权良基图

给定互异的地面标号，把每个标号的规范名称接到新根，权重为矩阵项。
在同一个布尔代数中计算隶属值，逐项恢复原矩阵，不需要任何泛型滤子。
-/

namespace YesMetaZFC.Model.Forcing
open Boolean Boolean.BV_graph SmallGraph
universe u v w

section Labels
variable {B : Type u} (A : CB_alg B)

/-- 两个规范名称的等同值非零，便足以给出旧图根的双模拟。 -/
theoremₛ check_reflect_l (G H : WF_graph.{v})
    (h : bv_eq A (check_graph_l A.toBA_alg G) (check_graph_l A.toBA_alg H) ≠ A.bot) :
    SG_set.mk G = SG_set.mk H := by
  let g := check_graph_l A.toBA_alg G
  let j := check_graph_l A.toBA_alg H
  let E (a : G.Domain) (b : H.Domain) := bv_eq A (g.at_node a) (j.at_node b) ≠ A.bot
  have find (K L : BV_graph.{v, u} B) (n : bv_mem A K L ≠ A.bot) :
      ∃ d : L.Child L.root, bv_eq A K (L.at_node d) ≠ A.bot := by
    apply Classical.byContradiction
    intro bad
    apply n
    apply A.le_antisymm _ (A.bot_le _)
    apply (A.iSup_le_iff _ _).mpr
    intro d
    have e : bv_eq A K (L.at_node d) = A.bot :=
      Classical.byContradiction fun ne => bad ⟨d, ne⟩
    exact A.le_trans (A.meet_le_right _ _) (e ▸ A.le_refl _)
  apply SG_set.mk_eq.mpr
  refine ⟨E, ?_, h⟩
  intro a b m
  let c := bv_eq A (g.at_node a) (j.at_node b)
  have k := (le_eq_iff A (g.at_node a) (j.at_node b) c).mp (A.le_refl _)
  have nz (x : B) (l : A.le (A.meet c A.top) x) : x ≠ A.bot := by
    intro e
    rw [e, A.meet_top] at l
    exact m (A.le_antisymm l (A.bot_le _))
  constructor
  · intro t u
    obtain ⟨d, v⟩ := find _ _ (nz _ (k.1 ⟨t, u⟩))
    exact ⟨d.val, d.property, v⟩
  · intro t u
    obtain ⟨d, v⟩ := find _ _ (nz _ (k.2 ⟨t, u⟩))
    exact ⟨d.val, d.property, fun e => v ((eq_symm A _ _).trans e)⟩

/-- 赋予互异地面标号指定权重。 -/
theoremₛ check_sum_l {X : Type v} (tag : X → WF_graph.{v})
    (inj : Function.Injective (fun x => SG_set.mk (tag x))) (w : X → B) (x : X) :
    bv_mem A (check_graph_l A.toBA_alg (tag x))
      (root_sum A.toSup_order (fun y => check_graph_l A.toBA_alg (tag y)) w) = w x := by
  rw [sum_mem]
  apply A.le_antisymm
  · apply (A.iSup_le_iff _ _).mpr
    intro y
    by_cases e : x = y
    · subst y
      exact A.meet_le_left _ _
    · have zero : bv_eq A (check_graph_l A.toBA_alg (tag x))
          (check_graph_l A.toBA_alg (tag y)) = A.bot :=
        Classical.byContradiction fun n => e (inj (check_reflect_l A _ _ n))
      rw [zero, A.meet_bot]
      exact A.bot_le _
  · apply A.le_trans _ (A.le_iSup _ x)
    rw [eq_refl, A.meet_top]
    exact A.le_refl _

end Labels

namespace PO_pre
variable {P : Type u} (R : PO_pre P) {D : Type v} {Y : Type w}
variable (tag : D × Y → WF_graph.{max v w})

/-- 图根上的每个子名称都来自某个地面标号，不夹带额外成员。 -/
def Supported_l (G : BV_graph.{max v w, u} R.RO_l) : Prop :=
  ∀ t : G.Child G.root, ∃ a, bv_eq R.ro_algebra_l
    (check_graph_l R.ro_algebra_l.toBA_alg (tag a)) (G.at_node t) = R.ro_algebra_l.top

noncomputable def read_matrix_l (G : BV_graph.{max v w, u} R.RO_l) : R.Matrix_l D Y :=
  fun i y => bv_mem R.ro_algebra_l
    (check_graph_l R.ro_algebra_l.toBA_alg (tag (i, y))) G

/-- 对所有矩阵给出真实名称的存在性和完整读回。 -/
theoremₛ matrix_graph_l (inj : Function.Injective (fun x => SG_set.mk (tag x)))
    (a : R.Matrix_l D Y) :
    ∃ G, R.Supported_l tag G ∧ R.read_matrix_l tag G = a := by
  let A := R.ro_algebra_l
  let F := fun x => check_graph_l A.toBA_alg (tag x)
  let w := fun x : D × Y => a x.1 x.2
  refine ⟨root_sum A.toSup_order F w, ?_, ?_⟩
  · rintro ⟨t, m⟩
    change SG_graph.Sum_edge (fun x => (F x).toSG_graph) t none at m
    cases m with
    | root x => exact ⟨x, sum_at_eq A F w x (F x).root⟩
  · exact funext fun i => funext fun y => check_sum_l A tag inj w (i, y)

end PO_pre
end YesMetaZFC.Model.Forcing
