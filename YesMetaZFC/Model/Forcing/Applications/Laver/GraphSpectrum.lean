import YesMetaZFC.Model.Forcing.Applications.Laver.Graph
import YesMetaZFC.Model.Forcing.Applications.Laver.Density

/-! # 以真实布尔值小图名称陈述问题 7.18

给定义域和值域各一个严格良序，按字典序给坐标对编号。
编号即该对在良序中对应的初始段序数。无可数性限制。
-/

namespace YesMetaZFC.Model.Forcing.Laver
open Boolean SmallGraph Tree
universe u v w
variable {P : Type u} {D : Type v} {Y : Type w}
variable {lt : D → D → Prop} {r : Y → Y → Prop}

def tag_l (d : Ordinal_l lt) (y : Ordinal_l r) (z : D × Y) : WF_graph.{max v w} where
  Domain := D × Y
  nonempty := ⟨z⟩
  mem := Prod.Lex lt r
  root := z
  wf := (Prod.lex ⟨lt, d.wf⟩ ⟨r, y.wf⟩).wf

theoremₛ tag_inj_l (d : Ordinal_l lt) (y : Ordinal_l r) :
    Function.Injective (fun z => SG_set.mk (tag_l d y z)) := by
  have ir (x : SG_set.{max v w}) : ¬ x ∈ x := by
    induction x using SG_set.mem_wf.induction with
    | h x ih => exact fun e => ih x e e
  have diff {i j} (l : Prod.Lex lt r i j) :
      SG_set.mk (tag_l d y i) ≠ SG_set.mk (tag_l d y j) := by
    intro e
    have h : SG_set.mk (tag_l d y i) ∈ SG_set.mk (tag_l d y j) :=
      (SG_set.mem_mk _ _).mpr ⟨i, l, rfl⟩
    rw [e] at h
    exact ir _ h
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases d.cmp i j with l | e | g
  · exact False.elim (diff (.left a b l) h)
  · subst j
    rcases y.cmp a b with l | e | g
    · exact False.elim (diff (.right i l) h)
    · rw [e]
    · exact False.elim (diff (.right i g) h.symm)
  · exact False.elim (diff (.left b a g) h.symm)

/-- 只量化单幅带权良基图。其根的子名称必须是坐标标号，
函数性与新鲜性之合取的布尔值必须非零。 -/
def GraphFresh_l (R : PO_pre P) (d : Ordinal_l lt) (y : Ordinal_l r) : Prop :=
  ∃ G : BV_graph.{max v w, u} R.RO_l, R.Supported_l (tag_l d y) G ∧
    R.fn_fresh_l (R.read_matrix_l (tag_l d y) G) lt ≠ R.ro_algebra_l.bot

theoremₛ graph_iff_l (R : PO_pre P) (d : Ordinal_l lt) (y : Ordinal_l r) :
    GraphFresh_l R d y ↔ R.AddsFresh_l lt Y := by
  constructor
  · rintro ⟨G, _, nz⟩
    exact ⟨_, (R.fn_fresh_pos_l _ lt).mp nz⟩
  · rintro ⟨a, p, f, h⟩
    obtain ⟨G, s, e⟩ := R.matrix_graph_l _ (tag_inj_l d y) a
    refine ⟨G, s, ?_⟩
    rw [e]
    exact (R.fn_fresh_pos_l _ _).mpr ⟨p, f, h⟩

/-- 在指定的值域宇宙中，允许任意序数值域。 -/
def InSpectrum_l (R : PO_pre P) (d : Regular_l lt) : Prop :=
  ∃ (Y : Type w) (r : Y → Y → Prop) (y : Ordinal_l r), GraphFresh_l R d.toOrdinal_l y

private theorem lift_nat_l : Ordinal_l (fun i j : ULift.{w} Nat => i.down < j.down) where
  wf := InvImage.wf ULift.down Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  irrefl _ := Nat.lt_irrefl _
  cmp := by
    rintro ⟨i⟩ ⟨j⟩
    exact (Nat.lt_trichotomy i j).imp_right fun h => h.imp_left (congrArg ULift.up)

/-- 一般理想的谱定理，左侧见证是一幅真实布尔名称图。 -/
theoremₛ graph_spectrum_l (I : Ideal) (d : Regular_l lt) :
    InSpectrum_l.{0, v, w} (order_l I) d ↔ Omega_l lt := by
  constructor
  · rintro ⟨Y, r, y, h⟩
    exact (spectrum_l I d).mp ⟨Y, (graph_iff_l _ _ _).mp h⟩
  · intro h
    exact ⟨ULift.{w} Nat, _, lift_nat_l, (graph_iff_l _ _ _).mpr (h.fresh_l I)⟩

/-- 密度零理想的谱即 {ω}。 -/
theoremₛ question_7_18_l (d : Regular_l lt) :
    InSpectrum_l.{0, v, w} (order_l density_l) d ↔ Omega_l lt :=
  graph_spectrum_l density_l d

end YesMetaZFC.Model.Forcing.Laver
