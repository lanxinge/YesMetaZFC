import YesMetaZFC.Model.Forcing.Applications.Laver.Names
import YesMetaZFC.Model.Forcing.Applications.Laver.Fusion

/-! # 从可数近似到函数谱的上界

把一个可能有不可数多个取值的坐标拆成函数图上的二值查询。
用全定义性从稠密的取值见证恢复一个实际的旧值。
-/

namespace YesMetaZFC.Model.Forcing.Laver
open Tree
universe v w
variable {I : Ideal} {D : Type v} {Y : Type w}

/-- 地面每个可数序列都有严格上界。适用于任意不可数共尾度的序数。 -/
def Bounded_l (lt : D → D → Prop) : Prop :=
  ∀ g : Nat → D, ∃ d, ∀ n, lt (g n) d

private theorem bounded_graph_l {lt : D → D → Prop} (h : Bounded_l lt) (d : D)
    {J : D × Y → Prop} (a : Small J) : ∃ e, ∀ z, J z → lt z.1 e := by
  obtain ⟨f, u⟩ := a
  obtain ⟨e, b⟩ := h (fun n => ((f n).map Prod.fst).getD d)
  refine ⟨e, ?_⟩
  intro z m
  obtain ⟨n, t⟩ := u z m
  have l := b n
  rw [t] at l
  exact l

/-- 任意输出域的名字。若每个真初始段被迫是旧函数，整个函数亦然。 -/
theoremₛ old_of_segments_l {lt : D → D → Prop} (h : Bounded_l lt)
    {a : (order_l I).Matrix_l D Y} {p : Tree I} (f : (order_l I).Function_l a p)
    (seg : ∀ d, ((order_l I).old_l a (fun i => lt i d)).mem p) :
    ((order_l I).old_l a (fun _ => True)).mem p := by
  let U : Queries I (D × Y) := fun z => a z.1 z.2
  apply ((order_l I).old_iff_l _ _ _).mpr
  intro q l
  by_cases empty : Nonempty D
  · obtain ⟨d⟩ := empty
    have batches (J : D × Y → Prop) (s : Small J) :
        (order_l I).Dense_below_l (fun R => R.Dec U J) p := by
      obtain ⟨e, b⟩ := bounded_graph_l h d s
      intro T t
      obtain ⟨S, r, m⟩ := ((order_l I).old_iff_l _ _ _).mp (seg e) T t
      refine ⟨S, r, ?_⟩
      rintro ⟨i, y⟩ v R u
      obtain ⟨z, mz⟩ := m i (b _ v)
      refine ⟨?_, fun g => (a i y).lower u g⟩
      intro g
      have eq := f.2 R (u.trans (Sub.trans r t)) i y z g ((a i z).lower u mz)
      exact eq.symm ▸ mz
    obtain ⟨T, t, det⟩ := approximation_l p U batches q l
    refine ⟨T, t, ?_⟩
    intro i _
    obtain ⟨S, r, y, m⟩ := f.1 i T (Sub.trans t l)
    exact ⟨y, (det (i, y) trivial S r).mp m⟩
  · exact ⟨q, .refl _, fun i _ => False.elim (empty ⟨i⟩)⟩

theoremₛ no_fresh_l (I : Ideal) {lt : D → D → Prop} (h : Bounded_l lt) (Y : Type w) :
    ¬ (order_l I).AddsFresh_l lt Y := by
  rintro ⟨a, p, f, v⟩
  obtain ⟨seg, n⟩ := ((order_l I).fresh_iff_l a lt p).mp v
  have m := old_of_segments_l h f seg
  obtain ⟨q, l, g⟩ := ((order_l I).old_iff_l _ _ _).mp m p (.refl _)
  exact n q l g

end YesMetaZFC.Model.Forcing.Laver
