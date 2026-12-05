import YesMetaZFC.Model.Zermelo.Tree

/-! # 集合树的高度与累积层

用树本身呈现其秩。比较两个秩只需把左树每个分支的高度控制在右树的某个
分支之下；不需要给这些分支同时挑选上界。记号 ≼、≺ 始终比较高度。
-/
namespace YesMetaZFC.Model.RankModel
open Zermelo
universe u

abbrev EM := ∀ p : Prop, p ∨ ¬p

theorem em_dn (em : EM) {p : Prop} (h : ¬¬p) : p := (em p).resolve_right h

def rk_le : V.{u} → V.{u} → Prop
  | .sup _ f, b => ∀ i, ∃ j, rk_le (f i) (b.elem j)

def rk_lt (a b : V.{u}) : Prop := ∃ j, rk_le a (b.elem j)

scoped infix:50 " ≼ " => rk_le
scoped infix:50 " ≺ " => rk_lt

theorem rk_le_iff {a b : V.{u}} : a ≼ b ↔ ∀ i, a.elem i ≺ b := by cases a; rfl

theorem rk_refl (a : V.{u}) : a ≼ a := by
  induction a with | sup _ f ih => exact fun i => ⟨i, ih i⟩

theorem rk_trans {a b c : V.{u}} (h : a ≼ b) (k : b ≼ c) : a ≼ c := by
  induction a generalizing b c with
  | sup _ f ih =>
    intro i
    obtain ⟨j, hj⟩ := h i
    obtain ⟨l, hl⟩ := rk_le_iff.mp k j
    exact ⟨l, ih i hj hl⟩

theorem rk_le_lt {a b c : V.{u}} (h : a ≼ b) (k : b ≺ c) : a ≺ c :=
  let ⟨j, hj⟩ := k; ⟨j, rk_trans h hj⟩

theorem rk_lt_le {a b c : V.{u}} (h : a ≺ b) (k : b ≼ c) : a ≺ c :=
  let ⟨j, hj⟩ := h; rk_le_lt hj (rk_le_iff.mp k j)

theorem rk_child (a : V.{u}) (i : a.idx) : a.elem i ≺ a := ⟨i, rk_refl _⟩

theorem rk_acc (a : V.{u}) : Acc rk_lt a := by
  suffices ∀ b, b ≼ a → Acc rk_lt b from this a (rk_refl a)
  induction a with
  | sup _ f ih =>
    intro b hb
    refine ⟨b, fun c hc => ?_⟩
    obtain ⟨i, hi⟩ := rk_lt_le hc hb
    exact ih i c hi

theorem rk_irrefl (a : V.{u}) : ¬ a ≺ a := by
  induction a using (show WellFounded rk_lt from ⟨rk_acc⟩).induction with
  | h a ih => exact fun k => ih a k k

theorem rk_not_le (em : EM) {a b : V.{u}} (h : ¬ a ≼ b) : b ≺ a := by
  induction a generalizing b with
  | sup _ f ih =>
    apply em_dn em
    intro hn
    apply h
    intro i
    apply em_dn em
    intro hi
    apply hn
    exact ⟨i, rk_le_iff.mpr fun j => ih i (fun k => hi ⟨j, k⟩)⟩

theorem rk_not_lt (em : EM) {a b : V.{u}} (h : ¬ a ≺ b) : b ≼ a :=
  em_dn em (fun hn => h (rk_not_le em hn))

theorem rk_child_le (a : V.{u}) : ∀ i, a.elem i ≼ a := by
  induction a with
  | sup _ f ih => exact fun i => rk_le_iff.mpr fun j => ⟨i, ih i j⟩

theorem rk_weaken {a b : V.{u}} (h : a ≺ b) : a ≼ b :=
  let ⟨i, hi⟩ := h; rk_trans hi (rk_child_le b i)

theorem rk_equiv (em : EM) {a b : V.{u}} (h : V.eq a b) : a ≼ b := by
  induction a generalizing b with
  | sup _ f ih =>
    cases b with
    | sup _ g =>
      intro i
      obtain ⟨j, hj⟩ := em_dn em (h.1 i)
      exact ⟨j, ih i hj⟩

theorem rk_mem (em : EM) {x a : V.{u}} (h : x ∈ a) : x ≺ a := by
  obtain ⟨i, hi⟩ := em_dn em h
  exact ⟨i, rk_equiv em hi⟩

/-- 任意有见证的性质都有秩最小的见证。这里只在命题内消去存在。 -/
def rk_min (P : V.{u} → Prop) (a : V.{u}) := P a ∧ ∀ b, P b → a ≼ b

theorem rk_min_exists (em : EM) {P : V.{u} → Prop} (h : ∃ a, P a) : ∃ a, rk_min P a := by
  obtain ⟨a, ha⟩ := h
  induction a using (show WellFounded rk_lt from ⟨rk_acc⟩).induction with
  | h a ih =>
    rcases em (∃ b, b ≺ a ∧ P b) with ⟨b, hb, hp⟩ | hn
    · exact ih b hb hp
    · exact ⟨a, ha, fun b hp => rk_not_lt em fun hb => hn ⟨b, hb, hp⟩⟩

/-- 每个分支取前一层的幂集，再合并。叶节点给出空层。 -/
def rk_level : V.{u} → V.{u}
  | .sup ι f => V.union (.sup ι fun i => V.power (rk_level (f i)))

theorem rk_level_mem (em : EM) (a x : V.{u}) : x ∈ rk_level a ↔ x ≺ a := by
  induction a generalizing x with
  | sup ι f ih =>
    let s := V.sup ι (fun i => V.power (rk_level (f i)))
    constructor
    · intro hx
      obtain ⟨z, hz, h⟩ := em_dn em ((V.union_mem s x).mp hx)
      obtain ⟨i, e⟩ := em_dn em hz
      have hs := (V.power_mem _ _).mp ((V.mem_right e).mp h)
      exact ⟨i, rk_le_iff.mpr fun j => (ih i _).mp (hs _ (V.elem_mem x j))⟩
    · rintro ⟨i, hi⟩
      apply (V.union_mem s x).mpr
      refine nn_in ⟨s.elem i, V.elem_mem s i, (V.power_mem _ _).mpr ?_⟩
      intro y hy
      exact (ih i y).mpr (rk_lt_le (rk_mem em hy) hi)

theorem rk_level_le (em : EM) (a : V.{u}) : rk_level a ≼ a :=
  rk_le_iff.mpr fun i => (rk_level_mem em a _).mp (V.elem_mem _ i)

end YesMetaZFC.Model.RankModel
