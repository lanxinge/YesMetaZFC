import YesMetaZFC.Model.SetTheory.Supertasks.GammaKeep

/-! # 固定可数个参照测试的完整分类

取一个逐个覆盖族，要求它在参照方向上能同时覆盖哪些子集。
实现指定向下闭族的最小代价是逐个覆盖数与该族共尾数的最大值。
构造还保留该族所允许的一切有限重数。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
open Urn Masks Energy Classical
universe u v

defₛ support_l (X : Bits) : Bits := fun j => Zero_l X (positive_l j)
defₛ Below_l {J : Type v} (B : J → Bits) (A : Bits) :=
  ∃ j, ∀ k, A k → B j k
defₛ Spectrum_l {I : Type u} (F : I → Bits) : Bits → Prop :=
  Below_l (fun i => support_l (F i))
defₛ Fits_l (P : Bits → Prop) (m : Nat) :=
  ∀ f : Plan, P (fun j => ∃ i, i < m ∧ f i = j)
defₛ Optimal_l {I : Type u} (G : I → Bits) :=
  ∀ m, BatchSize_l G m ↔ Fits_l (Spectrum_l G) m

variable {I : Type u} {J : Type v} {F : I → Bits} {B : J → Bits}

defₛ reduced_l (F : I → Bits) (B : J → Bits) (u : I × J × Nat) :=
  modify_l (F u.1) (B u.2.1) (u.2.2+16)

theoremₛ support_l.inter_l (F : I → Bits) (B : J → Bits) (i : I) (j : J) (d k : Nat) :
    support_l (reduced_l F B (i,j,d)) k ↔ B j k ∧ support_l (F i) k :=
  intersection_l _ _ (p := d+16) (by omega) _

theoremₛ spectrum_l (h : CoversLists_l F) (B : J → Bits) :
    Spectrum_l (reduced_l F B) = Below_l B := by
  funext A
  apply propext
  constructor
  · rintro ⟨⟨i,j,d⟩,v⟩
    exact ⟨j,fun k a => ((support_l.inter_l _ _ _ _ _ _).mp (v k a)).1⟩
  · rintro ⟨j,v⟩
    obtain ⟨i,g⟩ := h positive_l
    exact ⟨(i,j,0),fun k a => (support_l.inter_l _ _ _ _ _ _).mpr ⟨v k a,g k⟩⟩

theoremₛ fits_l {m : Nat} (h : BatchSize_l F m) : Fits_l (Spectrum_l F) m := by
  intro f
  obtain ⟨i,u⟩ := h (fun j => positive_l (f j))
  refine ⟨i,?_⟩
  rintro _ ⟨j,l,rfl⟩
  exact u j l

theoremₛ reduced_optimal_l (h : CoversLists_l F) (B : J → Bits) :
    Optimal_l (reduced_l F B) := by
  intro m
  refine ⟨fits_l,fun fits Y => ?_⟩
  obtain ⟨i,g⟩ := h Y
  obtain ⟨f,v⟩ := Classical.axiomOfChoice fun k => one_needed_l (g k)
  obtain ⟨a,w⟩ := Classical.axiomOfChoice v
  obtain ⟨d,cap⟩ := finite_bound_l a m
  rw [spectrum_l h] at fits
  obtain ⟨j,incl⟩ := fits f
  refine ⟨(i,j,d),fun k l => ?_⟩
  have large := cap k l
  exact w k (B j) (incl _ ⟨k,l,rfl⟩) (d+16) (by omega) (by omega)

theoremₛ reindex_l {q : J → I} (onto : Function.Surjective q) (F : I → Bits) :
    Spectrum_l (F ∘ q) = Spectrum_l F ∧ (∀ m, BatchSize_l (F ∘ q) m ↔ BatchSize_l F m) := by
  constructor
  · funext A
    apply propext
    constructor
    · rintro ⟨i,e⟩
      exact ⟨q i,e⟩
    · rintro ⟨i,e⟩
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j,e⟩
  intro m
  constructor
  · intro h Y
    obtain ⟨j,e⟩ := h Y
    exact ⟨q j,e⟩
  · intro h Y
    obtain ⟨i,e⟩ := h Y
    obtain ⟨j,rfl⟩ := onto i
    exact ⟨j,e⟩

theoremₛ one_l (X : I → Bits) : BatchSize_l X 1 ↔ CoversZero_l X := by
  constructor
  · intro h Y
    obtain ⟨i,g⟩ := h (fun _ => Y)
    exact ⟨i,g 0 (Nat.zero_lt_succ _)⟩
  · intro h Y
    obtain ⟨i,g⟩ := h (Y 0)
    exact ⟨i,fun j v => by rw [show j = 0 by omega]; exact g⟩

/-- 任意向下闭族的基数代价，使用给定指标集以避免另加集合论公理。
条件 P = Below_l B 同时断言 P 向下闭且有该大小的共尾生成族。 -/
theoremₛ classification_l (P : Bits → Prop) (q : I → I × I) (pair : Function.Surjective q)
    (r : I → I × Nat) (seq : Function.Surjective r) :
    (∃ G : I → Bits, CoversZero_l G ∧ Spectrum_l G = P ∧ Optimal_l G) ↔
      (∃ F : I → Bits, CoversZero_l F) ∧
      (∃ B : I → Bits, Below_l B = P) ∧ Fits_l P 1 := by
  constructor
  · rintro ⟨G,u,e,_⟩
    exact ⟨⟨G,u⟩,⟨fun i => support_l (G i),e⟩,e ▸ fits_l ((one_l G).mpr u)⟩
  rintro ⟨v,⟨B,rfl⟩,singles⟩
  have list : ∃ F : I → Bits, CoversLists_l F :=
    (list_endpoint_l (a := 1) (b := 4) (by decide) q pair r seq).mpr
      ((dual_endpoint_l (by decide) q pair r seq).mp v)
  obtain ⟨F,h⟩ := list
  let u i := ((q i).1,r (q i).2)
  have onto : Function.Surjective u := by
    rintro ⟨i,j,d⟩
    obtain ⟨s,e⟩ := seq (j,d)
    obtain ⟨k,l⟩ := pair (i,s)
    exact ⟨k,by simp [u,l,e]⟩
  let G := reduced_l F B ∘ u
  obtain ⟨e,a⟩ := reindex_l onto (reduced_l F B)
  have eq : Spectrum_l G = Below_l B := e.trans (spectrum_l h B)
  have best : Optimal_l G := fun m => (a m).trans
    ((reduced_optimal_l h B m).trans (by rw [← e]))
  exact ⟨G,(one_l G).mp ((best 1).mpr (eq.symm ▸ singles)),eq,best⟩

end YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
