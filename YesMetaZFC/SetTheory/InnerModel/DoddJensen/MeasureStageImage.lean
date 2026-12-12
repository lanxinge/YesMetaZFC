import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSuccessorImage

/-! # 单测度层的传递绝对性

测度的判定和正规性只考察源载体已有的集合与函数。用这些真实集合界定
全部量词之后，阶段的测度条件可沿同一传递嵌入向外保持并向内反射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (k : M.Models KP) in
private set_predicate Dj_stage_local_d / dj_stage_local_m (D X U) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(D) ∧ D ∈ X ∧ base_sat_l(D, U) ∧
    (∀ A ∈ U, ∃ x ∈ A, ⊤) ∧
    (∀ A ∈ U, ∀ B ∈ X, B ⊆ D → A ⊆ B → B ∈ U) ∧
    (∀ A ∈ X, ∀ B ∈ X, A ⊆ D → (∀ x ∈ B, x ∈ D ∧ x ∉ A) →
      (∀ x ∈ D, x ∉ A → x ∈ B) → A ∈ U ∨ B ∈ U) ∧
    (∀ A ∈ U, ∀ f ∈ X, Fn0_d(D, X, f) →
      (∀ i ∈ A, ∀ y ∈ X, rd_entry0_sat_l(i, y, f) → y ∈ i) →
      ∃ y ∈ D, ∃ V ∈ U, ∀ i ∈ V, rd_entry0_sat_l(i, y, f)) ∧
    (∀ x ∈ D, ∃ A ∈ U, ∀ i ∈ A, x ∈ i)⟫

private theorem dj_stage_local_delta_l {n} (D X U : Term n) : (dj_stage_local_m D X U).IsDelta0 := by
  refine .conj (KP.ord0_delta_l _) (.conj (.mem ..) (.conj ?_ (.conj ?_ (.conj ?_ (.conj ?_ (.conj ?_ ?_))))))
  · exact .conj (.forallMem _ (.atom ..)) (.conj (.mem ..)
      (.forallMem _ (.forallMem _ (.existsMem _ (.conj (.atom ..) (.atom ..))))))
  · exact .forallMem _ (.existsMem _ .truth)
  · exact .forallMem _ (.forallMem _ (.imp (.atom ..) (.imp (.atom ..) (.mem ..))))
  · exact .forallMem _ (.forallMem _ (.imp (.atom ..) (.imp (.forallMem _ (.conj (.mem ..) (.neg (.mem ..))))
      (.imp (.forallMem _ (.imp (.neg (.mem ..)) (.mem ..))) (.disj (.mem ..) (.mem ..))))))
  · exact .forallMem _ (.forallMem _ (.imp (fn0_delta_l ..)
      (.imp (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))
        (.existsMem _ (.existsMem _ (.forallMem _ (rd_entry0_delta_l ..)))))))
  · exact .forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))

private theorem dj_stage_local_iff_l {D X U : M.Domain} (level : Ra_level_d U X) :
    Dj_stage_local_d D X U ↔ Dj_stage_d D X U := by
  constructor
  · rintro ⟨oD, hD, base, proper, up, dec, normal, tails⟩
    refine ⟨level, oD, hD, ⟨base, fun A hA => (proper A hA).imp fun _ h => h.1,
      fun A B hA => up A hA B, ?_⟩, ?_, tails⟩
    · exact fun A B aX sub bX diff => dec A aX B bX sub (fun x => (diff x).mp) (fun x hx hn => (diff x).mpr ⟨hx, hn⟩)
    · intro A f hA hf hfn h
      obtain_dep ⟨y, hy, V, hV, c⟩ := normal A hA f hf hfn (fun i hi y _ iy => h i y hi iy)
      exact ⟨y, V, hy, hV, c⟩
  · intro h
    refine ⟨h.ordinal, h.index, h.ultra.base, fun A hA => (h.ultra.proper A hA).imp fun _ hx => ⟨hx, trivial⟩,
      fun A hA B => h.ultra.upward A B hA, ?_, ?_, h.tails⟩
    · exact fun A aX B bX sub lo hi => h.ultra.decides A B aX sub bX (fun x => ⟨lo x, fun hx => hi x hx.1 hx.2⟩)
    · intro A hA f hf hfn g
      obtain_dep ⟨y, V, hy, hV, c⟩ := h.normal A f hA hf hfn (fun i y hi iy => g i hi y (hfn.bound_l iy).2 iy)
      exact ⟨y, hy, V, hV, c⟩

theorem dj_stage_image_iff_l (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {a D X U : M.Domain} (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) :
    Dj_stage_d D X U ↔ Dj_stage_d (e D) (e X) (e U) := by
  let ρ : Env M 3 := ⟨fun i => [D, X, U].get i, fun _ => X⟩
  have s : Dj_stage_local_d D X U ↔ Dj_stage_local_d (e D) (e X) (e U) :=
    (dj_stage_local_sat_l k ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e ei full (dj_stage_local_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
        (dj_stage_local_sat_l l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
  exact (dj_stage_local_iff_l ⟨a, oa, hX⟩).symm.trans (s.trans
    (dj_stage_local_iff_l ⟨e a, (KP.kp_ord_image_l k l e ei full).mp oa, hX.image_l e ei full⟩))

end YesMetaZFC.SetTheory.InnerModel
