import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryMeasureTrace

/-! # 可迭代单测度 Jensen 层的比较

先取有共同临界点共尾的同步极限，两个测度在共有的临界点子集上作出
同样判断。随后把两个阶段写为同一谓词下的 Jensen 层，比较其高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_iterate_d / dj_iterate_m (D X U i a Y W) in M using k, k.1 :=
  ⟪∃ α L Q G K V c R, KP.succ0_sat_l(α, i) ∧ Dj_history0_d(D, X, U, α, L, Q, G, K, V) ∧
    Dj_at_d(Q, K, V, i, a, Y, W, c, R)⟫

variable (k : M.Models KP) in
set_predicate Dj_initial_d / dj_initial_m (X U Y W) in M using k, k.1 :=
  ⟪∃ a b, KP.ord0_sat_l(a) ∧ KP.ord0_sat_l(b) ∧ a ⊆ b ∧
    Ja_value_d(W, a, X) ∧ Ja_value_d(W, b, Y) ∧ Ra_cut_d(W, X, U)⟫

private theorem dj_level_compare_l (Z : M.Models ZF) {X U Y V : M.Domain}
    (hx : Ra_level_d U X) (hy : Ra_level_d V Y) (ux : M.MemberSubset U X) (vy : M.MemberSubset V Y)
    (agree : ∀ t, M.mem t X → M.mem t Y → (M.mem t U ↔ M.mem t V)) :
    Dj_initial_d X U Y V ∨ Dj_initial_d Y V X U := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, oa, ha⟩ := hx
  obtain_dep ⟨b, ob, hb⟩ := hy
  obtain_dep ⟨P, hp⟩ := KP.exists_unionOfTwo k U V
  have xP := ja_value_congr_l K oa ha fun t ht =>
    ⟨fun hu => (hp t).mpr (.inl hu), fun hP =>
      ((hp t).mp hP).elim id (fun hv => (agree t ht (vy t hv)).mpr hv)⟩
  have yP := ja_value_congr_l K ob hb fun t ht =>
    ⟨fun hv => (hp t).mpr (.inr hv), fun hP =>
      ((hp t).mp hP).elim (fun hu => (agree t (ux t hu) ht).mp hu) id⟩
  have incl {a b X U Y V : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (le : M.MemberSubset a b)
      (hX : Ja_value_d U a X) (hY : Ja_value_d V b Y) (xP : Ja_value_d P a X) (yP : Ja_value_d P b Y)
      (ux : M.MemberSubset U X) (agree : ∀ t, M.mem t X → M.mem t Y → (M.mem t U ↔ M.mem t V)) :
      Dj_initial_d X U Y V := by
    have xy := ja_value_mono_l K le xP yP
    have test t (ht : M.mem t X) := agree t ht (xy t ht)
    exact ⟨a, b, oa, ob, le, ja_value_congr_l K oa hX test, hY, ra_cut_iff_l.mpr fun t =>
      ⟨fun hu => ⟨ux t hu, (test t (ux t hu)).mp hu⟩, fun ⟨ht, hv⟩ => (test t ht).mpr hv⟩⟩
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | lt | gt
  · exact .inl (incl oa ob (fun _ h => h) ha hb xP yP ux agree)
  · exact .inl (incl oa ob (ob.transitive a lt) ha hb xP yP ux agree)
  · exact .inr (incl ob oa (oa.transitive b gt) hb ha yP xP vy (fun t hy hx => (agree t hx hy).symm))

/-- 两个可迭代单测度 Jensen 层，在任意下界之上的同步阶段可作带谓词初段比较。 -/
theorem dj_compare_l (Z : M.Models ZF) {D X U E Y W a : M.Domain} (oa : M.IsOrdinal a)
    (left : Dj_iterable_d (ZF.modelsKP Z) D X U) (right : Dj_iterable_d (ZF.modelsKP Z) E Y W) :
    let k := ZF.modelsKP Z
    ∃ δ X' U' Y' W', M.mem a δ ∧ M.IsLimitOrdinal δ ∧
      Dj_iterate_d k D X U δ δ X' U' ∧ Dj_iterate_d k E Y W δ δ Y' W' ∧
      (Dj_initial_d X' U' Y' W' ∨ Dj_initial_d Y' W' X' U') := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨δ, α, L, Q, G, K, V, β, l, q, g, b, u, aδ, lim, sα, p, dd, sβ, r, ee, cofinal⟩ :=
    dj_common_index_l Z oa left right
  obtain_dep ⟨X', U', c, R, st⟩ := p.at_index_l dd
  obtain_dep ⟨Y', W', d, S, su⟩ := r.at_index_l ee
  obtain_dep ⟨_, _, _, _, _, _, _, _, sx, _⟩ := p.limit_access_l Z sα.predecessor_mem lim st
  obtain_dep ⟨_, _, _, _, _, _, _, _, sy, _⟩ := r.limit_access_l Z sβ.predecessor_mem lim su
  have hx := (p.stages δ δ X' U' c R st).1
  have hy := (r.stages δ δ Y' W' d S su).1
  have agree A (ax : M.mem A X') (ay : M.mem A Y') : M.mem A U' ↔ M.mem A W' := by
    classical
    by_cases sub : M.MemberSubset A δ
    · obtain_dep ⟨i, hi, tx⟩ := p.limit_measure_tail_l Z lim st ax sub
      obtain_dep ⟨j, hj, ty⟩ := r.limit_measure_tail_l Z lim su ay sub
      have later : ∃ t, M.mem t δ ∧ M.mem i t ∧ M.mem j t ∧ Rd_entry_d t t K ∧ Rd_entry_d t t b := by
        rcases lim.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
        · exact (cofinal i hi).imp fun t ⟨ht, it, p, r⟩ => ⟨ht, it, it, p, r⟩
        · exact (cofinal j hj).imp fun t ⟨ht, jt, p, r⟩ => ⟨ht, (lim.1.mem ht).transitive j jt i ij, jt, p, r⟩
        · exact (cofinal i hi).imp fun t ⟨ht, it, p, r⟩ => ⟨ht, it, (lim.1.mem ht).transitive i it j ji, p, r⟩
      obtain_dep ⟨t, ht, it, jt, kt, bt⟩ := later
      exact (tx t t ht (.inr it) kt).trans (ty t t ht (.inr jt) bt).symm
    · exact iff_of_false (fun h => sub (hx.ultra.base.bounds A h)) (fun h => sub (hy.ultra.base.bounds A h))
  exact ⟨δ, X', U', Y', W', aδ, lim,
    ⟨α, L, Q, G, K, V, c, R, sα, (dj_history0_iff_l k).mpr p, st⟩,
    ⟨β, l, q, g, b, u, d, S, sβ, (dj_history0_iff_l k).mpr r, su⟩,
    dj_level_compare_l Z hx.level hy.level sx.2.1 sy.2.1 agree⟩

end YesMetaZFC.SetTheory.InnerModel
