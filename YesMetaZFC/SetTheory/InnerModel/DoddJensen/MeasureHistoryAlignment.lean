import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryOrdinal
import YesMetaZFC.SetTheory.Ord.Arithmetic.CommonFixedPoint

/-! # 双行单测度迭代的临界点同步 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 任意给定序数之上，两条可迭代历史在同一个非零极限阶段取得相同临界点。 -/
theorem dj_common_index_l (Z : M.Models ZF) {D X U E Y W a : M.Domain} (oa : M.IsOrdinal a)
    (left : Dj_iterable_d (ZF.modelsKP Z) D X U) (right : Dj_iterable_d (ZF.modelsKP Z) E Y W) :
    let k := ZF.modelsKP Z
    ∃ δ α L Q G K V β l q g b u, M.mem a δ ∧ M.IsLimitOrdinal δ ∧
      M.SuccessorOf α δ ∧ Dj_history_d k D X U α L Q G K V ∧ Rd_entry_d δ δ K ∧
      M.SuccessorOf β δ ∧ Dj_history_d k E Y W β l q g b u ∧ Rd_entry_d δ δ b ∧
      ∀ x, M.mem x δ → ∃ i, M.mem i δ ∧ M.mem x i ∧ Rd_entry_d i i K ∧ Rd_entry_d i i b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ρ : Env M 6 := ⟨fun i => [D, X, U, E, Y, W].get i, fun _ => a⟩
  let f : BinarySchema 6 := {code := closedₛ dj_index_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let g : BinarySchema 6 := {code := closedₛ dj_index_value_m (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest}
  have rf : f.denote ρ = Dj_index_value_d k D X U := by
    funext i x
    apply propext
    simp only [f, schema_eval, dj_index_value_sat_l k]; rfl
  have rg : g.denote ρ = Dj_index_value_d k E Y W := by
    funext i x
    apply propext
    simp only [g, schema_eval, dj_index_value_sat_l k]; rfl
  obtain_dep ⟨δ, ha, lim, fd, gd, cofinal⟩ := ZF.normal_common_fixed_limit_l Z I ρ f g
    (rf.symm ▸ dj_index_normal_l Z left) (rg.symm ▸ dj_index_normal_l Z right) oa
  obtain_dep ⟨α, L, Q, G, K, V, hs, p⟩ := left.at_l lim.1
  obtain_dep ⟨β, l, q, g', b, u, ht, r⟩ := right.at_l lim.1
  exact ⟨δ, α, L, Q, G, K, V, β, l, q, g', b, u, ha, lim, hs, p,
    (p.index_value_iff_l Z hs.predecessor_mem).mp (rf ▸ fd), ht, r,
    (r.index_value_iff_l Z ht.predecessor_mem).mp (rg ▸ gd), fun x hx =>
      (cofinal x hx).imp fun i ⟨hi, xi, fi, gi⟩ => ⟨hi, xi,
        (p.index_value_iff_l Z ((hs i).mpr (.inl hi))).mp (rf ▸ fi),
        (r.index_value_iff_l Z ((ht i).mpr (.inl hi))).mp (rg ▸ gi)⟩⟩

end YesMetaZFC.SetTheory.InnerModel
