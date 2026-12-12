import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGenerators
import YesMetaZFC.SetTheory.InnerModel.Relative.SkolemRecovery

/-! # 由比较迭代的目标层恢复原鼠模型

原鼠模型的载体是规范种子壳的传递坍塌。把目标测度迹沿同一坍塌图拉回，
即可在包含比较层的任意传递相对模型内恢复原鼠模型的完整编码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.recover_mouse_l (Z : M.Models ZF)
    {ω D X U α L Q G K V i j a Y W c R b N S d P f ρ p B : M.Domain}
    (hw : M.IsOmega ω) (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a Y W c R) (sj : Dj_at_d Q K V j b N S d P)
    (gen : Dj_gen1_d (ZF.modelsKP Z) ω a Y W ρ p) (sub : M.MemberSubset W Y)
    (tr : M.TransitiveSet B) (hN : Relative.La_d B N) (hS : Relative.La_d B S) :
    Relative.La_d B Y ∧ Relative.La_d B W := by
  let k := ZF.modelsKP Z
  let K₀ := ZF.models_kpi_l Z
  obtain_dep ⟨q, A, β, J, T, H, F, _, pq, _, _, cut, ob, ord, seed, hull, _, iso, inv⟩ :=
    h.generator_range_l Z hw ij si sj gen
  have src := (h.stages i a Y W c R si).1
  obtain_dep ⟨_, _, level⟩ := src.level
  have hρ := Relative.la_ordinal_l B K₀ tr (src.ordinal.mem gen.1)
  have hq := Relative.la_transitive_l B K₀ tr hN ((h.arrow_function_l ij si sj).output_mem_of_pairMember pq)
  have hA := Relative.la_cut_l Z tr hS hN cut
  have hT := Relative.la_insert_l Z hρ hq seed
  have hH := Relative.la_sw_hull_l Z tr hw ob hA hT ord hull
  obtain ⟨hY, hF⟩ := Relative.la_mostowski_l Z tr hH (ja_value_trans_l K₀ level) iso
  let η : Env M 2 := ⟨Fin.cases F (fun _ => A), fun _ => A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  have sat x : φ.toUnarySchema.denote η x ↔ ∃ y, M.mem y A ∧ Rd_entry_d y x F := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨W', hW', read⟩ := Relative.la_separation_l B K₀ tr φ η (Fin.cases hF (fun _ => hA)) hY
  have eq : W' = W := by
    apply Z.1.eq_of_same_members
    intro x
    refine (read x).trans ((and_congr_right fun _ => sat x).trans ?_)
    constructor
    · rintro ⟨_, y, hy, yx⟩
      exact (h.measure_iff_l ij si sj ((inv x y).mp yx)).mpr (cut.1 y hy).2
    · intro hx
      obtain_dep ⟨y, yx⟩ := iso.onto x (sub x hx)
      have xy := (inv x y).mp yx
      exact ⟨sub x hx, y, cut.2 y ((h.arrow_function_l ij si sj).output_mem_of_pairMember xy)
        ((h.measure_iff_l ij si sj xy).mp hx), yx⟩
  exact ⟨hY, eq ▸ hW'⟩

/-- 在同一 club 滤子下，容纳比较像的任一较高层连同其迹即可恢复源鼠模型。 -/
theorem Dj_key_d.recover_l (Z : M.Models ZF) {ω κ F D X U a ρ q s B b C S : M.Domain}
    (hw : M.IsOmega ω) (key : Dj_key_d (ZF.modelsKP Z) ω κ F D X U a ρ q)
    (sub : M.MemberSubset U X) (sx : Rd_triple_d s D X U)
    (ob : M.IsOrdinal b) (hC : Ja_value_d F b C) (cut : Ra_cut_d F C S)
    (le : M.MemberSubset a b) (tr : M.TransitiveSet B)
    (cL : Relative.La_d B C) (sL : Relative.La_d B S) : Relative.La_d B s := by
  let k := ZF.modelsKP Z
  let K₀ := ZF.models_kpi_l Z
  obtain_dep ⟨oa, _, _, _, α, L, Q, G, K, V, z, f, A, P, c, R, gen, suc, rec, zero, ij, atₛ, _, cutₛ, hA⟩ := key
  have aL : Relative.La_d B A := by
    rcases KP.ordinal_trichotomy_l k oa ob with eq | lt | gt
    · exact (ja_value_unique_l K₀ (eq ▸ hA) hC).symm ▸ cL
    · balance [Relative.la_transitive_l, ja_value_mem_l]
    · exact (KP.mem_irrefl_d k b (le b gt)).elim
  have capture : Ra_cut_d S A P := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp cutₛ) x).trans (and_congr_right fun hx =>
      ⟨cut.2 x (ja_value_mono_l K₀ le hA hC x hx), fun h => (cut.1 x h).2⟩)
  have pL := Relative.la_cut_l Z tr sL aL capture
  have it := (dj_history0_iff_l k).mp rec
  obtain_dep ⟨_, _, at₀⟩ := it.root_at_l ⟨κ, suc.predecessor_mem⟩ zero
  obtain ⟨xL, uL⟩ := it.recover_mouse_l Z hw ij at₀ atₛ gen.1 sub tr aL pL
  have dL := Relative.la_ordinal_l B K₀ tr (it.stages z D X U _ _ at₀).1.ordinal
  balance [Relative.la_closed_l, rd_triple_value_l, Z.1]

/-- 较小鼠模型可由较大鼠模型在同一比较阶段的实际迭代层重构。 -/
theorem Dj_mouse_lt_d.construct_from_iterate_l (Z : M.Models ZF) {ω s t : M.Domain} (hw : M.IsOmega ω)
    (h : Dj_mouse_lt_d (ZF.modelsKP Z) ω s t) :
    let k := ZF.modelsKP Z
    ∃ κ E Y U C W v, Rd_triple_d t E Y U ∧ Dj_iterate_d k E Y U κ κ C W ∧
      Rd_triple_d v κ C W ∧ Dj_mouse_construct_d v s := by
  let k := ZF.modelsKP Z
  let K₀ := ZF.models_kpi_l Z
  obtain_dep ⟨κ, F, l, r, _, ms, mt, lt⟩ := h
  obtain_dep ⟨D, X, U, sx, m, _, a, ρ, u, sxk, kx⟩ := ms
  obtain_dep ⟨E, Y, W, ty, _, _, b, σ, v, tyk, ky⟩ := mt
  have le : a = b ∨ M.mem a b := ((dj_tuple_lt_read_l sxk tyk).mp lt).elim Or.inr (fun h => .inl h.1)
  have ab : M.MemberSubset a b := le.elim (fun eq => eq ▸ fun _ h => h) (ky.1.transitive a)
  obtain_dep ⟨ob, _, _, _, β, L', Q', G', K', V', _, _, C, S, d, T, _, suc', rec', _, _, atₜ, _, cutₜ, hC⟩ := ky
  obtain_dep ⟨w, wC⟩ := pc_triple_exists_l k κ C S
  obtain_dep ⟨B, hB⟩ := ZF.tc_exists_l (kp_pair_l k) Z w
  obtain ⟨_, cB, sB⟩ := rd_triple_mem_l wC hB.1 hB.2.1
  have known {x : M.Domain} (hx : M.mem x B) := Relative.la_transitive_l B K₀ hB.1 (Relative.la_seed_l B K₀) hx
  exact ⟨κ, E, Y, W, C, S, w, ty, ⟨β, L', Q', G', K', V', d, T, suc', rec', atₜ⟩,
    wC, B, hB, kx.recover_l Z hw m.2.2.1 sx ob hC cutₜ ab hB.1 (known cB) (known sB)⟩

end YesMetaZFC.SetTheory.InnerModel
