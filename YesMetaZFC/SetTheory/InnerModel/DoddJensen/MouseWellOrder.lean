import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOrder

/-! # 鼠模型顺序在每个实际集合上给出良序

先为整个鼠模型集合选共同的正则阶段。任意非空子集的排序数据由替代收集成
集合，再取其字典最小元，拉回得到原子集的最小鼠模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ dj_mouse_wellorder_l (Z : M.Models ZFC) {ω C} (hw : M.IsOmega ω)
    (fam : ∀ s, M.mem s C → Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω s) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ R, M.IsSetCodedWellOrder (kp_pair_l k) R C ∧
      ∀ s t, Rd_entry_d s t R ↔ M.mem s C ∧ M.mem t C ∧ Dj_mouse_lt_d k ω s t := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtainₛ o, empty := ⟪∅[M]⟫
  obtain_dep ⟨κ,F,_,stage,keys⟩ := dj_family_comparison_l Z hw (Structure.IsOrdinal.of_no_members empty) fam
  let φ : BinarySchema 1 := { code := closedₛ[dj_mouse_lt_m_freeClosed _ _ _ rfl rfl rfl]
    (dj_mouse_lt_m (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat s t : φ.denote ρ s t ↔ Dj_mouse_lt_d k ω s t := readₛ dj_mouse_lt_sat_l k ..
  obtainₛ R, rR, rel := ⟪s, t ∈ C | Dj_mouse_lt_d(ω, s, t)⟫ using I
  have read {s t x y} (sC : M.mem s C) (tC : M.mem t C)
      (sx : Dj_mouse_key_d k ω κ F s x) (ty : Dj_mouse_key_d k ω κ F t y) :
      Rd_entry_d s t R ↔ Dj_tuple_lt_d x y :=
    (rel s t).trans ((and_iff_right sC).trans ((and_iff_right tC).trans (dj_mouse_lt_iff_l z stage sx ty)))
  refine ⟨R,⟨⟨rR.1,⟨?_,?_⟩,?_⟩,?_⟩,rel⟩
  · intro s hs ss
    obtain_dep ⟨x,sx⟩ := keys s hs
    balance [Dj_tuple_lt_d.irrefl_l, Iff.mp, read]
  · intro s hs t ht u hu st tu
    obtain_dep ⟨x,sx⟩ := keys s hs
    obtain_dep ⟨y,ty⟩ := keys t ht
    obtain_dep ⟨v,uv⟩ := keys u hu
    have xy := (read hs ht sx ty).mp st
    have yv := (read ht hu ty uv).mp tu
    balance [Iff.mpr, read, xy.trans_l, ty.tuple_l, uv.tuple_l]
  · intro s hs t ht
    obtain_dep ⟨x,sx⟩ := keys s hs
    obtain_dep ⟨y,ty⟩ := keys t ht
    rcases dj_tuple_compare_l z hw sx.tuple_l ty.tuple_l with rfl | xy | yx
    · exact .inl ((sx.injective_l z hw ty) ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((read hs ht sx ty).mpr xy))
    · exact .inr (.inr ((read ht hs ty sx).mpr yx))
  · intro B bC hB
    obtainₛ A, hA := ⟪s ∈ B ↦ x | Dj_mouse_key_d(ω, κ, F, s, x)⟫
    case total => exact fun s hs => keys s (bC s hs)
    case unique => exact fun s _ x y hx hy => hx.unique_l z hy
    have mem x : M.mem x A ↔ ∃ s, M.mem s B ∧ Dj_mouse_key_d k ω κ F s x :=
      hA x
    obtain_dep ⟨u,hu⟩ := hB
    obtain_dep ⟨x,ux⟩ := keys u (bC u hu)
    obtain_dep ⟨y,hy,least⟩ := dj_tuple_least_l z hw ⟨x,(mem x).mpr ⟨u,hu,ux⟩⟩
      (fun t ht => ((mem t).mp ht).elim fun _ h => h.2.tuple_l)
    obtain_dep ⟨s,hs,sy⟩ := (mem y).mp hy
    refine ⟨s,hs,fun t ht => ?_⟩
    obtain_dep ⟨v,tv⟩ := keys t (bC t ht)
    rcases least v ((mem v).mpr ⟨t,ht,tv⟩) with rfl | yv
    · exact .inl ((sy.injective_l z hw tv) ▸ fun _ => Iff.rfl)
    · exact .inr ((read (bC s hs) (bC t ht) sy tv).mpr yv)

end YesMetaZFC.SetTheory.InnerModel
