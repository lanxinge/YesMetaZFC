import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSmallCover

/-! # 小族的补集封闭与测度迹的大小
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


include hw

/-- 在 K 内对原族逐项取相对补，再和原族合并。该操作不改变无限大小上界。 -/
theoremₛ Dj_small_d.complements_l {d} {T}
    (wk : M.mem ω d.val) (card : D.IsCardinal J d) (sm : Dj_small_d k ω d.val T) :
    ∃ S, Dj_small_d k ω d.val S ∧ M.MemberSubset T S ∧
      ∀ x, M.mem x T → ∀ y, (∀ i, M.mem i y ↔ M.mem i d.val ∧ ¬ M.mem i x) → M.mem y S := by
  let a : D.Domain := ⟨T, sm.1⟩
  have size := dj_small_core_l Z hw (a := a) (d := d) sm
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have im := dj_core_inner_l Z ω
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun x => M.mem x d.val) eq) wk
  have inf : D.IsInfiniteCardinal J w d := ⟨card, ZF.exists_inclusionInjection W J (card.1.transitive w wd)⟩
  obtainₛ P, pow := ⟪𝒫(d)⟫ via W
  have zD := W
  obtainₛ f, fn, test := ⟪x ∈ a ↦ y ∈ P | ∀ i, i ∈ y ↔ i ∈ d ∧ i ∉ x⟫ using J
  case total => exact fun x _ => KP.difference_exists_d l x d
  case unique => exact fun x _ y z h g => W.1.eq_of_same_members _ _ fun i => (h i).trans (g i).symm
  case bound => exact fun _ _ _ h => (pow _).mpr fun i hi => ((h i).mp hi).1
  obtainₛ B, ran := ⟪ranₛ(f)⟫ via W, fn
  obtainₛ S, un := ⟪a ∪ B⟫ via l
  have bsize := ZF.range_size_l J W card.1 size fn ran
  have small := ZF.infinite_union_two_l J W wo inf size bsize un
  refine ⟨S.val, dj_core_small_l Z hw (a := S) (d := d) small, fun x xt =>
    (un ⟨x, sm.1.transitive_l Z xt⟩).mpr (.inl xt), ?_⟩
  intro x xt y diff
  let u : D.Domain := ⟨x, sm.1.transitive_l Z xt⟩
  obtain_dep ⟨v, _, uv⟩ := fn.2.2 u xt
  have h := ((test u v).mp uv).2
  have vs : M.mem v.val S.val := (un v).mpr (.inr ((ran v).mpr ⟨u, uv⟩))
  suffices v.val = y from this ▸ vs
  apply Z.1.eq_of_same_members
  intro i
  exact ⟨fun iv => (diff i).mpr ((h ⟨i, v.property.transitive_l Z iv⟩).mp iv), fun iy =>
    (h ⟨i, d.property.transitive_l Z ((diff i).mp iy).1⟩).mpr ((diff i).mp iy)⟩

/-- 超滤的正集族若落入 K 的一个小集合，该层的整个幂集也有同样的小界。 -/
theoremₛ Dj_stage_d.power_small_l .. {T P}
    (wk card) (s : Dj_stage_d d.val Y V)
    (cp : Dj_core_d k ω P) (pow : ∀ x, M.mem x P → M.MemberSubset x d.val ∧ M.mem x Y)
    (sm) (vt : M.MemberSubset V T) : Dj_small_d k ω d.val P := by
  obtain_dep ⟨S, small, ts, comp⟩ := sm.complements_l C hw wk card
  obtain_dep ⟨_, oa, ly⟩ := s.level
  refine small.sub_l Z hw s.ordinal cp ?_
  intro x xp
  obtain ⟨xd, xy⟩ := pow x xp
  obtain_dep ⟨y, yy, diff⟩ := (ja_value_closed_l K oa ly).1.exists_l k .diff s.index xy s.index
  rcases s.ultra.decides x y xy xd yy diff with pos | neg
  · exact ts x (vt x pos)
  · refine comp y (vt y neg) x fun i => ⟨fun ix => ⟨xd i ix, fun iy => ((diff i).mp iy).2 ix⟩, ?_⟩
    exact fun h => Classical.byContradiction fun no => h.2 ((diff i).mpr ⟨h.1, no⟩)

end YesMetaZFC.SetTheory.InnerModel
