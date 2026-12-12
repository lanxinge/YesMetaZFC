import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClub
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageDirected
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.HereditaryCover

/-! # 低部类的有界秩迹

先在指定的正则不可数 κ 上收集所有遗传小对象的见证层号。
层号的并仍给出可迭代层。取包含整个秩段的 H(κ) 即得有界秩迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem dj_lower_club_slice_of_l (Z : M.Models ZF) {κ F V : M.Domain}
    (cover : ∀ x, M.mem x V → (Dj_lower_d (ZF.modelsKP Z) x ↔ ∃ a, Dj_club_wit_d (ZF.modelsKP Z) κ F x a))
    (root : ∃ a x, Dj_club_wit_d (ZF.modelsKP Z) κ F x a) :
    ∃ b B U, M.IsOrdinal b ∧ Ja_value_d F b B ∧ Ra_cut_d F B U ∧ Dj_stage_d κ B U ∧
      ∀ x, M.mem x V → (M.mem x B ↔ Dj_lower_d (ZF.modelsKP Z) x) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨I, witness, covers⟩ := dj_lower_club_levels_l Z (fun x hx => (cover x hx).mp)
  obtain_dep ⟨a₀, x₀, h₀⟩ := root
  obtain_dep ⟨J, hJ⟩ := KP.exists_insert k I a₀
  have aJ := (hJ a₀).mpr (.inr rfl)
  have rows a (ha : M.mem a J) : ∃ x, Dj_club_wit_d k κ F x a :=
    ((hJ a).mp ha).elim (witness a) (fun e => ⟨x₀, e.symm ▸ h₀⟩)
  obtain_dep ⟨b, hb⟩ := KP.exists_union k J
  have ob := Structure.IsOrdinal.of_union k hb (fun a ha => (rows a ha).elim fun _ q => q.1)
  obtain_dep ⟨B, hB⟩ := ja_value_exists_l K F b
  obtain_dep ⟨U, cut, st, pre, _⟩ := dj_stage_sup_l (D := κ) Z ⟨a₀, aJ⟩ hb hB (by
    intro a ha
    obtain_dep ⟨_, oa, T, W, it, cross, hT, _⟩ := rows a ha
    exact ⟨oa, T, W, hT, cross, it⟩)
  refine ⟨b, B, U, ob, hB, cut, st, fun x hx => ⟨?_, ?_⟩⟩
  · intro xB
    obtain_dep ⟨a, T, W, ha, hT, cross, it, xT⟩ := pre x xB
    have oa := (rows a ha).elim fun _ q => q.1
    exact (cover x hx).mpr ⟨a, oa, T, W, it, cross, hT, xT⟩
  · intro hx'
    obtain_dep ⟨a, aI, _, T, W, _, _, hT, xT⟩ := covers x hx hx'
    exact ja_value_mono_l K (fun c hc => (hb c).mpr ⟨a, (hJ a).mpr (.inl aI), hc⟩) hT hB x xT

/-- 在任意指定的正则不可数 κ 上，一个可迭代层同时算对 H(κ) 中的全部低部成员。 -/
theorem dj_lower_h_stage_l (Z : M.Models ZFC) {ω κ F H D X U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club : Oc_club_filter_d κ F) (hh : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ H)
    (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ b B W, M.IsOrdinal b ∧ Ja_value_d F b B ∧ Ra_cut_d F B W ∧ Dj_iterable_d k κ B W ∧
      ∀ x, M.mem x H → (M.mem x B ↔ Dj_lower_d k x) := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have cover x (hx : M.mem x H) := dj_lower_club_l Z hw wk reg club it ((hh x).mp hx)
  have wh := ZF.h_ordinal_l I z reg.isLimitOrdinal hh wk
  obtain_dep ⟨a, ha⟩ := (cover ω wh).mp (dj_lower_ordinal_l z (hw.isOrdinal k))
  obtain_dep ⟨b, B, W, ob, lev, cut, st, eq⟩ := dj_lower_club_slice_of_l z cover ⟨a, ω, ha⟩
  exact ⟨b, B, W, ob, lev, cut, dj_club_iterable_l Z hw wk reg club cut st, eq⟩

/-- 对低于 κ 的所有序数，同时得到全部低部子集的精确成员判定。 -/
theorem dj_lower_bounded_powers_l (Z : M.Models ZFC) {ω κ D X U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ B W, Dj_iterable_d k κ B W ∧ ∀ γ, M.mem γ κ → ∀ x, M.MemberSubset x γ →
      (M.mem x B ↔ Dj_lower_d k x) := by
  let z := ZFC.models_zf_l Z
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l I z reg.isCardinal
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l z κ
  obtain_dep ⟨_, B, W, _, _, _, ib, eq⟩ := dj_lower_h_stage_l Z hw wk reg club hh it
  exact ⟨B, W, ib, fun γ gk x sub => eq x (ZF.h_subsets_l I z reg.isLimitOrdinal hh
    (ZF.h_ordinal_l I z reg.isLimitOrdinal hh gk) x sub)⟩

/-- 在给定序数之上选取正则临界点，使指定集合及其全部元素都遗传小。 -/
theorem dj_club_above_l (Z : M.Models ZFC) {ω r : M.Domain} (hw : M.IsOmega ω)
    (hr : M.IsOrdinal r) (V : M.Domain) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
    ∃ κ H F, M.mem r κ ∧ M.mem ω κ ∧ M.IsRegularCardinal I κ ∧ H_d I κ H ∧
      Oc_club_filter_d κ F ∧ M.mem V H := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨P, pair⟩ := KP.exists_pair k r V
  obtain_dep ⟨κ, H, reg, wk, hh, ph⟩ := ZFC.h_cover_l I Z hw P
  have tr := ZF.h_transitive_l I z hh
  have rh := tr P ph r ((pair r).mpr (.inl rfl))
  have vh := tr P ph V ((pair V).mpr (.inr rfl))
  obtain_dep ⟨μ, mk, g, hg⟩ := ZF.hmem_size_l I z ((hh r).mp rh)
  have rk : M.mem r κ := by
    have small (sub : M.MemberSubset κ r) : False := by
      obtain_dep ⟨_, hf⟩ := ZF.exists_inclusionInjection z I sub
      balance [ZF.cardinal_not_le_member_l, ZF.exists_compositionInjection, reg.isCardinal]
    rcases KP.ordinal_trichotomy_l k hr reg.isCardinal.1 with rfl | lt | gt
    · exact (small fun _ h => h).elim
    · exact lt
    · exact (small (hr.transitive κ gt)).elim
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l z κ
  exact ⟨κ, H, F, rk, wk, reg, hh, club, vh⟩

/-- 低部的整个有界秩迹由同一个可迭代前鼠模型实现。 -/
theorem dj_lower_club_stage_l (Z : M.Models ZFC) {ω r V D X U : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) r V)
    (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    ∃ κ F b B W, M.mem r κ ∧ M.mem ω κ ∧ M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ ∧
      Oc_club_filter_d κ F ∧ M.IsOrdinal b ∧ Ja_value_d F b B ∧
      Ra_cut_d F B W ∧ Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) κ B W ∧
      ∀ x, M.mem x V → (M.mem x B ↔ Dj_lower_d (ZF.modelsKP (ZFC.models_zf_l Z)) x) := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨κ, H, F, rk, wk, reg, hh, club, vh⟩ := dj_club_above_l Z hw (v_ordinal_l I rank) V
  have tr := ZF.h_transitive_l I z hh
  obtain_dep ⟨b, B, W, ob, lev, cut, ib, eq⟩ := dj_lower_h_stage_l Z hw wk reg club hh it
  exact ⟨κ, F, b, B, W, rk, wk, reg, club, ob, lev, cut, ib, fun x hx => eq x (tr V vh x hx)⟩

/-- 有可迭代前鼠模型时，每个有界秩迹都由一个实际 club 谓词 Jensen 层给出。 -/
theorem dj_lower_club_slice_l (Z : M.Models ZFC) {r V D X U : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) r V)
    (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    ∃ κ F b B, M.mem r κ ∧ Oc_club_filter_d κ F ∧ M.IsOrdinal b ∧ Ja_value_d F b B ∧
      ∀ x, M.mem x V → (M.mem x B ↔ Dj_lower_d (ZF.modelsKP (ZFC.models_zf_l Z)) x) := by
  obtain_dep ⟨ω, hw⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  obtain_dep ⟨κ, F, b, B, _, rk, _, _, club, ob, lev, _, _, exactSlice⟩ := dj_lower_club_stage_l Z hw rank it
  exact ⟨κ, F, b, B, rk, club, ob, lev, exactSlice⟩

end YesMetaZFC.SetTheory.InnerModel
