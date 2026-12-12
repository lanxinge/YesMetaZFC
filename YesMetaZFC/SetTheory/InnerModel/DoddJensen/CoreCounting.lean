import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIndex
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSmall
import YesMetaZFC.SetTheory.GeneralizedContinuum

/-! # 核心模型中幂集的大小

在 μ⁺ 处比较全部遗传小鼠模型。若没有出现可测基数内模型，则每个
核心模型的 μ 子集都由两个小序数和一个鼠模型标记落入一个 μ 小的层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω κ μ P U : M.Domain}

theorem dj_count_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (hk : M.IsHartogsNumber I κ μ)
    (power : ∀ x, M.mem x P → M.MemberSubset x μ ∧ Dj_core_d k ω x)
    (small : M.CardinalLessOrEqual I U κ)
    (fam : ∀ t, M.mem t U ↔ Hmem_d I κ t ∧ Dj_mouse_code_d k ω t) :
    M.CardinalLessOrEqual I P κ := by
  have self (x : M.Domain) : M.CardinalLessOrEqual I x x := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have mk := (hk.2 μ inf.1.1).mpr (self μ)
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I (hk.1.transitive μ mk)
  obtain_dep ⟨_, wm⟩ := inf.2
  have ik : M.IsInfiniteCardinal I ω κ := ⟨(ZFC.hartogs_regular_l I C hw inf hk).isCardinal,
    ZF.exists_compositionInjection Z I wm inc⟩
  obtain_dep ⟨S, ins⟩ := KP.exists_insert k U U
  obtain_dep ⟨D, prod⟩ := KP.kprod_exists_l k κ S
  obtain_dep ⟨J, idx⟩ := KP.kprod_exists_l k κ D
  obtain_dep ⟨W, sq⟩ := KP.kprod_exists_l k κ κ
  have sk := ZF.infinite_insert_l I Z hw ik small ins
  have dk := ZF.infinite_product_l I Z hw ik (self κ) sk prod
  have jk := ZF.infinite_product_l I Z hw ik (self κ) dk idx
  let η : Env M 3 := ⟨fun i => [ω, μ, U].get i, fun _ => ω⟩
  let φ : BinarySchema 3 := ⟨closedₛ dj_block_mem_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  have sat i x : φ.denote η i x ↔ Dj_block_mem_d k ω μ U i x := readₛ dj_block_mem_sat_l k ..
  have fibers i (_ : M.mem i J) T (cut : ∀ x, M.mem x T ↔ M.mem x P ∧ φ.denote η i x) :
      M.CardinalLessOrEqual I T κ :=
    dj_block_bound_l C (ω := ω) (U := U) (i := i) mk hk.1
      (fun x hx => (sat i x).mp ((cut x).mp hx).2)
  have cover x (xp : M.mem x P) : ∃ i, M.mem i J ∧ φ.denote η i x := by
    obtain ⟨sub, hx⟩ := power x xp
    obtain_dep ⟨r, A, T, α, Y, rk, front, tc, ak, lev, xy, bound, low⟩ := hx.condense_l C hw inf hk sub
    obtain_dep ⟨t, tu, cut⟩ := front.index_l C hw
      (fun s sa => (fam s).mpr ⟨low s sa, (front s sa).1.mouse_l⟩) (fun s su => ((fam s).mp su).2)
    obtain_dep ⟨v, av⟩ := I.total α t
    obtain_dep ⟨i, ri⟩ := I.total r v
    have vd := (prod v).mpr ⟨α, ak, t, (ins t).mpr tu, av⟩
    exact ⟨i, (idx i).mpr ⟨r, rk, v, vd, ri⟩,
      (sat i x).mpr ⟨Y, ⟨r, α, t, A, T, ⟨v, av, ri⟩, cut, tc, lev, bound⟩, xy⟩⟩
  obtain_dep ⟨_, pw⟩ := ZFC.cover_bound_l I C φ η jk sq fibers cover
  obtain_dep ⟨_, wk⟩ := ZF.infinite_product_l I Z hw ik (self κ) (self κ) sq
  balance [ZF.exists_compositionInjection Z]

/-- 计数失败时保留实际的 club 滤子、J[F] 及其测度基数。 -/
theorem dj_power_alternative_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (hk : M.IsHartogsNumber I κ μ)
    (power : ∀ x, M.mem x P → M.MemberSubset x μ ∧ Dj_core_d k ω x) :
    M.CardinalLessOrEqual I P κ ∨
      ∃ F, Oc_club_filter_d κ F ∧ (ja_model_l Z F).Models ZFC ∧
        ∃ d : (ja_model_l Z F).Domain, d.val = κ ∧ Measurable_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z F))) d := by
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l Z κ
  have wk := (hk.2 ω (hw.isOrdinal k)).mpr inf.2
  rcases dj_mice_bound_or_measurable_l C hw wk (ZFC.hartogs_regular_l I C hw inf hk) club with
    ⟨U, size, fam⟩ | ⟨zfc, _, meas⟩
  · exact .inl (dj_count_l C hw inf hk power size fam)
  · exact .inr ⟨F, club, zfc, meas⟩

end YesMetaZFC.SetTheory.InnerModel
