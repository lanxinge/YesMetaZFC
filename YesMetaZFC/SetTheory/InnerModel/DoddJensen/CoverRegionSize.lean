import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPrior
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCollapse

/-! # 最小覆盖反例处的整个遗传片段可用 δ 编号

当 τ 是 K 中 δ 的后继时，K 内以 τ 编号整个 H(τ)。反例本身在 τ 中共尾，
每个真初段在背景中又都不大于 δ，故可把这份编号缩到 δ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ τ X : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : K.Domain)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : K.Domain)
include hw inf hd bad

theoremₛ Dj_failure_d.region_size_l {H} (no : ¬ Im_measurable_d Z)
    (next : K.IsHartogsNumber J t d) (hh : H_d J t H) : M.CardinalLessOrEqual I H.val δ := by
  have im := dj_core_inner_l Z ω
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have cd := hd.isCardinal Z I
  have card := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := d) cd
  have id : M.IsInfiniteCardinal I ω δ :=
    ⟨cd,ZF.exists_inclusionInjection Z I (hd.1.transitive ω wd)⟩
  obtain_dep ⟨o₀,ho⟩ := ZF.exists_omega W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have od : K.mem o₀ d := Eq.mpr (congrArg (fun x => M.mem x δ) eq) wd
  obtain_dep ⟨p,pi⟩ := dj_core_count_l C hw no ho
    ⟨card,ZF.exists_inclusionInjection W J (card.1.transitive o₀ od)⟩ next
    (P := H) (fun x xh => (hh x).mp xh)
  have sm (x : M.Domain) (xt : M.mem x τ) : M.CardinalLessOrEqual I x δ := by
    let b : K.Domain := ⟨x,dj_core_ordinal_l Z x (bad.ordinal.mem xt)⟩
    obtain_dep ⟨_,inj⟩ := (next.2 b (next.1.mem xt)).mp xt
    exact ⟨_,KP.kp_injection_image_l l k e im.inj im.full inj⟩
  obtain_dep ⟨_,xm⟩ := bad.size
  have xd : M.CardinalLessOrEqual I X δ := ⟨_,xm.1.mono_target_l I (hd.1.transitive μ md),xm.2⟩
  have un : M.IsUnionOf τ X := (bad.cofinal_l Z hw inf).2.2
  obtain_dep ⟨_,inj⟩ := ZFC.infinite_union_l I C hw id xd un (fun x hx => sm x (bad.sub x hx))
  exact ZF.exists_compositionInjection Z I (KP.kp_injection_image_l l k e im.inj im.full pi) inj

end YesMetaZFC.SetTheory.InnerModel
