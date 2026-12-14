import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSubsets
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCountable

/-! # 当反例高度为 K 中的后继时，以背景后继给目标幂集编号

反例的共尾集很小，所以 K 后继严格小于背景中 δ 的后继。
于是整个 K 幂集在背景中可单射进 δ，便于在取小壳之前固定同时使用的编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ X : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ) (h : Dj_failure_d k ω μ τ X)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
local_alias "t" => (⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩ : D.Domain)
include hw inf hd h

theoremₛ Dj_failure_d.top_size_l (n : D.IsHartogsNumber J t d) : M.CardinalLessOrEqual I τ δ := by
  have cd := hd.isCardinal Z I
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨_, f⟩ := inf.2
  obtainₛ _, g := ⟪μ ↪ δ⟫ using I via (hd.1.transitive μ md)
  have id' : M.IsInfiniteCardinal I ω δ := ⟨cd, ZF.exists_compositionInjection Z I f g⟩
  obtain_dep ⟨χ, nc⟩ := ZF.exists_hartogsNumber Z I δ
  have dc := (nc.2 δ hd.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  rcases KP.ordinal_trichotomy_l k h.ordinal nc.1 with eq | lt | gt
  · have reg : M.IsRegularCardinal I τ := eq.symm ▸ ZFC.hartogs_regular_l I C hw id' nc
    obtain_dep ⟨a, at', bound⟩ := (ZF.small_subset_bounded_l I Z reg h.sub (h.above_l Z inf) h.size).exists_bound
    obtain_dep ⟨b, bx, ab⟩ := ((h.cofinal_l Z hw inf).2.2 a).mp at'
    exact ((bound b bx).elim (fun e => KP.mem_irrefl_d k a (e ▸ ab))
      (fun ba => KP.mem_irrefl_d k b ((h.ordinal.mem (h.sub b bx)).transitive a ab b ba))).elim
  · exact (nc.2 τ h.ordinal).mp lt
  · let c : D.Domain := ⟨χ, dj_core_ordinal_l Z χ nc.1⟩
    have im := dj_core_inner_l Z ω
    have card := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := c) (nc.isCardinal Z I)
    exact (ZF.cardinal_not_le_member_l J W card (μ := d) dc ((n.2 c card.1).mp gt)).elim

theoremₛ Dj_failure_d.power_size_l {P} (no : ¬ Im_measurable_d Z)
    (n) (pow : Dj_power_d k ω δ P) : M.CardinalLessOrEqual I P δ := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have cd := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := d) (hd.isCardinal Z I)
  have wd : D.mem o d := Eq.mpr (congrArg (fun z => M.mem z δ) eq) ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  have id' : D.IsInfiniteCardinal J o d := ⟨cd, ZF.exists_inclusionInjection W J (cd.1.transitive o wd)⟩
  obtainₛ H, ph := ⟪𝒫(d)⟫ via W
  have sub : M.MemberSubset P H.val := by
    intro x xp
    obtain ⟨xd, cx⟩ := (pow x).mp xp
    exact (ph ⟨x, cx⟩).mpr (fun i hi => xd i.val hi)
  obtain_dep ⟨f, bij⟩ := dj_core_gch_l C hw no o d H t ho id' ph n
  obtainₛ _, inc := ⟪P ↪ H.val⟫ using I via sub
  obtain_dep ⟨_, pt⟩ := ZF.exists_compositionInjection Z I inc (KP.kp_injection_image_l l k e im.inj im.full bij.1)
  obtain_dep ⟨_, td⟩ := h.top_size_l C hw inf hd n
  exact ZF.exists_compositionInjection Z I pt td

end YesMetaZFC.SetTheory.InnerModel
