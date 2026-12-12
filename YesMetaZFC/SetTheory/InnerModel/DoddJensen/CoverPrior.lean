import YesMetaZFC.SetTheory.InnerModel.DoddJensen.Covering
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHull

/-! # 最小覆盖反例的高度与先前正则基数

最小高度是 K 中的极限序数，严格超过背景的 μ⁺。它以下每一个
在 K 中正则、在背景中大于 μ 的序数，对背景中 μ 小的子集仍有界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ X : M.Domain}

namespace Dj_failure_d

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (h : Dj_failure_d k ω μ τ X)
include h

theorem large_l : ¬ M.CardinalLessOrEqual I τ μ :=
  fun small => h.bad ⟨τ, dj_core_ordinal_l Z τ h.ordinal, h.sub, small⟩

include inf in
theorem above_l : M.mem μ τ := by
  rcases KP.ordinal_trichotomy_l k inf.1.1 h.ordinal with eq | lt | gt
  · exact (h.large_l Z (ZF.exists_inclusionInjection Z I (by rw [eq]; exact fun _ p => p))).elim
  · exact lt
  · exact (h.large_l Z (ZF.exists_inclusionInjection Z I (inf.1.1.transitive τ gt))).elim

include hw inf in
theorem limit_l : M.IsLimitOrdinal τ := by
  let W := dj_core_zf_l Z hw
  let l := ZF.modelsKP W
  let J := kp_pair_l l
  let t : D.Domain := ⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩
  have inner := dj_core_inner_l Z ω
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k Subtype.val inner.inj inner.full wo hw
  have mt := h.above_l Z inf
  have wt : M.mem ω τ :=
    ((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim
      (fun eq => eq.symm ▸ mt) (h.ordinal.transitive μ mt ω)
  have sub : D.MemberSubset w t := fun x hx => h.ordinal.transitive ω wt x.val (Eq.mp (congrArg (M.mem x.val) eq) hx)
  have lim := ZF.infiniteCardinal_isLimitOrdinal W J wo (ZF.omega_cardinal_l J W wo)
    (show D.IsInfiniteCardinal J w t from ⟨h.cardinal_l Z hw inf.1.1, ZF.exists_inclusionInjection W J sub⟩)
  exact (KP.kp_limit_image_l l k Subtype.val inner.inj inner.full (a := t)).mp lim

theorem unbounded_l : ∀ a, M.mem a τ → ¬ M.MemberSubset X a :=
  fun a at' xa => h.bad (h.prior a at' X xa h.size)

include hw inf in
theorem cofinal_l : M.IsCofinalSubset X τ := by
  have lim := h.limit_l Z hw inf
  rcases Structure.bounded_or_cofinalSubset Z lim h.sub with b | c
  · obtain_dep ⟨a, at', low⟩ := b.exists_bound
    obtain_dep ⟨d, dt, ad⟩ := lim.2.2 a at'
    exact (h.unbounded_l Z d dt (fun x hx =>
      (low x hx).elim (fun eq => eq.symm ▸ ad) ((lim.1.mem dt).transitive a ad x))).elim
  · exact c

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (h : Dj_failure_d k ω μ τ X)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw h

include inf in
theorem successor_below_l (hd : M.IsHartogsNumber I δ μ) : M.mem δ τ := by
  rcases KP.ordinal_trichotomy_l k hd.1 h.ordinal with eq | lt | gt
  · have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
    have cf : M.IsCofinality I τ τ := eq ▸ (ZFC.hartogs_regular_l I C hw inf hd)
    obtain_dep ⟨a, at', low⟩ := (ZF.small_subset_bounded_l I Z cf h.sub (eq ▸ md) h.size).exists_bound
    obtain_dep ⟨b, bx, ab⟩ := ((h.cofinal_l Z hw inf).2.2 a).mp at'
    exact ((low b bx).elim (fun e => KP.mem_irrefl_d k a (e ▸ ab))
      (fun ba => KP.mem_irrefl_d k b ((h.ordinal.mem (h.sub b bx)).transitive a ab b ba))).elim
  · exact lt
  · exact (h.large_l Z ((hd.2 τ h.ordinal).mp gt)).elim

/-- 先在 K 内给覆盖集取基数代表，再把双射送到背景中作严格大小比较。 -/
theorem bounded_l {γ : D.Domain} (gt : M.mem γ.val τ) (reg : D.IsRegularCardinal J γ)
    (big : ¬ M.CardinalLessOrEqual I γ.val μ) {Y : M.Domain}
    (yg : M.MemberSubset Y γ.val) (small : M.CardinalLessOrEqual I Y μ) :
    M.IsBoundedSubsetOfOrdinal Y γ.val := by
  obtain_dep ⟨T, ht, yt, tg, f, fm⟩ := (h.prior γ.val gt Y yg small).shrink_l Z hw γ.property yg
  let t : D.Domain := ⟨T, ht⟩
  have sub : D.MemberSubset t γ := fun y hy => tg y.val hy
  obtain_dep ⟨a, ca, g, ga⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) t
  have inner := dj_core_inner_l Z ω
  have im := KP.kp_injection_image_l l k Subtype.val inner.inj inner.full ga.1
  obtain_dep ⟨_, am⟩ := ZF.exists_compositionInjection Z I im fm
  have ag : D.mem a γ := by
    rcases KP.ordinal_trichotomy_l l ca.1 reg.isCardinal.1 with eq | lt | ge
    · exact (big (eq ▸ (show M.CardinalLessOrEqual I a.val μ from ⟨_, am⟩))).elim
    · exact lt
    · obtain_dep ⟨_, gi⟩ := ZF.exists_inclusionInjection Z I
        (KP.kp_sub_image_l (M := D) (N := M) Subtype.val inner.full (ca.1.transitive γ ge))
      exact (big (ZF.exists_compositionInjection Z I gi am)).elim
  have bound := reg.bounded_of_cardinality_mem W J sub ⟨ca, g, ga⟩ ag
  obtain_dep ⟨b, bg, low⟩ := bound.exists_bound
  exact ⟨h.ordinal.mem gt, yg, b.val, bg, fun x hx =>
    (low ⟨x, ht.transitive_l Z (yt x hx)⟩ (yt x hx)).imp (congrArg Subtype.val) id⟩

end Dj_failure_d

end YesMetaZFC.SetTheory.InnerModel
