import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNarrow

/-! # 在选取反例壳之前固定编号和闭无界集

没有小分离族时只需额外预留两个集合。临界点落在选定的闭无界集内，
于是它不可能是更早的一列集合的首个公共点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η R X B j A U V : M.Domain}
open Ideal

def Dj_repeat_d (k : M.Models KP) (ω δ R : M.Domain) : Prop :=
  ∃ P e D, Dj_power_d k ω δ P ∧ M.IsSetInjectionFromTo (kp_pair_l k) e P δ ∧
    Oc_club_d δ D ∧ M.mem e R ∧ M.mem D R ∧ ∀ κ, M.mem κ D → Dj_early_d k ω P e κ → Oc_repeat_d ω P e κ

theoremₛ Dj_repeat_d.cc_l {Φ} {Q : M.Domain} (Z : M.Models ZF) (hw : M.IsOmega ω)
    (rep : Dj_repeat_d (ZF.modelsKP Z) ω δ R)
    (g : Dj_lift_d (ZF.modelsKP Z) ω μ δ κ τ η B j A Φ)
    (hit : ∀ x, M.mem x R → ∃ y, Rd_entry_d y x j) (wide : Lr_wide_d ω κ)
    (agree : Dj_agree_d (ZF.modelsKP Z) ω κ Q A)
    (u : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j κ κ U)
    (vu : M.MemberSubset V U) (va : M.MemberSubset V A) : Dj_cc_d ω κ V := by
  obtain_dep ⟨P, e, D, pow, num, club, er, dr, repeat'⟩ := rep
  obtain_dep ⟨f, fe⟩ := hit e er
  obtain_dep ⟨L, ld⟩ := hit D dr
  exact g.repeat_cc_l Z hw wide pow num fe (repeat' κ (g.club_mem_l Z hw club ld)
    (g.early_l Z hw pow num fe agree)) u vu va

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (hd : M.IsHartogsNumber I δ μ) (h : Dj_failure_d k ω μ τ X)
local_alias "W" => dj_core_zf_l Z hw
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
local_alias "t" => (⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩ : D.Domain)
include hw inf hd h

theoremₛ Dj_failure_d.reserve_l (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I R μ) :
    ∃ E, M.CardinalLessOrEqual I E μ ∧ M.MemberSubset R E ∧
      (D.IsStrongLimitCardinal J d → D.IsHartogsNumber J t d →
        Dj_separation_d k ω μ δ ∨ Dj_repeat_d k ω δ E) := by
  by_cases top : D.IsStrongLimitCardinal J d ∧ D.IsHartogsNumber J t d
  · obtain_dep ⟨P, _, pow⟩ := dj_core_power_l Z hw d.property
    obtain_dep ⟨e, num⟩ := h.power_size_l C hw inf hd no top.2 pow
    have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ y => y))
    have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
    have reg := ZFC.hartogs_regular_l I C hw inf hd
    obtainₛ G, read := ⟪κ ∈ δ | Dj_early_d(ω,P,e,κ)⟫
    have gd : M.MemberSubset G δ := fun i ig => ((read i).mp ig).1
    rcases oc_repeat_or_separating_l C hw wd reg gd num with ⟨L, cl, rep⟩ | ⟨γ, T, gd, sub, sm, sep⟩
    · obtainₛ R', add := ⟪R ∪ {e}⟫
      obtainₛ E, put := ⟪R' ∪ {L}⟫
      exact ⟨E, ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put,
        fun y yr => (put y).mpr (.inl ((add y).mpr (.inl yr))),
        fun _ _ => .inr ⟨P, e, L, pow, num, cl, (put e).mpr (.inl ((add e).mpr (.inr rfl))),
          (put L).mpr (.inr rfl), fun a ad early => rep a ad ((read a).mpr ⟨cl.1.1 a ad,early⟩)⟩⟩
    · obtain_dep ⟨_, gm⟩ := (hd.2 γ (hd.1.mem gd)).mp gd
      obtain_dep ⟨_, tg⟩ := sm
      obtain_dep ⟨ν, S, low, iv, cof, st, size, cut⟩ := sep.minimal_l C hw wd reg md inf
        (ZF.exists_compositionInjection Z I tg gm)
      have vd := low.elim (fun eq => eq.symm ▸ md) (hd.1.transitive μ md ν)
      exact ⟨R, extra, fun _ y => y, fun _ _ => .inl ⟨ν, S, G, low, iv, cof, size,
        (fun y ys => (pow y).mp (sub y (st y ys))), cut,
        (fun H st sub => dj_early_split_l C hw wd reg st pow num
          (fun a ah => ((read a).mp (sub a ah)).2) no),
        fun _ sy => dj_separating_uncovered_l C hw reg top.1 vd size cut sy⟩⟩
  · exact ⟨R, extra, fun _ y => y, fun s n => (top ⟨s, n⟩).elim⟩

end YesMetaZFC.SetTheory.InnerModel
