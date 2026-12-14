import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStatement
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSpan

/-! # 先极小化覆盖预算，再极小化支撑高度

小预算的覆盖只控制背景大小。改在 K 内取覆盖集的基数代表，用其背景单射
和 μ 的背景基数性才得到严格小于 μ 的 K 内编号。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ τ X : M.Domain}

variable (p : M.Models KP) in
private set_predicate Dj_bad_size_d / dj_bad_size_m (ω μ) in M using p, p.1, (kp_pair_l p) :=
  ⟪ω ∈ μ ∧ Formula.satisfies_isCardinal_iff(μ) ∧
    ∃ α, KP.ord0_sat_l(α) ∧ Dj_uncovered_d(ω,μ,α)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ dj_below_size_l {ν Y} (cm : M.IsCardinal I μ) (nm : M.mem ν μ)
    (cy : Dj_core_d k ω Y) (sm : M.CardinalLessOrEqual I Y ν) :
    ∃ i, M.mem i μ ∧ Dj_small_d k ω i Y := by
  let y : D.Domain := ⟨Y,cy⟩
  obtain_dep ⟨i,ci,_,bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) y
  have im := dj_core_inner_l Z ω
  have oi := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ci.1
  obtain_dep ⟨_,fn⟩ := sm
  have size := ZF.exists_compositionInjection Z I
    (KP.kp_injection_image_l l k Subtype.val im.inj im.full bij.1) fn
  have lt : M.mem i.val μ := by
    rcases KP.ordinal_trichotomy_l k oi cm.1 with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z cm nm (eq ▸ size)).elim
    · exact lt
    obtainₛ _,inc := ⟪μ ↪ i.val⟫ using I via (oi.transitive μ gt)
    obtain_dep ⟨_,f⟩ := size
    exact (ZF.cardinal_not_le_member_l I Z cm nm (ZF.exists_compositionInjection Z I inc f)).elim
  obtain_dep ⟨_,rev,_⟩ := ZF.exists_inverseBijectionWithPairs W J bij
  exact ⟨i.val,lt,dj_core_small_l Z hw (a := y) (d := i) ⟨_,rev.1⟩⟩

/-- 固定这一个最小预算后，对所有更小不可数预算同时给出 K 内部的严格大小界。 -/
theoremₛ dj_least_budget_l (no : ¬ Dj_covers_d k ω) :
    ∃ μ δ τ X, M.IsInfiniteCardinal I ω μ ∧ M.mem ω μ ∧
      M.IsHartogsNumber I δ μ ∧ Dj_failure_d k ω μ τ X ∧
      ∀ ⦃ν α A⦄, M.mem ω ν → M.mem ν μ → M.IsCardinal I ν →
        M.IsOrdinal α → M.MemberSubset A α → M.CardinalLessOrEqual I A ν →
        ∃ Y i, M.MemberSubset A Y ∧ M.MemberSubset Y α ∧ M.mem i μ ∧
          Dj_small_d k ω i Y ∧ M.CardinalLessOrEqual I Y ν := by
  obtain_dep ⟨μ₀,_,τ₀,X₀,inf,wm,_,bad⟩ := dj_minimal_counterexample_l C hw no
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : UnarySchema 1 := ⟨closedₛ dj_bad_size_m (.bound 1) .newest⟩
  have sat b : φ.denote ρ b ↔ Dj_bad_size_d k ω b := readₛ dj_bad_size_sat_l k ..
  obtain_dep ⟨μ,om,fail,prior⟩ := ZF.ordinal_min_l Z φ ρ inf.1.1
    ((sat μ₀).mpr ⟨wm,inf.1,τ₀,bad.ordinal,X₀,bad.sub,bad.size,bad.bad⟩)
  obtain_dep ⟨w,c,a,oa,miss⟩ := (sat μ).mp fail
  obtain_dep ⟨δ,hd⟩ := ZF.exists_hartogsNumber Z I μ
  obtain_dep ⟨τ,X,bad'⟩ := dj_first_failure_l Z oa miss
  refine ⟨μ,δ,τ,X,⟨c,ZF.exists_inclusionInjection Z I (om.transitive ω w)⟩,w,hd,bad',?_⟩
  intro ν α A wn nm cn oα sub size
  have cov : Dj_cover_d k ω ν A := by
    apply Classical.byContradiction
    intro h
    exact prior ν nm ((sat ν).mpr ⟨wn,cn,α,oα,A,sub,size,h⟩)
  obtain_dep ⟨Y,cy,ay,ya,sm⟩ := cov.shrink_l Z hw (dj_core_ordinal_l Z α oα) sub
  obtain_dep ⟨i,h,small⟩ := dj_below_size_l C hw c nm cy sm
  exact ⟨Y,i,ay,ya,h,small,sm⟩

/-- 若最小预算不是背景 ω₁，则 δ 中每个可数集合都在一个 K 内 μ 以下
编号的 H(δ) 成员中。不把覆盖集断言为 K 可数。 -/
theoremₛ dj_least_countable_l (no : ¬ Dj_covers_d k ω) :
    ∃ μ δ τ X, M.IsInfiniteCardinal I ω μ ∧ M.mem ω μ ∧
      M.IsHartogsNumber I δ μ ∧ Dj_failure_d k ω μ τ X ∧
      (M.IsHartogsNumber I μ ω ∨
        ∀ ⦃A⦄, M.MemberSubset A δ → M.CardinalLessOrEqual I A ω →
          ∃ Y i, M.MemberSubset A Y ∧ M.MemberSubset Y δ ∧ M.mem i μ ∧
            Dj_small_d k ω i Y ∧ Dj_hered_d k ω δ Y) := by
  obtain_dep ⟨μ,δ,τ,X,inf,wm,hd,bad,prior⟩ := dj_least_budget_l C hw no
  refine ⟨μ,δ,τ,X,inf,wm,hd,bad,?_⟩
  obtain_dep ⟨ν,n⟩ := ZF.exists_hartogsNumber Z I ω
  rcases KP.ordinal_trichotomy_l k n.1 inf.1.1 with eq | nm | mn
  · exact .inl (eq ▸ n)
  · right
    intro A ad sm
    have wn := (n.2 ω (hw.isOrdinal k)).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
    obtain_dep ⟨_,f⟩ := sm
    obtainₛ _,inc := ⟪ω ↪ ν⟫ using I via (n.1.transitive ω wn)
    obtain_dep ⟨Y,i,ay,yd,im,size,sm'⟩ :=
      prior wn nm (n.isCardinal Z I) hd.1 ad (ZF.exists_compositionInjection Z I f inc)
    have reg := ZFC.hartogs_regular_l I C hw inf hd
    have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
    obtain_dep ⟨a,ad',bound⟩ :=
      (ZF.small_subset_bounded_l I Z reg yd (hd.1.transitive μ md ν nm) sm').exists_bound
    obtain_dep ⟨b,bd,ab⟩ := reg.isLimitOrdinal.2.2 a ad'
    have yb : M.MemberSubset Y b := fun x h =>
      (bound x h).elim (fun e => e.symm ▸ ab) ((hd.1.mem bd).transitive a ab x)
    let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
    let v : D.Domain := ⟨b,dj_core_ordinal_l Z b (hd.1.mem bd)⟩
    have inn := dj_core_inner_l Z ω
    have cd := KP.kp_cardinal_reflect_l l k Subtype.val inn.inj inn.full (a := d) (hd.isCardinal Z I)
    obtainₛ Q,sq := ⟪b ×ₖ b⟫
    exact ⟨Y,i,ay,yd,im,size,dj_bounded_hered_l C hw (d := d) (v := v)
      (hd.1.transitive μ md ω wm) cd bd sq size.1 (.inl yb)⟩
  · exact (ZF.cardinal_not_le_member_l I Z inf.1 wm ((n.2 μ inf.1.1).mp mn)).elim

end YesMetaZFC.SetTheory.InnerModel
