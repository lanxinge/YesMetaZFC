import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSegment
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHereditary
import YesMetaZFC.SetTheory.InnerModel.GCH.Model

/-! # 核心模型内部的临界点大小界

若一层由整个 κ 和一个参数生成，先恢复其载体和谓词迹，再在 K 内部
重新计算生成壳的大小。κ 只需是无限序数，不预设它在背景中是基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω κ X U : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (wk : M.mem ω κ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw wk ok

theorem dj_ordinal_size_l :
    ∃ w d a : D.Domain, D.IsOmega w ∧ M.IsOmega w.val ∧ d.val = κ ∧
      D.IsInfiniteCardinal J w a ∧ D.CardinalLessOrEqual J d a ∧ D.CardinalLessOrEqual J a d := by
  let d : D.Domain := ⟨κ, dj_core_ordinal_l Z κ ok⟩
  have im := dj_core_inner_l Z ω
  have od := (KP.kp_ord_image_l l k e im.inj im.full (a := d)).mpr ok
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun t => M.mem t κ) eq) wk
  obtain_dep ⟨a, ca, _⟩ := ZF.ordinalCardinal_existsUnique W J od
  obtain_dep ⟨f, fa⟩ := ca.2.symm W J
  obtain_dep ⟨g, ga⟩ := ca.2
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection W J (od.transitive w wd)
  have wa := ZF.exists_compositionInjection W J inc fa.1
  exact ⟨w, d, a, wo, eq.symm ▸ hw, rfl, ⟨ca.1, wa⟩, ⟨f, fa.1⟩, g, ga.1⟩

theorem dj_jensen_small_l {a : M.Domain} (oa : M.IsOrdinal a) (le : M.MemberSubset a κ)
    (lx : Jh_value_d a X) : Dj_small_d k ω κ X := by
  obtain_dep ⟨w, d, b, wo, _, ed, inf, ⟨_, db⟩, ⟨_, bd⟩⟩ := dj_ordinal_size_l C hw ok wk
  let v : D.Domain := ⟨a, dj_core_ordinal_l Z a oa⟩
  have im := dj_core_inner_l Z ω
  have ov := (KP.kp_ord_image_l l k e im.inj im.full (a := v)).mpr oa
  obtain_dep ⟨Y, ly⟩ := jh_value_exists_l (ZF.models_kpi_l W) v
  have out := ly.image_l e im.inj im.full
  have eq : Y.val = X := jh_value_unique_l (ZF.models_kpi_l Z) out lx
  have ad : D.MemberSubset v d := fun i hi => Eq.mpr (congrArg (M.mem i.val) ed) (le i.val hi)
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection W J ad
  have smallv := ZF.exists_compositionInjection W J inc db
  have smallY := jh_cardinal_bound_l (dj_core_zfc_l C hw) wo inf ov smallv ly
  obtain_dep ⟨_, yb⟩ := smallY
  have small := dj_core_small_l Z hw (a := Y) (d := d) (ZF.exists_compositionInjection W J yb bd)
  rw [ed, eq] at small
  exact small

/-- 生成界可以包含 κ 本身。先把生成式搬入 K，再在那里用 κ 的基数代表计算壳的大小。 -/
theorem Ra_generated_d.core_small_l {ρ p : M.Domain}
    (cx : Dj_core_d k ω X) (cu : Dj_core_d k ω U) (oρ : M.IsOrdinal ρ)
    (low : ∀ i, M.mem i ρ → M.mem i κ ∨ i = κ) (gen : Ra_generated_d k ω U X ρ p) :
    Dj_small_d k ω κ X := by
  let x : D.Domain := ⟨X, cx⟩
  let v : D.Domain := ⟨U, cu⟩
  let r : D.Domain := ⟨ρ, dj_core_ordinal_l Z ρ oρ⟩
  have px : M.mem p X := by
    obtain_dep ⟨_, _, _, _, _, _, _, seed, hull⟩ := gen
    exact hull.1 p ((seed p).mpr (.inr rfl))
  let q : D.Domain := ⟨p, cx.transitive_l Z px⟩
  obtain_dep ⟨w, d, b, wo, wo', ed, inf, db, ⟨_, bd⟩⟩ := dj_ordinal_size_l C hw ok wk
  obtain_dep ⟨s, hs⟩ := KP.exists_insert l d d
  have rs : D.MemberSubset r s := by
    intro i hi
    refine (hs i).mpr ?_
    rcases low i.val hi with lt | eq
    · exact .inl (Eq.mpr (congrArg (M.mem i.val) ed) lt)
    · exact .inr (Subtype.ext (eq.trans ed.symm))
  obtain_dep ⟨_, ri⟩ := ZF.exists_inclusionInjection W J rs
  obtain_dep ⟨_, si⟩ := ZF.infinite_insert_l J W wo inf db hs
  have g : Ra_generated_d k w.val U X ρ p := (wo'.eq_l Z.1 hw).symm ▸ gen
  have inside := (dj_core_inner_l Z ω).generated_l W Z (x := x) (u := v) (r := r) (p := q) wo wo' g
  obtain_dep ⟨_, size⟩ := inside.bound_l (dj_core_zfc_l C hw) wo inf (ZF.exists_compositionInjection W J ri si)
  have small := dj_core_small_l Z hw (a := x) (d := d) (ZF.exists_compositionInjection W J size bd)
  rw [ed] at small
  exact small

omit ok in
theorem Dj_iterable_d.critical_small_l {p : M.Domain} (it : Dj_iterable_d k κ X U)
    (gen : Ra_generated_d k ω U X κ p) : Dj_small_d k ω κ X := by
  have st := it.stage_l Z
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨V, β, L, T, cut, ob, ord, seed, hull⟩ := gen
  have sub : M.MemberSubset V X := fun x hx => (cut.1 x hx).1
  have it' := it.initial_l Z ⟨a, a, oa, oa, fun _ h => h, lx, lx, cut⟩ st.index
  obtain_dep ⟨s, m, xc, vc⟩ := it'.critical_hull_l Z hw sub ob ord seed hull
  have cv : Ra_cut_d V X V := ⟨fun i hi => ⟨sub i hi, hi⟩, fun _ _ hi => hi⟩
  have generated : Ra_generated_d k ω V X κ p := ⟨V, β, L, T, cv, ob, ord, seed, hull⟩
  exact generated.core_small_l C hw st.ordinal wk (dj_core_of_single_l Z (.inr ⟨s, m, xc⟩))
    (dj_core_of_single_l Z (.inr ⟨s, m, vc⟩)) st.ordinal (fun _ h => .inl h)

end YesMetaZFC.SetTheory.InnerModel
