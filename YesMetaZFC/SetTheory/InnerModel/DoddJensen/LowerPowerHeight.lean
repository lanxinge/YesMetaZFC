import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerCore
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubSlice
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # 低部幂集在同一 club 层上的首次出现

把每个 κ 子集的见证先缩至 κ 大，再迭代到固定的正则 λ。迭代不增加 κ 子集。
若低部有多于 κ 个这样的子集，则首次包含它们的层具有大于 κ 的共尾度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ θ F P : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ) (kl : M.mem κ θ)
  (reg : M.IsRegularCardinal I θ) (club : Oc_club_filter_d θ F)
  (power : Dj_lower_power_d k κ P) (big : ¬ M.CardinalLessOrEqual I P κ)

structure Dj_low_level_d (k : M.Models KP) (κ θ F P b B V : M.Domain) : Prop where
  limit : M.IsLimitOrdinal b
  high : Fc_high_d (kp_pair_l k) κ b
  level : Ja_value_d F b B
  cut : Ra_cut_d F B V
  iterable : Dj_iterable_d k θ B V
  power : Dj_lower_power_d k κ P
  subsets : ∀ x, M.mem x P ↔ M.MemberSubset x κ ∧ M.mem x B
  small : ∀ c, M.mem c b → ∀ T, Ja_value_d F c T →
    ∃ A, M.CardinalLessOrEqual (kp_pair_l k) A κ ∧
      ∀ x, M.MemberSubset x κ → M.mem x T → M.mem x A

private set_predicate Dj_at_low_d / dj_at_low_m (F b x) in M :=
  ⟪∃ X, Ja_value_d(F,b,X) ∧ x ∈ X⟫

private set_predicate Dj_low_all_d / dj_low_all_m (F P b) in M :=
  ⟪∃ X, Ja_value_d(F,b,X) ∧ P ⊆ X⟫

include hw inf kl reg club in
theorem dj_club_low_small_l {D X U x : M.Domain} (it : Dj_iterable_d k D X U)
    (xk : M.MemberSubset x κ) (low : Dj_lower_d k x) :
    ∃ a T A, M.IsOrdinal a ∧ Ja_value_d F a T ∧ M.mem θ T ∧ M.mem x T ∧ M.CardinalLessOrEqual I A κ ∧
      ∀ y, M.MemberSubset y κ → M.mem y T → M.mem y A := by
  have wl := ((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim
    (fun eq => eq.symm ▸ kl) (reg.isCardinal.1.transitive κ kl ω)
  obtain_dep ⟨E, B, V, H, p, rank, xb, xh⟩ := (dj_lower_iff_l Z it).mp low
  obtain_dep ⟨δ, L, W, _, _, kd, _, step, _⟩ := dj_compare_l Z inf.1.1 p p
  have xl := (step.low_rank_l Z (.inr rfl) rank x xh).mp xb
  obtain_dep ⟨d, A, R, m, kd', xa, s, q, ks, gen⟩ :=
    (step.iterable_l Z p).ordinal_subset_mouse_l Z hw kd xl xk
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have size := gen.2.2.2.bound_l C hw inf (ZF.infinite_insert_l I Z hw inf self (a := κ)
    (fun i => (ks i).trans (or_congr_right ⟨Z.1.eq_of_same_members i κ, fun e => e ▸ fun _ => Iff.rfl⟩)))
  obtain_dep ⟨T, _, move, _, _, a, oa, lt⟩ := m.2.1.regular_iterate_l C hw reg wl kl size club
  have test {y} (yk : M.MemberSubset y κ) := move.subsets_l Z
    (fun i hi => (m.2.1.stage_l Z).ordinal.transitive κ kd' i (yk i hi))
  exact ⟨a, T, A, oa, lt, move.stage_l.index, (test xk).mp xa, size, fun _ yk => (test yk).mpr⟩

include hw inf power big in
private theorem dj_low_high_l {b B : M.Domain} (lim : M.IsLimitOrdinal b) (lb : Ja_value_d F b B)
    (pb : M.MemberSubset P B) (small : ∀ c, M.mem c b → ∀ T, Ja_value_d F c T →
      ∃ A, M.CardinalLessOrEqual I A κ ∧ ∀ x, M.MemberSubset x κ → M.mem x T → M.mem x A) :
    Fc_high_d I κ b := by
  let φ : BinarySchema 1 := ⟨closedₛ dj_at_low_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have sat c x : φ.denote ρ c x ↔ Dj_at_low_d F c x := readₛ dj_at_low_sat_l ..
  apply Fc_high_d.of_bound_l I lim
  intro S sb sk
  rcases Structure.bounded_or_cofinalSubset Z lim sb with bound | cof
  · exact bound
  exfalso
  have fibers c (cs : M.mem c S) L (h : ∀ x, M.mem x L ↔ M.mem x P ∧ φ.denote ρ c x) :
      M.CardinalLessOrEqual I L κ := by
    obtain_dep ⟨T, lt⟩ := ja_value_exists_l K F c
    obtain_dep ⟨A, ⟨_, g⟩, into⟩ := small c (sb c cs) T lt
    have la : M.MemberSubset L A := by
      intro x xl
      obtain ⟨xp, test⟩ := (h x).mp xl
      obtain_dep ⟨Y, ly, xy⟩ := (sat c x).mp test
      exact into x ((power x).mp xp).1 (ja_value_unique_l K ly lt ▸ xy)
    obtain_dep ⟨_, f⟩ := ZF.exists_inclusionInjection Z I la
    exact ZF.exists_compositionInjection Z I f g
  have cover x (xp : M.mem x P) : ∃ c, M.mem c S ∧ φ.denote ρ c x := by
    obtain_dep ⟨d, db, T, lt, xt⟩ := (ja_limit_l K lim lb x).mp (pb x xp)
    obtain_dep ⟨c, cs, dc⟩ := (cof.2.2 d).mp db
    obtain_dep ⟨Y, ly⟩ := ja_value_exists_l K F c
    exact ⟨c, cs, (sat c x).mpr ⟨Y, ly, ja_value_mono_l K ((lim.1.mem (sb c cs)).transitive d dc) lt ly x xt⟩⟩
  obtain_dep ⟨Q, sq⟩ := KP.kprod_exists_l k κ κ
  obtain_dep ⟨_, pq⟩ := ZFC.cover_bound_l I C φ ρ sk sq fibers cover
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  obtain_dep ⟨_, qk⟩ := ZF.infinite_product_l I Z hw inf self self sq
  exact big (ZF.exists_compositionInjection Z I pq qk)

include hw inf kl reg club power big in
theorem dj_low_level_l {D X U : M.Domain} (it : Dj_iterable_d k D X U) :
    ∃ b B V, Dj_low_level_d k κ θ F P b B V := by
  have wl := ((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim
    (fun eq => eq.symm ▸ kl) (reg.isCardinal.1.transitive κ kl ω)
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtain_dep ⟨a, T, W, oa, lt, tw, it', read⟩ := dj_lower_h_stage_l C hw wl reg club hh it
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have test x (xk : M.MemberSubset x κ) := read x ((hh x).mpr
    (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal inf.1.1.transitive xk kl self))
  have pt : M.MemberSubset P T := fun x xp => (test x ((power x).mp xp).1).mpr ((power x).mp xp).2
  let φ : UnarySchema 2 := ⟨closedₛ dj_low_all_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => F), fun _ => P⟩
  have sat b : φ.denote ρ b ↔ Dj_low_all_d F P b := readₛ dj_low_all_sat_l ..
  have top := (sat a).mpr ⟨T, lt, pt⟩
  obtain_dep ⟨b, ob, hb, first⟩ := ZF.ordinal_min_l Z φ ρ oa top
  obtain_dep ⟨B, lb, pb⟩ := (sat b).mp hb
  have ba : M.MemberSubset b a := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact oa.transitive b lt
    · exact (first a gt top).elim
  have early x (xp : M.mem x P) : ∃ d Y A, M.mem d b ∧ Ja_value_d F d Y ∧ M.mem θ Y ∧ M.mem x Y ∧
      M.CardinalLessOrEqual I A κ ∧ ∀ y, M.MemberSubset y κ → M.mem y Y → M.mem y A := by
    obtain ⟨xk, low⟩ := (power x).mp xp
    obtain_dep ⟨d, Y, A, od, ly, ly', xy, size, sub⟩ := dj_club_low_small_l C hw inf kl reg club it xk low
    refine ⟨d, Y, A, ?_, ly, ly', xy, size, sub⟩
    have bad (bd : M.MemberSubset b d) : False := by
      have pa : M.MemberSubset P A := fun y yp => sub y ((power y).mp yp).1
        (ja_value_mono_l K bd lb ly y (pb y yp))
      obtain_dep ⟨_, p⟩ := ZF.exists_inclusionInjection Z I pa
      obtain_dep ⟨_, q⟩ := size
      exact big (ZF.exists_compositionInjection Z I p q)
    rcases KP.ordinal_trichotomy_l k od ob with eq | lt | gt
    · exact (bad (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (bad (od.transitive b gt)).elim
  have later c (cb : M.mem c b) L (ll : Ja_value_d F c L) :
      ∃ d A, M.mem d b ∧ M.mem c d ∧ M.CardinalLessOrEqual I A κ ∧
        ∀ x, M.MemberSubset x κ → M.mem x L → M.mem x A := by
    obtain_dep ⟨x, xp, nx⟩ : ∃ x, M.mem x P ∧ ¬ M.mem x L := Classical.byContradiction fun no =>
      first c cb ((sat c).mpr ⟨L, ll, fun x hx => Classical.byContradiction fun n => no ⟨x, hx, n⟩⟩)
    obtain_dep ⟨d, Y, A, db, ly, _, xy, size, sub⟩ := early x xp
    have cd : M.mem c d := by
      rcases ob.compare_eq_l Z.1 cb db with eq | lt | gt
      · subst d
        exact (nx (ja_value_unique_l K ly ll ▸ xy)).elim
      · exact lt
      · exact (nx (ja_value_mono_l K ((ob.mem cb).transitive d gt) ly ll x xy)).elim
    exact ⟨d, A, db, cd, size, fun y yk yl => sub y yk
      (ja_value_mono_l K ((ob.mem db).transitive c cd) ll ly y yl)⟩
  have sm c cb L ll := (later c cb L ll).elim fun _ t => t.imp fun _ h => h.2.2
  have lim : M.IsLimitOrdinal b := by
    obtain_dep ⟨d, _, _, db, _⟩ := early κ ((power κ).mpr ⟨fun _ h => h, dj_lower_ordinal_l Z inf.1.1⟩)
    refine ⟨ob, ⟨d, db⟩, ?_⟩
    intro c cb
    obtain_dep ⟨L, ll⟩ := ja_value_exists_l K F c
    obtain_dep ⟨d, _, db, cd, _⟩ := later c cb L ll
    exact ⟨d, db, cd⟩
  have bt := ja_value_mono_l K ba lb lt
  have all x : M.mem x P ↔ M.MemberSubset x κ ∧ M.mem x B :=
    ⟨fun xp => ⟨((power x).mp xp).1, pb x xp⟩, fun h =>
      (power x).mpr ⟨h.1, (test x h.1).mp (bt x h.2)⟩⟩
  obtain_dep ⟨V, cut⟩ := ra_cut_exists_l k F B
  have ll : M.mem θ B := by
    obtain_dep ⟨d, A, _, db, ly, la, _⟩ := early κ ((power κ).mpr
      ⟨fun _ h => h, dj_lower_ordinal_l Z inf.1.1⟩)
    exact ja_value_mono_l K (ob.transitive d db) ly lb θ la
  exact ⟨b, B, V, lim, dj_low_high_l C hw inf power big lim lb pb sm, lb, cut,
    it'.initial_l Z (dj_initial_of_cut_l Z ob oa ba lb lt cut tw) ll, power, all, sm⟩

end YesMetaZFC.SetTheory.InnerModel
