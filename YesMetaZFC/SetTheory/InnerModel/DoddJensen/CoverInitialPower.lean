import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCapture
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenability
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGCH
import YesMetaZFC.SetTheory.Card.Properties.LimitPower

/-! # 在首个可能遗漏处以下同时收进幂集与二元关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC) (hw : M.IsOmega ω)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (hd : M.IsHartogsNumber I δ μ) (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
local_alias "r" => (⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩ : D.Domain)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)

include hw hd h

namespace Dj_lift_d

/-- δ 以下的 K 幂集界反射为 κ 以下的界。 -/
theoremₛ pull_power_l {S P} (ss : Rd_entry_d S.val S.val j)
    (pt : ∀ x, M.mem x S.val → Rd_entry_d x x j)
    (low : ∀ Q, M.IsCartesianProduct I Q δ δ → M.MemberSubset S.val δ ∨ M.MemberSubset S.val Q)
    (pow : D.IsPowerSetOf P S) (small : ∃ i, D.mem i d ∧ D.CardinalLessOrEqual J P i) :
    (∀ x, M.MemberSubset x S.val → Dj_core_d k ω x → M.mem x A) ∧
      ∃ i, D.mem i r ∧ D.CardinalLessOrEqual J P i := by
  have read : Dj_power_d k ω S.val P.val := by
    intro x
    constructor
    · intro xp
      let u : D.Domain := ⟨x, P.property.transitive_l Z xp⟩
      exact ⟨fun z zx => (pow u).mp xp ⟨z, u.property.transitive_l Z zx⟩ zx, u.property⟩
    · rintro ⟨sub, cx⟩
      exact (pow ⟨x, cx⟩).mpr (fun z zx => sub z.val zx)
  obtain_dep ⟨i, id', pi⟩ := small
  obtain_dep ⟨inA, v, vk, sm⟩ := h.capture_power_l Z hw hd ss pt low read
    ⟨i.val, id', dj_core_small_l Z hw (a := P) (d := i) pi⟩
  let u : D.Domain := ⟨v, dj_core_ordinal_l Z v (h.limit.1.mem vk)⟩
  exact ⟨fun x sub cx => inA x ((read x).mpr ⟨sub, cx⟩), u, vk, dj_small_core_l Z hw (a := P) (d := u) sm⟩

theoremₛ below_power_l (no : ¬ Im_measurable_d Z)
    {v} (ov : D.IsOrdinal v) (wv : M.mem ω v.val) (vk : D.MemberSubset v r)
    (gap : ∀ q, D.mem q v → D.IsCardinal J q → ¬ D.IsHartogsNumber J d q)
    {a} (av : D.mem a v) :
    (∀ P, D.IsPowerSetOf P a → ∃ i, D.mem i r ∧ D.CardinalLessOrEqual J P i) ∧
    ∀ Q, M.IsCartesianProduct I Q a.val a.val → Dj_agree_d k ω a.val Q A := by
  have im := dj_core_inner_l Z ω
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wv' : D.mem w v := Eq.mpr (congrArg (fun x => M.mem x v.val) eq) wv
  obtain_dep ⟨q, qv, inf, aq, _⟩ := ZF.common_cardinal_l J W ov wv' av av
  have qd : D.mem q d := hd.1.transitive κ h.upper q.val (vk q qv)
  have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have small {S T : D.Domain} (sq : D.CardinalLessOrEqual J S q) (power : D.IsPowerSetOf T S) :=
    (dj_core_gch_l C hw no).below_l J W wo card inf qd (gap q qv inf.1) sq power
  have ak : M.mem a.val κ := vk a av
  have ad := hd.1.transitive κ h.upper a.val ak
  have low {T} (power : D.IsPowerSetOf T a) := h.pull_power_l C hw hd (h.fixed _ ak)
    (fun i ia => h.fixed i (h.limit.1.transitive _ ak i ia)) (fun _ _ => .inl (hd.1.transitive _ ad))
    power (small aq power)
  refine ⟨fun _ p => (low p).2, ?_⟩
  intro Q sq
  obtainₛ S, prod := ⟪a ×ₖ a⟫ via l
  have raw := Model.Forcing.Internal.image_product_l (hEM := l.1) (hPM := KP.exists_pair l)
    (hEN := Z.1) (hPN := KP.exists_pair k) Subtype.val im.inj im.full prod
  have same : Q = S.val := Z.1.eq_of_same_members _ _ fun z => (sq z).trans (raw z).symm
  subst Q
  obtainₛ T, pt := ⟪𝒫(S)⟫ via W
  obtain ⟨ss, fix⟩ := h.fixed_square_l Z hw ak raw
  have loc (Q : M.Domain) (rel : M.IsCartesianProduct I Q δ δ) : M.MemberSubset S.val Q := by
    intro p ps
    obtain_dep ⟨x, xa, y, ya, tag⟩ := (raw p).mp ps
    exact (rel p).mpr ⟨x, hd.1.transitive _ ad x xa, y, hd.1.transitive _ ad y ya, tag⟩
  have sub := h.pull_power_l C hw hd ss fix (fun Q q => .inr (loc Q q)) pt
    (small (ZF.infinite_product_l J W wo inf aq aq prod) pt)
  obtainₛ E, pe := ⟪𝒫(a)⟫ via W
  exact fun x cx kind => kind.elim (fun xa => (low pe).1 x xa cx) (fun xs => sub.1 x xs cx)

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
