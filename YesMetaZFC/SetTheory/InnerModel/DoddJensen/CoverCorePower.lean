import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentRank
import YesMetaZFC.Model.SetTheory.ReducedPower.WellFounded

/-! # 用 K 的全部代表函数形成外部超幂
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U R c G p B S V : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw
open FilterZF

/-- 代表函数须在 K 中，等价类和商关系由背景构造。 -/
def Dj_core_power_d (l : M.Models KP) (ω κ X U R c G p B S : M.Domain) : Prop :=
  (∀ f, M.mem f G ↔ Dj_core_d l ω f ∧ Fn0_d κ X f) ∧ Rp_model_d (kp_pair_l l) κ X U R c G p B S

theoremₛ dj_function_space_l (ck : Dj_core_d k ω κ) (cx : Dj_core_d k ω X) :
    ∃ G, Dj_core_d k ω G ∧ ∀ f, M.mem f G ↔ Dj_core_d k ω f ∧ Fn0_d κ X f := by
  let d : D.Domain := ⟨κ, ck⟩
  let x : D.Domain := ⟨X, cx⟩
  have im := dj_core_inner_l Z ω
  obtainₛ G, space := ⟪d ⟶ x⟫ using J via W
  refine ⟨G.val, G.property, fun f => ⟨fun fg => ?_, fun h => ?_⟩⟩
  · let a : D.Domain := ⟨f, G.property.transitive_l Z fg⟩
    exact ⟨a.property, fn0_of_function_l k (KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full
      ((space a).mp fg))⟩
  · exact (space ⟨f, h.1⟩).mpr (dj_function_read_l Z hw h.2)

theoremₛ dj_core_power_exists_l (ck cx)
    (ne : ∃ x, M.mem x X) (base : Base_d κ U) (R : M.Domain) :
    ∃ c G p B S, Dj_core_power_d k ω κ X U R c G p B S := by
  obtain_dep ⟨G, _, space⟩ := dj_function_space_l Z hw ck cx
  obtain_dep ⟨x, xx⟩ := ne
  let a : D.Domain := ⟨x, cx.transitive_l Z xx⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨f, fn, _⟩ := ZF.exists_constantFunction W J (source := ⟨κ, ck⟩) (target := ⟨X, cx⟩) (value := a) xx
  have fg := (space f.val).mpr ⟨f.property,
    fn0_of_function_l k (KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full fn)⟩
  obtain_dep ⟨c, p, B, S, m⟩ := rp_model_exists_l I Z base (fun t ht => ((space t).mp ht).2) ⟨_, fg⟩ R
  exact ⟨c, G, p, B, S, space, m⟩

theoremₛ dj_core_field_l {P} (ck) (pow : Dj_power_d k ω κ P) : Field_d κ P := by
  have form (T : M.Domain) (ct : Dj_core_d k ω T) (sub : M.MemberSubset T κ) :=
    (pow T).mpr ⟨sub, ct⟩
  refine ⟨fun x xp => ((pow x).mp xp).1, form κ ck (fun _ h => h), ?_, ?_⟩
  · intro x xp
    let φ : Delta0UnarySchema 1 := {code := closedₛ .neg (.mem .newest (.bound 1)), delta0 := deltaₛ .neg (.mem ..)}
    obtain_dep ⟨T, ct, cut⟩ := ck.sep_l Z hw φ ⟨fun _ => x, fun _ => x⟩ (fun _ => ((pow x).mp xp).2)
    exact ⟨T, form T ct (fun i it => ((cut i).mp it).1), fun i => cut i⟩
  · intro x y xp yp
    let φ : Delta0UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem ..}
    obtain_dep ⟨T, ct, cut⟩ := ((pow x).mp xp).2.sep_l Z hw φ ⟨fun _ => y, fun _ => y⟩ (fun _ => ((pow y).mp yp).2)
    exact ⟨T, form T ct (fun i it => ((pow x).mp xp).1 i ((cut i).mp it).1), fun i => cut i⟩

theoremₛ Dj_lift_d.core_filter_l {μ δ τ η H j A Q} {Φ}
    (h : Dj_lift_d k ω μ δ κ τ η H j A Φ) (u : Ed_filter_d I j κ κ U)
    (agree : Dj_agree_d k ω κ Q A) :
    ∃ P V, Dj_power_d k ω κ P ∧ Rel_ultra_d κ P V ∧ Ra_cut_d U P V := by
  have ck := dj_core_ordinal_l Z (ω := ω) κ h.limit.1
  obtain_dep ⟨P, _, pow⟩ := dj_core_power_l Z hw ck
  obtain_dep ⟨U', eu, ultra⟩ := h.toDj_hull_map_d.measure_l Z hw
  obtain rfl := ed_filter_unique_l I Z.1 eu u
  have sub : M.MemberSubset P H := fun x xp =>
    h.subLevel x (agree x ((pow x).mp xp).2 (.inl ((pow x).mp xp).1))
  obtain_dep ⟨V, filt, cut⟩ := ultra.restrict_l k sub (dj_core_field_l Z hw ck pow)
  exact ⟨P, V, pow, filt, ra_cut_iff_l.mpr cut⟩

end YesMetaZFC.SetTheory.InnerModel
