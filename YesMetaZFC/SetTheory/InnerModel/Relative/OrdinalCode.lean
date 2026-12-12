import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Choice
import YesMetaZFC.SetTheory.Collapse.RelationMap
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 相对构造类中用序数子集编码传递集

在原相对模型内把传递集的隶属关系搬到一个序数上。用普通 L 中的序数枚举
把二元关系化为序数子集。任何包含这个子集的传递相对模型都能解码并恢复原集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theorem wc_pullback_l (Z : M.Models ZF) {a T f : M.Domain} (tr : M.TransitiveSet T)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a T) :
    ∃ R, M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R a ∧ Wc_map_d a R T f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let η : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  obtain_dep ⟨R, rel, graph⟩ := ZF.exists_setRelationOn_of_denote Z I
    (BinarySchema.transportedOrdinalMembership kpair_convention_l) η a
  have read i j : Rd_entry_d i j R ↔ M.mem i a ∧ M.mem j a ∧
      ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d j y f ∧ M.mem x y :=
    (graph i j).trans (and_congr_right fun _ => and_congr_right fun _ =>
      Formula.denote_transportedOrdinalMembership_iff I η i j)
  have fn := bij.1.1
  refine ⟨R, rel, tr, fn0_of_function_l k fn, bij.2, fun i ia x _ ix y yt => ⟨?_, ?_⟩⟩
  · intro yx
    obtain_dep ⟨j, ja, jy⟩ := bij.2 y yt
    exact ⟨j, ja, (read j i).mpr ⟨ja, ia, y, x, jy, ix, yx⟩, jy⟩
  · rintro ⟨j, _, ji, jy⟩
    obtain_dep ⟨_, _, u, v, ju, iv, uv⟩ := (read j i).mp ji
    exact fn.1.2 j u y ju jy ▸ fn.1.2 i v x iv ix ▸ uv

private theorem wc_image_l (Z : Extensional M) (W : Extensional N) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {a R T f : M.Domain} (h : Wc_map_d a R T f) : Wc_map_d (e a) (e R) (e T) (e f) := by
  let η : Env M 4 := ⟨Fin.cases a (Fin.cases R (Fin.cases T (fun _ => f))), fun _ => f⟩
  let φ := wc_map_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have out := delta0_image_l e ei full (φ := φ) (wc_map_delta_l ..) η
  exact (wc_map_sat_l W (image_env_l e η) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    (out.mp ((wc_map_sat_l Z η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h))

namespace Relative
variable (Z : M.Models ZF) {S : M.Domain} (tr : M.TransitiveSet S)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
local_alias "L₀" => l_model_l K
local_alias "Nₛ" => la_model_l S K

include Z tr in
theorem la_collapse_l {a R T f : M.Domain} (ha : La_d S a) (hr : La_d S R)
    (h : Wc_map_d a R T f) : La_d S T := by
  let W := la_model_zf_l S Z tr
  let e : Nₛ.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K tr
  have wf : Wf_rel_d (M := Nₛ) ⟨a, ha⟩ ⟨R, hr⟩ :=
    image_wf_reflect_l e full (h.well_founded_l k)
  obtain_dep ⟨B, g, iso⟩ := wc_map_exists_l W wf
  exact (Wc_map_d.unique_l Z (wc_image_l W.1 Z.1 e ei full iso) h) ▸ B.property

/-- 只在 L 中选择序数对的枚举，因而同一张表在每个相对模型中可用。 -/
private theorem l_square_enum_l {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ b P g, M.IsOrdinal b ∧ M.IsCartesianProduct I P a a ∧ L_d P ∧ L_d g ∧
      M.IsSetBijectionFromTo I g b P := by
  let W := l_model_zf_l Z
  let l := ZF.modelsKP W
  let e : L₀.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (x : L₀.Domain) y : M.mem y (e x) ↔ ∃ b, L₀.mem b x ∧ e b = y :=
    ⟨fun h => ⟨⟨y, l_transitive_l K x.property h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
  let u : L₀.Domain := ⟨a, l_ordinal_l K oa⟩
  obtain_dep ⟨P, prod⟩ := ZF.exists_cartesianProduct W (kp_pair_l l) u u
  obtain_dep ⟨b, cb, g, bij⟩ := ZFC.cardinal_rep_l (kp_pair_l l) (l_model_zfc_l Z) P
  exact ⟨e b, e P, e g, (KP.kp_ord_image_l l k e ei full).mp cb.1,
    image_product_l e ei full prod, P.property, g.property, KP.kp_bijection_image_l l k e ei full bij⟩

include Z tr in
private theorem la_relation_code_l {a R : M.Domain} (oa : M.IsOrdinal a) (hr : La_d S R)
    (rel : M.IsSetRelationOn I R a) :
    ∃ b C, M.IsOrdinal b ∧ M.MemberSubset C b ∧ La_d S C ∧
      ∀ B, M.TransitiveSet B → La_d B C → La_d B R := by
  obtain_dep ⟨b, P, g, ob, prod, pl, gl, bij⟩ := l_square_enum_l Z oa
  have sub : M.MemberSubset R P := by
    intro p pr
    obtain_dep ⟨i, j, pair⟩ := rel.1 p pr
    obtain ⟨ia, ja⟩ := rel.2 i j ⟨p, pair, pr⟩
    exact (prod p).mpr ⟨i, ia, j, ja, pair⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases R (fun _ => g), fun _ => R⟩
  have sat i : φ.toUnarySchema.denote η i ↔ ∃ p, M.mem p R ∧ Rd_entry_d i p g := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C, cs, cut⟩ := la_separation_l S K tr φ η (Fin.cases hr (fun _ => la_of_l_l Z tr gl))
    (la_ordinal_l S K tr ob)
  refine ⟨b, C, ob, fun i hi => ((cut i).mp hi).1, cs, fun B tb cb => ?_⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => g), fun _ => C⟩
  have test p : ψ.toUnarySchema.denote ρ p ↔ ∃ i, M.mem i C ∧ Rd_entry_d i p g := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨Q, qb, read⟩ := la_separation_l B K tb ψ ρ (Fin.cases cb (fun _ => la_of_l_l Z tb gl))
    (la_of_l_l Z tb pl)
  have eq : Q = R := by
    apply Z.1.eq_of_same_members
    intro p
    refine (read p).trans ⟨fun h => ?_, fun pr => ?_⟩
    · obtain_dep ⟨i, ic, ip⟩ := (test p).mp h.2
      obtain_dep ⟨q, qr, iq⟩ := (sat i).mp ((cut i).mp ic).2
      exact bij.1.1.1.2 i q p iq ip ▸ qr
    · obtain_dep ⟨i, ib, ip⟩ := bij.2 p (sub p pr)
      exact ⟨sub p pr, (test p).mpr ⟨i, (cut i).mpr ⟨ib, (sat i).mpr ⟨p, pr, ip⟩⟩, ip⟩⟩
  exact eq ▸ qb

include tr in
/-- 编码本身仍在原相对模型内，解码只要求种子传递。 -/
theorem la_ordinal_code_l (base : Nₛ.Models ZFC) {T : M.Domain} (ht : La_d S T) (tt : M.TransitiveSet T) :
    ∃ b C, M.IsOrdinal b ∧ M.MemberSubset C b ∧ La_d S C ∧
      ∀ B, M.TransitiveSet B → La_d B C → La_d B T := by
  let W := ZFC.models_zf_l base
  let l := ZF.modelsKP W
  let e : Nₛ.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K tr
  let t : Nₛ.Domain := ⟨T, ht⟩
  have tt₀ : Nₛ.TransitiveSet t := fun x hx y hy => tt (e x) hx (e y) hy
  obtain_dep ⟨a, ca, f, bij⟩ := ZFC.cardinal_rep_l (kp_pair_l l) base t
  obtain_dep ⟨R, rel, iso⟩ := wc_pullback_l W tt₀ bij
  have rel' : M.IsSetRelationOn I (e R) (e a) := by
    refine ⟨fun p pr => ?_, fun i j ij => ?_⟩
    · obtain ⟨p₀, hp, rfl⟩ := (full R p).mp pr
      obtain_dep ⟨u, v, pair⟩ := rel.1 p₀ hp
      exact ⟨e u, e v, image_kpair_l e full pair⟩
    · obtain ⟨u, v, rfl, rfl, uv⟩ := KP.kp_edge_reflect_l l k e ei full rel.1 ij
      exact ⟨(rel.2 u v uv).1, (rel.2 u v uv).2⟩
  have oa := (KP.kp_ord_image_l l k e ei full).mp ca.1
  obtain_dep ⟨b, C, ob, cb, cs, recover⟩ := la_relation_code_l Z tr oa R.property rel'
  exact ⟨b, C, ob, cb, cs, fun B tb h => la_collapse_l Z tb
    (la_ordinal_l B K tb oa) (recover B tb h) (wc_image_l W.1 Z.1 e ei full iso)⟩

end Relative
end YesMetaZFC.SetTheory.InnerModel
