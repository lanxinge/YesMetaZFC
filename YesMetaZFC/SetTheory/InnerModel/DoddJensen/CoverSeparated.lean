import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStationary
import YesMetaZFC.SetTheory.Card.PowerBound

/-! # 在 K 的强极限点上，分离族没有 K 内的同基数覆盖

若有覆盖，先在 K 中给它编号。小族所用的编号有统一上界，
于是每个点的成员模式属于 K 中某个小幂集。平稳分离迫使这些模式互异。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ T Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
open Ideal
include hw

private set_predicate Dj_pattern_d / dj_pattern_m (Y f γ a p) in M :=
  ⟪∀ X ∈ Y, ∀ i ∈ γ, rd_entry0_sat_l(X,i,f) → (a ∈ X ↔ i ∈ p)⟫

private theoremₛ dj_pattern_l {d} (reg : M.IsRegularCardinal I d.val)
    (strong : D.IsStrongLimitCardinal J d) (md : M.mem μ d.val)
    (sm : M.CardinalLessOrEqual I T μ) (sub : M.MemberSubset T Y) (sy : Dj_small_d k ω d.val Y) :
    ∃ β g, M.mem β d.val ∧ M.IsSetFunctionFromTo I g d.val β ∧
      ∀ a b i, Rd_entry_d a i g → Rd_entry_d b i g → ∀ X, M.mem X T → (M.mem a X ↔ M.mem b X) := by
  obtain_dep ⟨cy, f, cf, fi⟩ := sy
  obtainₛ t, res := ⟪f ↾ T⟫ using I
  obtain_dep ⟨γ, gd, num⟩ := ZF.ord_range_bound_l I Z reg md sm (res.isSetFunctionFromTo fi.1 sub)
  let a : D.Domain := ⟨γ, d.property.transitive_l Z gd⟩
  obtainₛ P, pow := ⟪𝒫(a)⟫ via W
  obtain_dep ⟨β, bd, h, hi⟩ := ZF.ordinal_small_bound_l J W strong.1.1 (strong.2 a gd P pow)
  have im := dj_core_inner_l Z ω
  have hi' := KP.kp_injection_image_l l k Subtype.val im.inj im.full hi
  let φ : BinarySchema 3 := {
    code := closedₛ dj_pattern_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  let ρ : Env M 3 := ⟨fun i => [Y,f,γ].get i, fun _ => γ⟩
  have read x p : φ.denote ρ x p ↔ Dj_pattern_d Y f γ x p := readₛ dj_pattern_sat_l Z.1 ..
  have total x (xd : M.mem x d.val) : ∃ p, M.mem p P.val ∧ φ.denote ρ x p := by
    let ψ : Delta0UnarySchema 3 := {
      code := closedₛ Formula.existsMem (.bound 1) (.conj (rd_entry0_m .newest (.bound 1) (.bound 3))
        (.mem (.bound 4) .newest))
      delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)) }
    let η : Env M 3 := ⟨fun i => [Y,f,x].get i, fun _ => γ⟩
    obtain_dep ⟨p, cp, sep⟩ := a.property.sep_l Z hw ψ η
      (Fin.cases cy (Fin.cases cf (Fin.cases (d.property.transitive_l Z xd) (fun i => i.elim0))))
    have test i : M.mem i p ↔ M.mem i γ ∧ ∃ X, M.mem X Y ∧ Rd_entry_d X i f ∧ M.mem x X := by
      refine (sep i).trans (and_congr_right fun _ => ?_)
      simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
      rfl
    refine ⟨p, (pow ⟨p, cp⟩).mpr (fun i ip => ((test i.val).mp ip).1), (read x p).mpr ?_⟩
    intro X xy i ig xi
    refine ⟨fun hx => (test i).mpr ⟨ig, X, xy, xi, hx⟩, fun ip => ?_⟩
    obtain_dep ⟨_, D', _, di, dx⟩ := (test i).mp ip
    exact fi.2 D' X i di xi ▸ dx
  obtain_dep ⟨p, fp, code⟩ := ZFC.uniformize_formula_l I C φ ρ total
  obtain_dep ⟨g, fg, comp⟩ := ZF.exists_compositionFunction Z I fp hi'.1
  refine ⟨β.val, g, bd, fg, fun a b i ai bi X xt => ?_⟩
  obtain_dep ⟨_, u, au, ui⟩ := (comp a i).mp ai
  obtain_dep ⟨_, v, bv, vi⟩ := (comp b i).mp bi
  obtain rfl := hi'.2 u v i ui vi
  obtain_dep ⟨j, jg, xj⟩ := num.2.2 X xt
  have edge := ((res.2 X j).mp xj).2
  exact ((read _ _).mp (code _ _ au) X (sub X xt) j jg edge).trans
    ((read _ _).mp (code _ _ bv) X (sub X xt) j jg edge).symm

theoremₛ dj_separating_uncovered_l {L} .. (reg strong md sm) (sep : Oc_separating_d ω d.val L T)
    (sub sy) : False := by
  obtain_dep ⟨β, g, bd, fg, law⟩ := dj_pattern_l C hw reg strong md sm sub sy
  obtain_dep ⟨S, stat, _, witness⟩ := sep
  obtainₛ f, res := ⟪g ↾ S⟫ using I
  have ff := res.isSetFunctionFromTo fg stat.1
  have small : M.CardinalLessOrEqual I S β := by
    refine ⟨f, ff, fun a b i ai bi => ?_⟩
    have same := law a b i ((res.2 a i).mp ai).2 ((res.2 b i).mp bi).2
    have ha := ff.input_mem_of_pairMember ai
    have hb := ff.input_mem_of_pairMember bi
    rcases reg.isCardinal.1.compare_eq_l Z.1 (stat.1 a ha) (stat.1 b hb) with eq | lt | gt
    · exact eq
    · obtain_dep ⟨F, fn, pos, no⟩ := witness b hb
      exact (no ⟨a, lt, fun j x jx => (same x (fn.bound_l jx).2).mpr (pos j x jx)⟩).elim
    · obtain_dep ⟨F, fn, pos, no⟩ := witness a ha
      exact (no ⟨b, gt, fun j x jx => (same x (fn.bound_l jx).2).mp (pos j x jx)⟩).elim
  obtain_dep ⟨_, bij⟩ := stat.full_l Z I reg
  obtain_dep ⟨_, inj⟩ := small
  exact ZF.cardinal_not_le_member_l I Z reg.isCardinal bd (ZF.exists_compositionInjection Z I bij.1 inj)

end YesMetaZFC.SetTheory.InnerModel
