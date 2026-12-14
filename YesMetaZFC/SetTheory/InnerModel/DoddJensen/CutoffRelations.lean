import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowersComplete
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffReflection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

/-! # 极限层和核心模型在临界点二元关系上的一致性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

namespace Dj_cutoff_d
variable {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (cut : Dj_cutoff_d k ω d.val U V b Y)
include hw wk card cut

omit hw wk card cut in
theoremₛ member_l {κ x} (h : Dj_cutoff_d k ω κ U V b Y) (xy : M.mem x Y) :
    ∃ T, M.TransitiveSet T ∧ Dj_small_d k ω κ T ∧ M.mem x T := by
  obtain_dep ⟨c, cb, T, lt, xt⟩ := (ja_limit_l K h.limit h.layer x).mp xy
  exact ⟨T, ja_value_trans_l K lt, h.before c cb T lt, xt⟩

omit hw wk card cut in
theoremₛ inner_l .. (h xy) : Dj_core_d k ω x := by
  obtain_dep ⟨_, _, sm, xt⟩ := h.member_l C xy
  exact sm.1.transitive_l Z xt

/-- 先在原层取配对单射。它本身在 K 中，故可在 K 中编码，在层内解码。 -/
theoremₛ relation_l {R Q} (sq : M.IsCartesianProduct I Q d.val d.val)
    (sub : M.MemberSubset R Q) : M.mem R Y ↔ Dj_core_d k ω R := by
  refine ⟨fun ry => cut.inner_l C ry, fun cr => ?_⟩
  have st := cut.iterable.stage_l Z
  obtain_dep ⟨X, f, xy, fy, prod, inj⟩ :=
    ja_square_into_l Z hw cut.limit.1 cut.layer st.limit_l st.index
  have eq := Z.1.eq_of_same_members X Q fun z => (prod z).trans (sq z).symm
  subst X
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => f), fun _ => R⟩
  have enc i : φ.denote ρ i ↔ ∃ p, M.mem p R ∧ Rd_entry_d p i f := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨S, cs, sep⟩ := d.property.sep_l Z hw φ ρ (Fin.cases cr (fun _ => cut.inner_l C fy))
  have sy := (cut.power_l C hw wk card (fun i si => ((sep i).mp si).1)).mpr cs
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases S (fun _ => f), fun _ => S⟩
  have dec p : ψ.denote η p ↔ ∃ i, M.mem i S ∧ Rd_entry_d p i f := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T, ty, read⟩ := ja_separation_l Z cut.limit.1 cut.layer xy ψ η (Fin.cases sy (fun _ => fy))
  have same : T = R := by
    apply Z.1.eq_of_same_members
    intro p
    rw [read, dec]
    constructor
    · rintro ⟨_, i, si, pi⟩
      obtain_dep ⟨q, qr, qi⟩ := (enc i).mp ((sep i).mp si).2
      exact inj.2 q p i qi pi ▸ qr
    · intro pr
      obtain_dep ⟨i, ik, pi⟩ := inj.1.2.2 p (sub p pr)
      exact ⟨sub p pr, i, (sep i).mpr ⟨ik, (enc i).mpr ⟨p, pr, pi⟩⟩, pi⟩
  exact same ▸ ty

end Dj_cutoff_d

end YesMetaZFC.SetTheory.InnerModel
