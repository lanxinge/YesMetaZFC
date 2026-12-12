import YesMetaZFC.SetTheory.Card.Cofinality.NormalFunction
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength
import YesMetaZFC.SetTheory.Card.Aleph.Index
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 指定正则共尾度的第一个 Aleph 不动点 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Af_step_d / af_step_m (ω H x) in M using I :=
  ⟪∃ U a, Formula.satisfies_isOrdinal_iff(U) ∧ Formula.satisfies_isSuccessor_iff(a, U) ∧
    (∀ y, y ∈ U ↔ ∃ i b, Formula.satisfies_orderedPairMem_iff(i, b, H) ∧ y ∈ b) ∧
    Formula.satisfies_isAlephNumber_iff(ω, a, x)⟫

private set_predicate Af_fixed_d / af_fixed_m (ω κ a) in M using I :=
  ⟪Formula.satisfies_isAlephNumber_iff(ω, a, a) ∧ Formula.satisfies_isCofinality_iff(κ, a)⟫

/-- 让每个新 Aleph 的指标超过此前所有值。长度为 κ 的并对 Aleph 封闭，且共尾度恰为 κ。 -/
theorem ZFC.aleph_fixed_cf_l (Z : M.Models ZFC) {ω κ} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I κ) :
    ∃ Γ, M.IsOrdinal Γ ∧ M.IsAlephNumber I ω Γ Γ ∧ M.IsCofinality I κ Γ ∧
      ∀ a, M.mem a Γ → M.IsCofinality I κ a → ¬ M.IsAlephNumber I ω a a := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ko := reg.isCardinal.1
  let wc := ZF.omega_cardinal_l I h hw
  let φ : BinarySchema 1 := {code := closedₛ (af_step_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat H x : φ.denote ρ H x ↔ Af_step_d I ω H x := readₛ af_step_sat_l I h.1 ..
  have row {F i j x} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) (jx : M.PairMember I j x F) :
      ∃ R, M.IsRestrictionOf I R F j ∧ Af_step_d I ω R x :=
    (seq.2 j ((seq.1.2.2 j).mpr ⟨x, jx⟩) x jx).imp fun R r => ⟨r.1, (sat R x).mp r.2⟩
  have card {F i j x} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) (jx : M.PairMember I j x F) :
      M.IsCardinal I x := by
    obtain ⟨_, _, U, a, uo, au, _, ax⟩ := row seq jx
    balance [ZF.aleph_isCardinal, KP.successor_isOrdinal]
  obtain ⟨F, seq⟩ := ZFC.transfinite_dependent_choice_l I Z hw ko φ ρ (by
    intro i H _ hist
    obtain ⟨S, sr⟩ := ZF.exists_range_of_setFunction h I hist.1.2.1 hist.1.2.2
    obtain ⟨U, uu⟩ := KP.exists_union K S
    have uo := Structure.IsOrdinal.of_union K uu (fun b bs => ((sr b).mp bs).elim (fun j jb => (card hist jb).1))
    obtain ⟨a, ao, au⟩ := KP.ordinal_successor_l K uo
    obtain ⟨x, ax, _⟩ := ZF.aleph_existsUnique h I ω ao
    exact ⟨x, (sat H x).mpr ⟨U, a, uo, au, fun y => (uu y).trans ⟨fun ⟨b, bs, yb⟩ =>
      ((sr b).mp bs).elim fun j jb => ⟨j, b, jb, yb⟩, fun ⟨j, b, jb, yb⟩ => ⟨b, (sr b).mpr ⟨j, jb⟩, yb⟩⟩, ax⟩⟩)
  obtain ⟨S, sr⟩ := ZF.exists_range_of_setFunction h I seq.1.2.1 seq.1.2.2
  obtain ⟨B, bb⟩ := KP.exists_union K S
  have bo := Structure.IsOrdinal.of_union K bb (fun b bs => ((sr b).mp bs).elim (fun j jb => (card seq jb).1))
  have higher {i j x y} (ij : M.mem i j) (ix : M.PairMember I i x F) (jy : M.PairMember I j y F) :
      ∃ a, M.IsOrdinal a ∧ M.mem x a ∧ M.IsAlephNumber I ω a y := by
    obtain ⟨R, rr, U, a, uo, au, uu, ay⟩ := row seq jy
    have xu : M.MemberSubset x U := fun z zx => (uu z).mpr ⟨i, x, (rr.2 i x).mpr ⟨ij, ix⟩, zx⟩
    have xa : M.mem x a := by
      rcases KP.ordinal_trichotomy_l K (card seq ix).1 uo with eq | lt | gt
      · exact eq.symm ▸ au.predecessor_mem
      · exact (au x).mpr (Or.inl lt)
      · exact (KP.mem_irrefl_d K U (xu U gt)).elim
    exact ⟨a, KP.successor_isOrdinal K uo au, xa, ay⟩
  have inc {i j x y} (ij : M.mem i j) (ix : M.PairMember I i x F) (jy : M.PairMember I j y F) : M.mem x y := by
    obtain ⟨a, ao, xa, ay⟩ := higher ij ix jy
    exact (ZF.aleph_index_le_l I h wc ao ay).elim (fun eq => eq ▸ xa) ((card seq jy).1.transitive a · x xa)
  have inB {i x} (ix : M.PairMember I i x F) : M.mem x B := by
    obtain ⟨j, jk, ij⟩ := reg.isLimitOrdinal.2.2 i ((seq.1.2.2 i).mpr ⟨x, ix⟩)
    obtain ⟨y, jy⟩ := (seq.1.2.2 j).mp jk
    exact (bb x).mpr ⟨y, (sr y).mpr ⟨j, jy⟩, inc ij ix jy⟩
  have lim : M.IsLimitOrdinal B := ⟨bo, by
    obtain ⟨i, ik⟩ := reg.isLimitOrdinal.2.1
    exact ((seq.1.2.2 i).mp ik).imp fun _ ix => inB ix,
    fun x xb => by
      obtain ⟨y, ys, xy⟩ := (bb x).mp xb
      obtain ⟨j, jy⟩ := (sr y).mp ys
      exact ⟨y, inB jy, xy⟩⟩
  have cofinal : M.IsCofinalOrdinalSequence I F κ B :=
    ⟨lim, ⟨⟨seq.1, fun i _ a ia => (card seq ia).1⟩, fun i _ j _ ij a b ia jb => inc ij ia jb⟩,
      ⟨bo, ⟨seq.1, fun i _ a ia => (card seq ia).1⟩, S, sr, bb⟩, fun i _ x ix => inB ix⟩
  have cf := cf_regular_length_l I Z reg cofinal
  obtain ⟨C, ab, _⟩ := ZF.aleph_existsUnique h I ω bo
  have eq : B = C := (ZF.aleph_index_le_l I h wc bo ab).resolve_right (fun bc => by
    obtain ⟨_, fs, even⟩ := ZF.aleph_limit_cofinal_l I h wc lim ab
    obtain ⟨E, er⟩ := ZF.exists_range_of_setFunction h I fs.isSetFunctionFromTo.1 fs.isSetFunctionFromTo.2.1
    obtain ⟨a, ae, ba⟩ := ((fs.range_isCofinalSubset h.1 er).2.2 B).mp bc
    obtain ⟨d, da⟩ := (er a).mp ae
    obtain ⟨db, ade⟩ := (even d a).mp da
    obtain ⟨x, xs, dx⟩ := (bb d).mp db
    obtain ⟨i, ix⟩ := (sr x).mp xs
    obtain ⟨j, jk, ij⟩ := reg.isLimitOrdinal.2.2 i ((seq.1.2.2 i).mpr ⟨x, ix⟩)
    obtain ⟨y, jy⟩ := (seq.1.2.2 j).mp jk
    obtain ⟨t, to, xt, ty⟩ := higher ij ix jy
    have dt := to.transitive x xt d dx
    have ay := ZF.aleph_isIncreasingOnOrdinals h I wc d t (bo.mem db) to dt a y ade ty
    exact KP.mem_irrefl_d K B (bo.transitive y (inB jy) B ((bo.mem (inB jy)).transitive a ay B ba)))
  have fixed : M.IsAlephNumber I ω B B := eq.symm ▸ ab
  let ψ : UnarySchema 2 := {code := closedₛ (af_fixed_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let η := ρ.push κ
  have read a : ψ.denote η a ↔ Af_fixed_d I ω κ a := readₛ af_fixed_sat_l I h.1 ..
  obtain ⟨Γ, Γo, good, min⟩ := ZF.ordinal_min_l h ψ η bo ((read B).mpr ⟨fixed, cf⟩)
  exact ⟨Γ, Γo, ((read Γ).mp good).1, ((read Γ).mp good).2,
    fun a aΓ ca fix => min a aΓ ((read a).mpr ⟨fix, ca⟩)⟩

end YesMetaZFC.SetTheory
