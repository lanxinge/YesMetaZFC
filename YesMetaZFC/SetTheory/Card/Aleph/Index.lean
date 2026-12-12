import YesMetaZFC.SetTheory.Card.Aleph.Recursion
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # Aleph 枚举在已知上界以内无跳跃 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate al_above_d / al_above_m (ω μ i) in M using I :=
  ⟪∃ a, Formula.satisfies_isAlephNumber_iff(ω, i, a) ∧
    (Formula.satisfies_extensionalEq_iff_eq(μ, a) ∨ μ ∈ a)⟫

private set_predicate al_below_d / al_below_m (ω i) in M using I :=
  ⟪∃ a, Formula.satisfies_isAlephNumber_iff(ω, i, a) ∧ a ∈ i⟫

/-- 严格递增的 Aleph 枚举从不落在指标以下。 -/
theorem ZF.aleph_index_le_l (Z : M.Models ZF) {ω i a} (wc : M.IsCardinal I ω)
    (io : M.IsOrdinal i) (aleph : M.IsAlephNumber I ω i a) : i = a ∨ M.mem i a := by
  let K := ZF.modelsKP Z
  have ac := ZF.aleph_isCardinal Z I wc io aleph
  rcases KP.ordinal_trichotomy_l K io ac.1 with e | lt | gt
  · exact Or.inl e
  · exact Or.inr lt
  · exfalso
    let φ : UnarySchema 1 := {code := closedₛ (al_below_m (𝒞 := 𝒞) (.bound 1) .newest)}
    let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
    have sat j : φ.denote ρ j ↔ al_below_d I ω j := readₛ al_below_sat_l I Z.1 ..
    obtain ⟨j, jo, bad, min⟩ := ZF.ordinal_min_l Z φ ρ io ((sat i).mpr ⟨a, aleph, gt⟩)
    obtain ⟨b, jb, bj⟩ := (sat j).mp bad
    obtain ⟨c, bc, _⟩ := ZF.aleph_existsUnique Z I ω (jo.mem bj)
    exact min b bj ((sat b).mpr ⟨c, bc, ZF.aleph_isIncreasingOnOrdinals Z I wc
      b j (jo.mem bj) jo bj c b bc jb⟩)

/-- 取首个达到目标基数的 Aleph。连续性排除极限跳跃，基数后继排除后继跳跃。 -/
theorem ZF.aleph_index_below_l (Z : M.Models ZF) {ω μ γ ℓ} (wc : M.IsCardinal I ω)
    (mc : M.IsCardinal I μ) (wm : ω = μ ∨ M.mem ω μ) (go : M.IsOrdinal γ)
    (aleph : M.IsAlephNumber I ω γ ℓ) (below : M.mem μ ℓ) :
    ∃ i, M.mem i γ ∧ M.IsAlephNumber I ω i μ := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ (al_above_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push μ
  have sat i : φ.denote ρ i ↔ al_above_d I ω μ i := readₛ al_above_sat_l I Z.1 ..
  obtain ⟨i, io, hit, first⟩ := ZF.ordinal_min_l Z φ ρ go ((sat γ).mpr ⟨ℓ, aleph, Or.inr below⟩)
  have eq : M.IsAlephNumber I ω i μ := by
    obtain ⟨a, ia, e | ma⟩ := (sat i).mp hit
    · exact e.symm ▸ ia
    have ac := ZF.aleph_isCardinal Z I wc io ia
    exfalso
    rcases io.classify Z.1 with zero | ⟨j, jo, sj⟩ | lim
    · have aw := (ZF.aleph_zero_iff Z I zero).mp ia
      subst a
      exact wm.elim (fun e => KP.mem_irrefl_d K ω (e.symm ▸ ma))
        (fun h => KP.mem_irrefl_d K ω (wc.1.transitive μ ma ω h))
    · obtain ⟨b, jb, ab⟩ := (ZF.aleph_successor_cardinal_iff Z I wc jo sj).mp ia
      have bm : M.mem b μ := by
        rcases KP.ordinal_trichotomy_l K mc.1 (ZF.aleph_isCardinal Z I wc jo jb).1 with e | mb | bm
        · exact (first j sj.predecessor_mem ((sat j).mpr ⟨b, jb, Or.inl e⟩)).elim
        · exact (first j sj.predecessor_mem ((sat j).mpr ⟨b, jb, Or.inr mb⟩)).elim
        · exact bm
      exact (ab.2.2 μ mc bm).elim (fun e => KP.mem_irrefl_d K a (e.symm ▸ ma))
        (fun am => KP.mem_irrefl_d K a (ac.1.transitive μ ma a am))
    · obtain ⟨R, rr, un⟩ := (ZF.aleph_limit_iff Z I lim).mp ia
      obtain ⟨b, br, mb⟩ := (un μ).mp ma
      obtain ⟨j, ji, jb⟩ := (rr b).mp br
      exact first j ji ((sat j).mpr ⟨b, jb, Or.inr mb⟩)
  refine ⟨i, ?_, eq⟩
  rcases KP.ordinal_trichotomy_l K io go with e | lt | gt
  · obtain ⟨_, _, unique⟩ := ZF.aleph_existsUnique Z I ω go
    have ml := (unique μ (e ▸ eq)).trans (unique ℓ aleph).symm
    exact (KP.mem_irrefl_d K ℓ (ml ▸ below)).elim
  · exact lt
  · exact (first γ gt ((sat γ).mpr ⟨ℓ, aleph, Or.inr below⟩)).elim

/-- 极限指标处，较小的基数在 Aleph 值中共尾。 -/
theorem ZF.aleph_limit_cardinal_l (Z : M.Models ZF) {ω i a} (wc : M.IsCardinal I ω)
    (lim : M.IsLimitOrdinal i) (aleph : M.IsAlephNumber I ω i a) : M.IsLimitCardinal I a := by
  obtain ⟨R, rr, un⟩ := (ZF.aleph_limit_iff Z I lim).mp aleph
  have normal := ZF.aleph_isIncreasingOnOrdinals Z I wc
  refine ⟨ZF.aleph_isCardinal Z I wc lim.1 aleph, fun x xa => ?_⟩
  obtain ⟨b, br, xb⟩ := (un x).mp xa
  obtain ⟨j, ji, jb⟩ := (rr b).mp br
  exact ⟨b, normal j i (lim.1.mem ji) lim.1 ji b a jb aleph,
    ZF.aleph_isCardinal Z I wc (lim.1.mem ji) jb, xb⟩

end YesMetaZFC.SetTheory
