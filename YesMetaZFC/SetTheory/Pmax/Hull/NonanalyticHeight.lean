import YesMetaZFC.SetTheory.Pmax.Hull.CountableProjection
import YesMetaZFC.SetTheory.Descriptive.Projective.Strict
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! # 由一个精确非解析投影确定大坍塌的高度 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 一份固定的余解析对角集已经足够作为高度检验。 -/
theorem mh_height_test_exists_l {ω B A J : M.Domain} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (cA : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J) :
    ∃ D, Coan_d I ω A B J D ∧ ¬ An_d I ω A B J D := by
  obtain ⟨o,⟨z,hz,zo⟩,oω⟩ := hB.1.exists_ordinalOne_mem
  obtain ⟨_,D,_,_,co,no,_⟩ := projective_nonselfdual_l I Z hB hA cA hJ oω ⟨z,zo.predecessor_mem⟩
  exact ⟨D,(pp_one_l I Z hB.1 hA ⟨z,hz,zo⟩).mp co,fun h => no ((ps_one_l I Z hB.1 hA ⟨z,hz,zo⟩).mpr h)⟩

/-- 若传递大壳遗漏一个背景可数序数，由壳内序数界住大小的标号集就有自然数枚举。
    精确投影就有解析码，与同一个实际集合的非解析性矛盾。 -/
theorem mh_nonanalytic_height_l {ω Ω N γ Γ Y F T B A J D : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (trN : M.TransitiveSet N) (γN : M.mem γ N) (oγ : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual I Γ γ)
    (pair : M.IsCartesianProduct I Y ω Γ) (words : Fseq_space_d I ω Y F)
    (hB : Baire_d I ω B) (hA : Fseq_space_d I ω ω A) (cA : M.CardinalLessOrEqual I A ω) (hJ : Npair_d I ω J)
    (exactProjection : ∀ x, M.mem x D ↔ Tp_projection_d I ω ω Y F T x) (no : ¬ An_d I ω A B J D) :
    M.MemberSubset Ω N := by
  intro ξ ξΩ
  apply Classical.byContradiction
  intro ξN
  have oξ := hΩ.1.mem ξΩ
  have sub : M.MemberSubset γ ξ := by
    rcases oγ.trichotomy Z.1 oξ (KP.difference_exists_d K) (KP.intersection_exists_d K γ ξ) with eq | lt | gt
    · exact Z.1.eq_of_same_members γ ξ eq ▸ fun _ h => h
    · exact oξ.transitive γ lt
    · exact (ξN (trN γ γN ξ gt)).elim
  obtain ⟨d,dd⟩ := small
  obtain ⟨e,inj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨f,ff⟩ := (hΩ.2 ξ oξ).mp ξΩ
  obtain ⟨k,kk⟩ := ZF.exists_compositionInjection Z I dd inj
  obtain ⟨g,gg⟩ := ZF.exists_compositionInjection Z I kk ff
  apply no
  by_cases ne : ∃ y, M.mem y Γ
  · obtain ⟨y₀,yΓ⟩ := ne
    let ρ : Env M 1 := ⟨fun _ => g,fun _ => ω⟩
    let φ : BinarySchema 1 := {
      code := closedₛ .disj (rd_entry0_m .newest (.bound 1) (.bound 2))
        (.neg (.existsE (rd_entry0_m .newest (.bound 2) (.bound 3)))) }
    have sat b y : φ.denote ρ b y ↔ Rd_entry_d y b g ∨ ¬ ∃ v, Rd_entry_d v b g := by
      simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,
        Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain ⟨h,fh,get⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := Γ) (fun b _ => by
      by_cases present : ∃ y, Rd_entry_d y b g
      · obtain ⟨y,yb⟩ := present
        exact ⟨y,gg.1.input_mem_of_pairMember yb,(sat b y).mpr (.inl yb)⟩
      · exact ⟨y₀,yΓ,(sat b y₀).mpr (.inr present)⟩)
    have onto y (hy : M.mem y Γ) : ∃ b, Rd_entry_d b y h := by
      obtain ⟨b,bω,yb⟩ := gg.1.2.2 y hy
      obtain ⟨v,_,bv⟩ := fh.2.2 b bω
      rcases (sat b v).mp (get b v bv) with vb | no
      · exact ⟨b,gg.2 v y b vb yb ▸ bv⟩
      · exact (no ⟨y,yb⟩).elim
    obtain ⟨E,an,proj⟩ := mh_countable_projection_l CM hw pair words hB hA cA hJ fh onto
    exact Z.1.eq_of_same_members E D (fun x => (proj x).trans (exactProjection x).symm) ▸ an
  · obtain ⟨z,hz,zω⟩ := hw.1.1
    obtain ⟨L,E,body,pr,an⟩ := an_tree_l I Z (B := B) (J := J) hw hA cA z
    have noE x (xe : M.mem x E) : False := by
      obtain ⟨_,y,u,_,ub,_,uL⟩ := (pr x).mp xe
      obtain ⟨v,rv⟩ := ZF.exists_restriction Z I u z
      have fv := rv.isSetFunctionFromTo ((hB.2 u).mp ub) (hw.transitive K z zω)
      exact hz v (((body u).mp uL).2 v ((hA v).mpr ⟨z,zω,fv⟩) ((ds_restrict_iff_l I fv ((hB.2 u).mp ub).1).mp rv))
    have noD x (xd : M.mem x D) : False := by
      obtain ⟨q,fq,_,_⟩ := (exactProjection x).mp xd
      obtain ⟨p,py,_⟩ := fq.2.2 z zω
      obtain ⟨_,_,y,hy,_⟩ := (pair p).mp py
      exact ne ⟨y,hy⟩
    exact Z.1.eq_of_same_members E D (fun x => iff_of_false (noE x) (noD x)) ▸ an

end YesMetaZFC.SetTheory.Pmax
