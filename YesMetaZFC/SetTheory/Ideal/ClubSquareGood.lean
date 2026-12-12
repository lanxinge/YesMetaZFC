import YesMetaZFC.SetTheory.Ideal.ClubSquareRun
import YesMetaZFC.SetTheory.Ideal.ClubLimits

/-! # Shelah 引理 4.4 的相容初段判据 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_shelah_good_d / oc_shelah_good_m (F α C) in M using I :=
  ⟪Oc_club_d(α,C) ∧ ∀ β ∈ α, Oc_acc_d(C,β) →
    ∃ D, Formula.satisfies_orderedPairMem_iff(β,D,F) ∧ Oc_club_d(β,D) ∧
      ∀ x, x ∈ D ↔ x ∈ C ∧ x ∈ β⟫

/-- 共尾处已有的相容初段足以保证整个候选闭集的累积点相容。 -/
theorem oc_shelah_good_l {F α C} (ao : M.IsOrdinal α) (club : Oc_club_d α C)
    (stem : ∀ x, M.mem x α → ∃ β D, M.mem β α ∧ M.mem x β ∧
      M.PairMember I β D F ∧ Oc_shelah_good_d I F β D ∧
        ∀ y, M.mem y D ↔ M.mem y C ∧ M.mem y β) :
    Oc_shelah_good_d I F α C := by
  refine ⟨club,?_⟩
  intro β bα acc
  obtain ⟨γ,E,gα,bg,gE,good,cut⟩ := stem β bα
  have bo := ao.mem bα
  have smaller : Oc_acc_d E β :=
    ⟨acc.1.imp fun y h => ⟨h.1,(cut y).mpr ⟨h.2,(ao.mem gα).transitive β bg y h.1⟩⟩,
      fun y yβ => (acc.2 y yβ).imp fun z h =>
        ⟨h.1,h.2.1,(cut z).mpr ⟨h.2.2,(ao.mem gα).transitive β bg z h.1⟩⟩⟩
  obtain ⟨D,bD,dc,trace⟩ := good.2 β bg smaller
  exact ⟨D,bD,dc,fun x => (trace x).trans
    ⟨fun ⟨xe,xb⟩ => ⟨((cut x).mp xe).1,xb⟩,
      fun ⟨xc,xb⟩ => ⟨(cut x).mpr ⟨xc,(ao.mem gα).transitive β bg x xb⟩,xb⟩⟩⟩

/-- 若一条 club 上的非例外候选已经严格相容，原文的例外运算就是这条 club 上的并。 -/
theorem oc_shelah_blend_union_l (Z : M.Models ZF) {ω χ α b T F C W}
    (hw : M.IsOmega ω) (wχ : M.mem ω χ) (cf : M.IsCofinality I χ b)
    (wf : Oc_club_d b W)
    (row : Oc_shelah_blend_d I ω χ α b T F C)
    (entries : ∀ β, M.mem β W → M.mem β T ∧ ¬ Oc_shelah_exception_d I ω χ β ∧
      ∃ D, M.PairMember I β D F ∧ M.MemberSubset D β)
    (mono : ∀ β γ D E, M.mem β W → M.mem γ W → M.mem β γ →
      M.PairMember I β D F → M.PairMember I γ E F → M.MemberSubset D E) :
    ∀ x, M.mem x C ↔ M.mem x α ∧
      (¬ M.mem x b ∨ ∃ β, M.mem β W ∧ ∃ D, M.PairMember I β D F ∧ M.mem x D) := by
  intro x
  refine (row x).trans (and_congr_right fun xα => or_congr Iff.rfl ⟨?_,?_⟩)
  · intro h
    obtain ⟨β,bw,_,_,D,bd,xd⟩ := h W wf
    exact ⟨β,bw,D,bd,xd⟩
  · intro h W' w'
    obtain ⟨β,bw,D,bd,xd⟩ := h
    have βb := wf.1.1 β bw
    obtain ⟨γ,γb,bγ,acc,acc'⟩ := oc_common_acc_l I Z hw wχ cf wf.1.1 w'.1.1 wf.2 w'.2 βb
    have γw := wf.1.2 γ γb acc
    obtain ⟨γt,ne,E,ge,sub⟩ := entries γ γw
    exact ⟨γ,w'.1.2 γ γb acc',γt,ne,E,ge,mono β γ D E bw γw bγ bd ge x xd⟩


/-- 若例外点以下的一个 club 上已经得到同一集合的各初段，例外值就是该初段。 -/
theorem oc_shelah_exception_cut_l (Z : M.Models ZF) {ω χ β T H B U W}
    (hw : M.IsOmega ω) (wχ : M.mem ω χ) (cf : M.IsCofinality I χ β)
    (club : Oc_club_d β W) (bl : Oc_shelah_blend_d I ω χ β β T H B)
    (entries : ∀ γ, M.mem γ W → M.mem γ T ∧ ¬ Oc_shelah_exception_d I ω χ γ ∧
      ∃ D, M.PairMember I γ D H ∧ ∀ x, M.mem x D ↔ M.mem x U ∧ M.mem x γ)
    (hf : M.IsSetFunction I H) :
    ∀ x, M.mem x B ↔ M.mem x U ∧ M.mem x β := by
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have bo := fc.isLimitOrdinal.1
  have mono γ δ D E (gw : M.mem γ W) (dw : M.mem δ W) (gd : M.mem γ δ)
      (gD : M.PairMember I γ D H) (dE : M.PairMember I δ E H) : M.MemberSubset D E := by
    obtain ⟨_,_,D',gD',dv⟩ := entries γ gw
    obtain ⟨_,_,E',dE',ev⟩ := entries δ dw
    have eq := hf.2 γ D D' gD gD'
    have e := hf.2 δ E E' dE dE'
    subst D' E'
    exact fun x xd => (ev x).mpr ⟨((dv x).mp xd).1,(bo.mem (club.1.1 δ dw)).transitive γ gd x ((dv x).mp xd).2⟩
  have union := oc_shelah_blend_union_l I Z hw wχ cf club bl
    (fun γ gw => by
      obtain ⟨gt,exc,D,gD,cut⟩ := entries γ gw
      exact ⟨gt,exc,D,gD,fun x xd => ((cut x).mp xd).2⟩) mono
  intro x
  refine (union x).trans ⟨?_,?_⟩
  · rintro ⟨xb,h | ⟨γ,gw,D,gD,xd⟩⟩
    · exact (h xb).elim
    · obtain ⟨_,_,E,gE,cut⟩ := entries γ gw
      exact ⟨((cut x).mp (hf.2 γ D E gD gE ▸ xd)).1,xb⟩
  · rintro ⟨xu,xb⟩
    obtain ⟨γ,gw,xg⟩ := club.2 x xb
    obtain ⟨_,_,D,gD,cut⟩ := entries γ gw
    exact ⟨xb,Or.inr ⟨γ,gw,D,gD,(cut x).mpr ⟨xu,xg⟩⟩⟩
end YesMetaZFC.SetTheory.Ideal
