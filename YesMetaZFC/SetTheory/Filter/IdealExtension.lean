import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension
import YesMetaZFC.SetTheory.Ideal.Syntax

/-! # 在理想正集的下降链上延拓超滤 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}}

private set_predicate Fi_avoid_base_d / fi_avoid_base_m (S J E) in M :=
  ⟪∃ A ∈ S, ∃ B ∈ J, ∀ x ∈ A, x ∉ B → x ∈ E⟫

/-- 下降链的每个成员删去一个理想小集，得到真滤基。 -/
theorem fi_ideal_chain_l (Z : M.Models ZFC) {ω X D J S} (hw : M.IsOmega ω) (hD : M.MemberSubset D X)
    (hJ : Id_base_d D J)
    (hS : ∀ A, M.mem A S → ∀ B, M.mem B S → M.MemberSubset A B ∨ M.MemberSubset B A)
    (hne : ∃ A, M.mem A S)
    (pos : ∀ A, M.mem A S → Id_pos_d D J A) :
    ∃ U, Maximal_d X U ∧ M.mem D U ∧ M.MemberSubset S U ∧ ∀ B, M.mem B J → ¬ M.mem B U := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h X
  let φ : UnarySchema 2 := {code := closedₛ (fi_avoid_base_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => S, fun _ => S⟩ : Env M 1).push J
  obtain ⟨F, hF⟩ := ZF.separation_exists_d h φ ρ P
  have read E : M.mem E F ↔ M.MemberSubset E X ∧ Fi_avoid_base_d S J E :=
    (hF E).trans (and_congr (hP E) (by exact readₛ fi_avoid_base_sat_l ..))
  obtain ⟨A, ha⟩ := hne
  obtain ⟨O, _, ho⟩ := hJ.2.1
  have hd := (read D).mpr ⟨hD, A, ha, O, ho, fun i hi _ => (pos A ha).1 i hi⟩
  have proper : Proper_d F := by
    intro E he
    obtain ⟨_, A, ha, B, hb, cover⟩ := (read E).mp he
    apply Classical.byContradiction
    intro hn
    exact (pos A ha).2 (hJ.2.2.1 B A hb (fun i hi =>
      Classical.byContradiction (fun hnb => hn ⟨i, cover i hi hnb⟩)))
  have filt : IsFilter_d X F := by
    refine ⟨fun E he => ((read E).mp he).1,
      (read X).mpr ⟨fun _ h => h, A, ha, O, ho, fun i hi _ => hD i ((pos A ha).1 i hi)⟩, ?_, ?_⟩
    · intro E T he sub ht
      obtain ⟨_, A, ha, B, hb, cover⟩ := (read E).mp he
      exact (read T).mpr ⟨ht, A, ha, B, hb, fun x hx h => sub x (cover x hx h)⟩
    · intro E T he ht
      obtain ⟨he, A, ha, B, hb, ce⟩ := (read E).mp he
      obtain ⟨_, A', ha', B', hb', ct⟩ := (read T).mp ht
      obtain ⟨C, hc, ca, ca'⟩ : ∃ C, M.mem C S ∧ M.MemberSubset C A ∧ M.MemberSubset C A' :=
        (hS A ha A' ha').elim (fun sub => ⟨A, ha, fun _ h => h, sub⟩) (fun sub => ⟨A', ha', sub, fun _ h => h⟩)
      obtain ⟨V, hv, hV⟩ := hJ.2.2.2 B B' hb hb'
      obtain ⟨U, hU⟩ := KP.intersection_exists_d K E T
      exact ⟨U, (read U).mpr ⟨fun x hx => he x ((hU x).mp hx).1, C, hc, V, hv, fun x hx hnv =>
        (hU x).mpr ⟨ce x (ca x hx) (fun h => hnv ((hV x).mpr (Or.inl h))),
          ct x (ca' x hx) (fun h => hnv ((hV x).mpr (Or.inr h)))⟩⟩,
        fun x hx => ((hU x).mp hx).1, fun x hx => ((hU x).mp hx).2⟩
  obtain ⟨U, hu, sub⟩ := uf_extend_l Z hw filt proper
  refine ⟨U, hu, sub D hd, fun T ht => sub T ((read T).mpr
    ⟨fun x hx => hD x ((pos T ht).1 x hx), T, ht, O, ho, fun _ hx _ => hx⟩), ?_⟩
  intro B hb hbu
  obtain ⟨C, hC⟩ := KP.difference_exists_d K B D
  have hcf := (read C).mpr ⟨fun x hx => hD x ((hC x).mp hx).1, A, ha, B, hb,
    fun x hx hnx => (hC x).mpr ⟨(pos A ha).1 x hx, hnx⟩⟩
  obtain ⟨E, heu, eb, ec⟩ := hu.1.2.2.2 B C hbu (sub C hcf)
  obtain ⟨x, hx⟩ := hu.2.1 E heu
  exact ((hC x).mp (ec x hx)).2 (eb x hx)

end YesMetaZFC.SetTheory.FilterZF
