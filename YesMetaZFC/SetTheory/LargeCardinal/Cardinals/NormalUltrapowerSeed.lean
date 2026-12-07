import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 同一个正规测度给出的全部小集合种子

对实际单射 e:X→κ 和 A⊆X，取 ξ↦{x∈A:e(x)<ξ}。成员代表的指标回归，
正规性使它在大集上常值；e 的单射性随后使原代表常值。因而种子的全部
前驱恰好是 J″A。这包括真实 Vκ 枚举下的每个 A⊆Vκ，不输入覆盖结论。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def Nu_seed_d {κ : M.Domain} (A e : M.Domain) (f : Nu_rep_m I κ) : Prop :=
  ∀ ξ y, Rd_entry_d ξ y f.graph → ∀ x, M.mem x y ↔
    M.mem x A ∧ ∃ β, Rd_entry_d x β e ∧ M.mem β ξ

/-- 每个截段唯一，故整张截段图由替换构造，无需选择。 -/
theorem nu_seed_rep_l {κ A e : M.Domain} : ∃ f : Nu_rep_m I κ, Nu_seed_d hZF A e f := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF A
  let φ : BinarySchema 2 := { code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 3)) (.existsE (.conj
      (rd_entry0_m (.bound 1) .newest (.bound 5)) (.mem .newest (.bound 3)))))) }
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => e), fun _ => κ⟩
  have read ξ y : φ.denote ρ ξ y ↔ ∀ x, M.mem x y ↔
      M.mem x A ∧ ∃ β, Rd_entry_d x β e ∧ M.mem β ξ := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      rd_entry0_sat_l hZF.1]
    rfl
  obtain_dep ⟨f, hf, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := κ) (target := P)
    (fun ξ _ => by
      let ψ : UnarySchema 2 := { code := closedₛ .existsE (.conj
        (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 2))) }
      obtain_dep ⟨y, hy⟩ := ZF.separation_exists_d hZF ψ ⟨Fin.cases ξ (fun _ => e), fun _ => κ⟩ A
      refine ⟨y, (read ξ y).mpr (fun x => (hy x).trans ?_)⟩
      simp only [schema_read, ψ, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff]
      rfl)
    (fun ξ _ y z hy hz => hZF.1.eq_of_same_members y z
      (fun x => ((read ξ y).mp hy x).trans ((read ξ z).mp hz x).symm))
    (fun ξ y _ hy => (hP y).mpr (fun x hx => (((read ξ y).mp hy x).mp hx).1))
  exact ⟨⟨f, hf.1, hf.2.1⟩, fun ξ y h => (read ξ y).mp ((spec ξ y).mp h).2⟩

include hZF in
theorem nu_tail_l {κ U β : M.Domain} (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (hn : Ed_nonprincipal_d U)
    (hc : Ed_complete_d κ κ U) (hβ : M.mem β κ) :
    ∃ A, M.mem A U ∧ ∀ ξ, M.mem ξ A ↔ M.mem ξ κ ∧ M.mem β ξ := by
  let φ : UnarySchema 1 := { code := .mem 1 0 }
  obtain_dep ⟨A, ha⟩ := ZF.separation_exists_d hZF φ ⟨fun _ => β, fun _ => κ⟩ κ
  have spec ξ : M.mem ξ A ↔ M.mem ξ κ ∧ M.mem β ξ := by simpa only [φ] using! ha ξ
  obtain_dep ⟨B, hb⟩ := KP.difference_exists_d (ZF.modelsKP hZF) A κ
  obtain_dep ⟨P, hp⟩ := ZF.exists_powerSet hZF κ
  rcases FilterZF.maximal_decides_d (ZF.modelsKP hZF) hp hU (fun ξ h => ((spec ξ).mp h).1) hb with hA | hB
  · exact ⟨A, hA, spec⟩
  · obtain_dep ⟨ξ, hξ, hβξ⟩ := nm_large_unbounded_l hZF hκ hU hn hc hB β hβ
    exact (((hb ξ).mp hξ).2 ((spec ξ).mpr ⟨hU.1.1 B hB ξ hξ, hβξ⟩)).elim

/-- 正规性对实际指标函数应用；原代表无需先有 κ 内值域。 -/
theorem nu_seed_member_l {κ U X A e : M.Domain}
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) (hc : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    (he : M.IsSetInjectionFromTo I e X κ) (sub : M.MemberSubset A X)
    {s : Nu_rep_m I κ} (seed : Nu_seed_d hZF A e s) (f : Nu_rep_m I κ) :
    Nu_mem_d I U f s ↔ ∃ x, M.mem x A ∧ ∃ c : Nu_rep_m I κ,
      Nu_const_d I x c ∧ Nu_eq_d I U f c := by
  constructor
  · rintro ⟨B, hB, all⟩
    have total ξ (hξ : M.mem ξ B) : ∃ x β, Rd_entry_d ξ x f.graph ∧
        M.mem x A ∧ Rd_entry_d x β e ∧ M.mem β ξ := by
      obtain_dep ⟨x, y, hx, hy, hxy⟩ := all ξ hξ
      obtain_dep ⟨hxA, β, hβ, hβξ⟩ := (seed ξ y hy x).mp hxy
      exact_pack ⟨x, β, hx, hxA, hβ, hβξ⟩
    let φ : BinarySchema 3 := {
      code := closedₛ .disj
        (.conj (.mem (.bound 1) (.bound 4)) (.existsE (.conj
          (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 4)))))
        (.conj (.neg (.mem (.bound 1) (.bound 4))) (Formula.extensionalEq .newest (.bound 1))) }
    let ρ : Env M 3 := ⟨Fin.cases f.graph (Fin.cases e (fun _ => B)), fun _ => κ⟩
    have read ξ β : φ.denote ρ ξ β ↔
        (M.mem ξ B ∧ ∃ x, Rd_entry_d ξ x f.graph ∧ Rd_entry_d x β e) ∨
        (¬ M.mem ξ B ∧ β = ξ) := by
      simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l hZF.1,
        Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1]
      rfl
    obtain_dep ⟨g, hg, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := κ) (target := κ)
      (fun ξ _ => by
        by_cases hξ : M.mem ξ B
        · obtain_dep ⟨x, β, hx, _, hb, _⟩ := total ξ hξ
          exact ⟨β, (read ξ β).mpr (.inl ⟨hξ, x, hx, hb⟩)⟩
        · exact ⟨ξ, (read ξ ξ).mpr (.inr ⟨hξ, rfl⟩)⟩)
      (fun ξ _ β γ hb hc => by
        rcases (read ξ β).mp hb with ⟨_, x, hx, ex⟩ | ⟨out, eq⟩ <;>
          rcases (read ξ γ).mp hc with ⟨_, y, hy, ey⟩ | ⟨out', eq'⟩
        · exact he.1.1.2 x β γ ex ((f.function.2 ξ y x hy hx) ▸ ey)
        · contradiction
        · contradiction
        · exact eq.trans eq'.symm)
      (fun ξ hβ hξ hb => by
        rcases (read ξ hβ).mp hb with ⟨_, x, _, hx⟩ | ⟨_, eq⟩
        · exact he.1.output_mem_of_pairMember hx
        · exact eq.symm ▸ hξ)
    have back ξ β (hξ : M.mem ξ B) (h : Rd_entry_d ξ β g) :
        ∃ x, Rd_entry_d ξ x f.graph ∧ Rd_entry_d x β e :=
      ((read ξ β).mp ((graph ξ β).mp h).2).elim And.right (fun a => (a.1 hξ).elim)
    obtain_dep ⟨β, C, hβ, hC, fiber⟩ := normal B g hB (fn0_of_function_l (ZF.modelsKP hZF) hg)
      (fun ξ γ hξ hγ => by
        obtain_dep ⟨x, hx, ex⟩ := back ξ γ hξ hγ
        obtain_dep ⟨y, η, hy, _, ey, hηξ⟩ := total ξ hξ
        exact (he.1.1.2 x η γ ((f.function.2 ξ y x hy hx) ▸ ey) ex) ▸ hηξ)
    obtain ⟨ξ, hξ⟩ := hU.2.1 C hC
    obtain ⟨hξB, hξβ⟩ := (fiber ξ).mp hξ
    obtain_dep ⟨x, hx, ex⟩ := back ξ β hξB hξβ
    obtain_dep ⟨y, _, hy, hyA, _, _⟩ := total ξ hξB
    have hxA : M.mem x A := f.function.2 ξ y x hy hx ▸ hyA
    obtain_dep ⟨c, constant⟩ := nu_const_exists_l I hZF (κ := κ) x
    refine_pack ⟨x, hxA, c, constant, C, hC, fun ζ hζ => ?_⟩
    obtain ⟨hζB, hζβ⟩ := (fiber ζ).mp hζ
    obtain_dep ⟨z, hz, ez⟩ := back ζ β hζB hζβ
    exact ⟨z, x, hz, constant ζ (hU.1.1 C hC ζ hζ), he.2 z x β ez ex⟩
  · rintro ⟨x, hxA, c, constant, eq⟩
    obtain_dep ⟨β, hβ, ex⟩ := he.1.2.2 x (sub x hxA)
    obtain_dep ⟨B, hB, tail⟩ := nu_tail_l hZF hκ hU hn hc hβ
    have member : Nu_mem_d I U c s := by
      refine ⟨B, hB, fun ξ hξ => ?_⟩
      obtain ⟨hξκ, hβξ⟩ := (tail ξ).mp hξ
      obtain_dep ⟨y, hy⟩ := s.total_l I hξκ
      exact ⟨x, y, constant ξ hξκ, hy, (seed ξ y hy x).mpr ⟨hxA, β, ex, hβξ⟩⟩
    exact member.left_l I hU.1 (eq.symm_l I)

/-- 商层的全部成员公式；每个给定子集 A 都实际有这样一个种子。 -/
theorem nu_seed_exists_l {κ U X A e : M.Domain}
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) (hc : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    (he : M.IsSetInjectionFromTo I e X κ) (sub : M.MemberSubset A X) :
    ∃ s : Nu_raw_m I hU.1, ∀ q, nu_member_d I hU.1 q s ↔
      ∃ x, M.mem x A ∧ Nu_image_d I hU.1 x q := by
  obtain_dep ⟨s, hs⟩ := nu_seed_rep_l hZF (κ := κ) (A := A) (e := e)
  refine ⟨nu_class_l I hU.1 s, fun q => ?_⟩
  refine Quotient.inductionOn q (fun f => ?_)
  change Nu_mem_d I U f s ↔ ∃ x, M.mem x A ∧ Nu_image_d I hU.1 x (nu_class_l I hU.1 f)
  refine (nu_seed_member_l hZF hκ hU hn hc normal he sub hs f).trans ?_
  constructor
  · rintro ⟨x, hx, c, constant, eq⟩
    exact ⟨x, hx, c, constant, ((nu_class_eq_l I hU.1 f c).mpr eq).symm⟩
  · rintro ⟨x, hx, c, constant, eq⟩
    exact ⟨x, hx, c, constant, (nu_class_eq_l I hU.1 f c).mp eq.symm⟩

end YesMetaZFC.SetTheory.LargeCardinal
