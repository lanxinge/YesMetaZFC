import YesMetaZFC.Model.SetTheory.Multiverse.TruthCorrect
import YesMetaZFC.Model.SetTheory.Multiverse.ObserverNumbers
import YesMetaZFC.Model.SetTheory.Multiverse.Saturation

/-! # 非标准观察者中的集合结构可计算饱和

递归型的正面证书给出一个原始递归的公式序列，未接受的位置补真式。
分离得到可同时实现的前缀长度集。溢出取其中一个非标准长度，原一阶语言
满足绝对性将这一份赋值读回外部结构。这是 Gitman–Hamkins 的引理 4。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal Descriptive
open Logic FirstOrder Automation.SyntaxNatCoding
open Arithmetic.PrimitiveRecursive (fst_l snd_l primitive_l)
universe u
variable {H : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation H)

set_predicate Prefix_d / prefix_m (g:4 X R E z a b G d) in H using I :=
  ⟪∃ x ∈ X, ∃ f ∈ E, cons_sat_l(z,x,a,f) ∧
    ∀ i ∈ d, ∀ j, Formula.satisfies_orderedPairMem_iff(i,j,G) → True_d(g,X,R,E,z,f,j,b)⟫

private theorem prefix_overflow_l (Z : H.Models ZF) {g : Fin 4 → H.Domain} {X R E z a b G ω : H.Domain}
    (hw : H.IsOmega ω) (hn : ¬ Omega_std_d ω)
    (std : ∀ d, Std_d d → Prefix_d I g X R E z a b G d) :
    ∃ d, H.mem d ω ∧ ¬ Std_d d ∧ Prefix_d I g X R E z a b G d := by
  let ρ : SetTheory.Env H 11 := ⟨fun i => [g 0,g 1,g 2,g 3,X,R,E,z,a,b,G].get i, fun _ => ω⟩
  let t : Fin 4 → Term 12 := fun i => .bound ⟨i.val+1, by omega⟩
  let F := prefix_m (𝒞 := 𝒞) t (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
    (.bound 11) .newest
  have hF : F.FreeClosed := by
    apply prefix_m_freeClosed
    all_goals first | rfl | intro j; rfl
  let S : UnarySchema 11 := { code := closedₛ[hF] F }
  obtain ⟨K, sep⟩ := ZF.separation_exists_d Z S ρ ω
  have read x : S.denote ρ x ↔ Prefix_d I g X R E z a b G x := by
    have gg : (fun j => (t j).eval (ρ.push x)) = g := by
      funext j
      have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases_j with rfl | rfl | rfl | rfl <;> rfl
    have e := prefix_sat_l I Z.1 (ρ.push x) t (.bound 5) (.bound 6) (.bound 7) (.bound 8)
      (.bound 9) (.bound 10) (.bound 11) .newest
    rw [gg] at e
    exact (UnarySchema.read_open F hF ρ x).trans e
  obtain ⟨d, hd, nd⟩ := std_overspill_l Z.1 hw hn (fun d h => (sep d).mpr
    ⟨h.elim fun i ni => num_mem_l Z.1 hw ni, (read d).mpr (std d h)⟩)
  exact ⟨d, ((sep d).mp hd).1, nd, (read d).mp ((sep d).mp hd).2⟩

/-- 只要求被编码结构非空。外部可数性和模型公理均不参与型实现。 -/
theorem observer_saturated_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC)
    (hn : ¬ Omega_std_d B.omega) (M : B.world_m) :
    Mv_saturated_d (native_l M) := by
  classical
  let I := B.pair_l
  let zp := B.zf
  let K := ZF.modelsKP zp
  let enc {Γ Δ : SortContext ℒ} := @formula_encode ℒ pure_symbols_l Γ Δ
  intro Δ η p recursive finite
  obtain ⟨v, num⟩ := Classical.axiomOfChoice (num_exists_l K)
  obtain ⟨g, decoder⟩ := decode_exists_l B Z num
  obtain ⟨E, space, _⟩ := senv_space_l I zp B.omega M.spec.2.1
  obtain ⟨a, ha, freed⟩ := assign_exists_l zp B.natural num space η.freeVal
  obtain ⟨b, hb, bound⟩ := assign_exists_l zp B.natural num space η.boundVal
  have fa := (space a).mp ha
  obtain ⟨check, pc, accept⟩ := recursive.1
  let pick (n : Nat) := if check n = 1 then fst_l n else enc (.truth : OpenFormula ℒ (.set :: Δ))
  have pr : primitive_l pick := GhSyntax.pr_if_l pc (.const_m 1) .left (.const_m _)
  obtain ⟨G, fg, edge⟩ := primitive_graph_l B Z pr
  have select (j : Nat) : ∃ φ : OpenFormula ℒ (.set :: Δ), (p φ ∨ φ = .truth) ∧ pick j = enc φ := by
    by_cases h : check j = 1
    · obtain ⟨φ, hp, eq⟩ := (accept (fst_l j)).mpr ⟨snd_l j,
        (Arithmetic.NatPairing.pair_unpair_l j).symm ▸ h⟩
      exact ⟨φ, .inl hp, by simpa only [pick, h, ite_true] using eq.symm⟩
    · exact ⟨.truth, .inr rfl, by simp [pick, h]⟩
  obtain ⟨s, read⟩ := Classical.axiomOfChoice select
  have standard d (std : Std_d d) : Prefix_d I g M.carrier M.rel E (v 0) a b G d := by
    obtain ⟨n, dn⟩ := std
    have eq := num_unique_l zp.1 dn (num n)
    subst d
    let l := ((List.range n).map s).filter (fun φ => decide (p φ))
    have good : ∀ φ ∈ l, p φ := fun φ h => of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨x, all⟩ := finite l good
    obtain ⟨f, hf, cons⟩ := cons_omega_l I zp B.natural (num 0) x.property fa
    have em := (space f).mpr hf
    have fr : Assigned_d M v (η.pushFree x).freeVal f := assign_push_l zp B.natural num freed x cons
    refine ⟨x.val, x.property, f, em, cons, ?_⟩
    intro i hi j ij
    obtain ⟨k, ki⟩ := (num_members_l zp.1 (num n)).mp hi
    have iv := num_unique_l zp.1 ki (num k.val)
    subst i
    have jv := fg.1.2 _ _ _ ij (edge k.val _ _ (num _) (num _))
    rw [jv, (read k.val).2]
    apply (truth_read_l zp decoder B.natural space hb em (η.pushFree x) bound fr _).mpr
    rcases (read k.val).1 with h | eq
    · exact all _ (List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr k.isLt), decide_eq_true h⟩)
    · rw [eq]
      trivial
  obtain ⟨d, hd, nd, x, hx, f, hf, cons, all⟩ := prefix_overflow_l I zp B.natural hn standard
  let y : (native_l M).Carrier .set := ⟨x, hx⟩
  have fr : Assigned_d M v (η.pushFree y).freeVal f := assign_push_l zp B.natural num freed y cons
  refine ⟨y, fun φ hφ => ?_⟩
  obtain ⟨t, ht⟩ := (accept (enc φ)).mp ⟨φ, hφ, rfl⟩
  let j := Arithmetic.NatPairing.pair_l (enc φ) t
  have eq : pick j = enc φ := by simp only [pick, j, ht, ite_true, Arithmetic.PrimitiveRecursive.fst_pair_l]
  have good := all (v j) (ns_above_l K B.natural hd nd ⟨j, num j⟩) (v (pick j))
    (edge j _ _ (num _) (num _))
  rw [eq] at good
  exact (truth_read_l zp decoder B.natural space hb hf (η.pushFree y) bound fr φ).mp good

end YesMetaZFC.SetTheory.Multiverse.GhTruth
