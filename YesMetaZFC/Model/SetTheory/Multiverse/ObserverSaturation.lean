import YesMetaZFC.Model.SetTheory.Multiverse.TruthTable
import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.ProgramGraph
import YesMetaZFC.Model.SetTheory.Multiverse.TruthCorrect
import YesMetaZFC.Model.SetTheory.Multiverse.Saturation

section _merged_0_ObserverNumbers
/-! # 原始递归图在任意 ZFC 观察者中的标准读法 -/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal
open Logic FirstOrder FirstOrder.FormalSystem.ProofT.ZFC
open Model.SetTheory.OmegaArithmetic
open Model.Arithmetic.Numeral (value_l)
open Arithmetic.PrimitiveRecursive (primitive_l)
universe u

/-- 直接复用原模型的算术图。两个 Kuratowski 解释给出同一对码关系。 -/
theorem primitive_graph_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC)
    {f : Nat → Nat} (pf : primitive_l f) :
    ∃ G, B.model.IsSetFunctionFromTo B.pair_l G B.omega B.omega ∧
      ∀ i x y, Num_d i x → Num_d (f i) y → B.model.PairMember B.pair_l x y G := by
  let h := FirstOrderSemantics.model_models_l Z
  let V := (PureFinalTransfer.E h).model
  let w := PureFinalArithmetic.w V
  have hw : B.model.IsOmega w := by
    change B.model.IsOmega (PureFinalArithmetic.w (PureFinalTransfer.E h).model)
    rw [PureFinalArithmetic.omega_final]
    exact PureNaturalInduction.omega_project h
  have eq : w = B.omega := B.zf.1.eq_of_same_members w B.omega fun x =>
    ⟨hw.2 B.omega B.natural.1 x, B.natural.2 w hw.1 x⟩
  obtain ⟨c, rfl⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m pf
  obtain_dep ⟨G, g, hG⟩ := program_graph_m h c
  have kg : B.model.IsSetFunctionFromTo B.pair_l G w w := g
  refine ⟨G, eq ▸ kg, fun i x y nx ny => ?_⟩
  have ex := (PureStandardCut.std_num_iff_m h i).mp nx
  have ey := (PureStandardCut.std_num_iff_m h (Logic.Arithmetic.PrimitiveRecursive.eval_l c i)).mp ny
  have edge := (hG (value_l (ℳ := reduct_m (PureZFCModels.models h)) i)
    (value_l (ℳ := reduct_m (PureZFCModels.models h))
      (Logic.Arithmetic.PrimitiveRecursive.eval_l c i))).mpr
      (Model.Arithmetic.PrimitiveRecursive.numeral_m (pure_models_pa_m h) c i)
  change B.model.PairMember B.pair_l _ _ G at edge
  rw [numeral_val_m, numeral_val_m] at edge
  rw [ex, ey]
  exact edge

theorem decode_exists_l (B : Mv_bg_m.{u}) (Z : B.model.Models ZFC) {v : Nat → B.model.Domain}
    (num : ∀ n, Num_d n (v n)) : ∃ g, Decode_d B.pair_l g v := by
  have pr (i : Fin 4) : primitive_l (column_l i) := by
    have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases_i with rfl | rfl | rfl | rfl
    · exact GhSyntax.tag_pr
    · exact GhSyntax.left_pr
    · exact GhSyntax.right_pr
    · exact GhSyntax.rest_pr
  obtain_dep ⟨g, hg⟩ := Classical.axiomOfChoice (fun j => primitive_graph_l B Z (pr j))
  exact ⟨g, num, fun j => (hg j).1.1, fun j n => (hg j).2 n _ _ (num n) (num _)⟩

end YesMetaZFC.SetTheory.Multiverse.GhTruth
end _merged_0_ObserverNumbers

section _merged_1_ObserverSaturation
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
  obtain_dep ⟨K, sep⟩ := ZF.separation_exists_d Z S ρ ω
  have read x : S.denote ρ x ↔ Prefix_d I g X R E z a b G x := by
    have gg : (fun j => (t j).eval (ρ.push x)) = g := by
      funext j
      have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases_j with rfl | rfl | rfl | rfl <;> rfl
    have e := prefix_sat_l I Z.1 (ρ.push x) t (.bound 5) (.bound 6) (.bound 7) (.bound 8)
      (.bound 9) (.bound 10) (.bound 11) .newest
    rw [gg] at e
    exact (UnarySchema.read_open F hF ρ x).trans e
  obtain_dep ⟨d, hd, nd⟩ := std_overspill_l Z.1 hw hn (fun d h => (sep d).mpr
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
  obtain_dep ⟨v, num⟩ := Classical.axiomOfChoice (num_exists_l K)
  obtain_dep ⟨g, decoder⟩ := decode_exists_l B Z num
  obtain_dep ⟨E, space, _⟩ := senv_space_l I zp B.omega M.spec.2.1
  obtain_dep ⟨a, ha, freed⟩ := assign_exists_l zp B.natural num space η.freeVal
  obtain_dep ⟨b, hb, bound⟩ := assign_exists_l zp B.natural num space η.boundVal
  have fa := (space a).mp ha
  obtain_dep ⟨check, pc, accept⟩ := recursive.1
  let pick (n : Nat) := if check n = 1 then fst_l n else enc (.truth : OpenFormula ℒ (.set :: Δ))
  have pr : primitive_l pick := GhSyntax.pr_if_l pc (.const_m 1) .left (.const_m _)
  obtain_dep ⟨G, fg, edge⟩ := primitive_graph_l B Z pr
  have select (j : Nat) : ∃ φ : OpenFormula ℒ (.set :: Δ), (p φ ∨ φ = .truth) ∧ pick j = enc φ := by
    by_cases h : check j = 1
    · obtain_dep ⟨φ, hp, eq⟩ := (accept (fst_l j)).mpr ⟨snd_l j,
        (Arithmetic.NatPairing.pair_unpair_l j).symm ▸ h⟩
      exact ⟨φ, .inl hp, by simpa only [pick, h, ite_true] using eq.symm⟩
    · exact ⟨.truth, .inr rfl, by simp [pick, h]⟩
  obtain_dep ⟨s, read⟩ := Classical.axiomOfChoice select
  have standard d (std : Std_d d) : Prefix_d I g M.carrier M.rel E (v 0) a b G d := by
    obtain_dep ⟨n, dn⟩ := std
    have eq := num_unique_l zp.1 dn (num n)
    subst d
    let l := ((List.range n).map s).filter (fun φ => decide (p φ))
    have good : ∀ φ ∈ l, p φ := fun φ h => of_decide_eq_true (List.mem_filter.mp h).2
    obtain_dep ⟨x, all⟩ := finite l good
    obtain_dep ⟨f, hf, cons⟩ := cons_omega_l I zp B.natural (num 0) x.property fa
    have em := (space f).mpr hf
    have fr : Assigned_d M v (η.pushFree x).freeVal f := assign_push_l zp B.natural num freed x cons
    refine_pack ⟨x.val, x.property, f, em, cons, ?_⟩
    intro i hi j ij
    obtain_dep ⟨k, ki⟩ := (num_members_l zp.1 (num n)).mp hi
    have iv := num_unique_l zp.1 ki (num k.val)
    subst i
    have jv := fg.1.2 _ _ _ ij (edge k.val _ _ (num _) (num _))
    rw [jv, (read k.val).2]
    apply (truth_read_l zp decoder B.natural space hb em (η.pushFree x) bound fr _).mpr
    rcases (read k.val).1 with h | eq
    · exact all _ (List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr k.isLt), decide_eq_true h⟩)
    · rw [eq]
      trivial
  obtain_dep ⟨d, hd, nd, x, hx, f, hf, cons, all⟩ := prefix_overflow_l I zp B.natural hn standard
  let y : (native_l M).Carrier .set := ⟨x, hx⟩
  have fr : Assigned_d M v (η.pushFree y).freeVal f := assign_push_l zp B.natural num freed y cons
  refine ⟨y, fun φ hφ => ?_⟩
  obtain_dep ⟨t, ht⟩ := (accept (enc φ)).mp ⟨φ, hφ, rfl⟩
  let j := Arithmetic.NatPairing.pair_l (enc φ) t
  have eq : pick j = enc φ := by simp only [pick, j, ht, ite_true, Arithmetic.PrimitiveRecursive.fst_pair_l]
  have good := all (v j) (ns_above_l K B.natural hd nd ⟨j, num j⟩) (v (pick j))
    (edge j _ _ (num _) (num _))
  rw [eq] at good
  exact (truth_read_l zp decoder B.natural space hb hf (η.pushFree y) bound fr φ).mp good

end YesMetaZFC.SetTheory.Multiverse.GhTruth
end _merged_1_ObserverSaturation
