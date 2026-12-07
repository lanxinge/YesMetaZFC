import YesMetaZFC.Model.SetTheory.LevyReflection.Step
import YesMetaZFC.SetTheory.CumulativeUnion
import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.SetTheory.CumulativeFunction

section _merged_0_Chain
/-! # 反射增长步的模型内 ω 递归

以已证明全定义且唯一的增长步作类递归。递归图和值域均由原 ZF 构造，归纳
长度是模型自身的 ω，不能替换成宿主的自然数序列。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def lr_iter_s (Φ : Lr_family) : BinarySchema 1 := {
  code := closedₛ .disj (.conj (Formula.isZeroLengthSequence 𝒞 (.bound 1)) (Formula.extensionalEq .newest (.bound 2)))
    (.disj (.existsE (.conj (Formula.isSuccessorLengthSequenceWithLast 𝒞 (.bound 2) .newest)
      (lr_next_m (𝒞 := 𝒞) Φ .newest (.bound 1))))
      (Formula.isLimitLengthSequenceWithUnion 𝒞 (.bound 1) .newest)) }

theorem lr_iter_sat_l (hE : Extensional M) (Φ : Lr_family) (ρ : Env M 1) (s y : M.Domain) :
    (lr_iter_s (𝒞 := 𝒞) Φ).denote ρ s y ↔
      M.IsZeroSuccessorLimitStep I (fun x => x = ρ.bound 0) (Lr_next_d I Φ) s y := by
  simp only [lr_iter_s, schema_eval, Structure.IsZeroSuccessorLimitStep,
    Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_isZeroLengthSequence_iff I hE, Formula.satisfies_extensionalEq_iff_eq hE,
    Formula.satisfies_isSuccessorLengthSequenceWithLast_iff I hE, lr_next_sat_l I hE,
    Formula.satisfies_isLimitLengthSequenceWithUnion_iff I hE]
  rfl

theorem ZF.lr_chain_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω) (Φ : Lr_family) (A : M.Domain) :
    ∃ P Q, M.IsSetFunctionFromTo I Q ω P ∧
      (∀ e, (∀ x, ¬ M.mem x e) → M.PairMember I e A Q) ∧
      ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X Q → M.PairMember I j Y Q → Lr_next_d I Φ X Y := by
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  have ht := zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences hZF I (fun x => x = A)
    (Lr_next_d I Φ) ⟨A, rfl, fun _ h => h⟩ (fun X => by
      obtain_dep ⟨Y, hy⟩ := lr_next_exists_l I hZF hω Φ X
      exact ⟨Y, hy, fun Z hz => hz.unique_l I hZF hy⟩)
  have hop : M.IsClassFunctionOnTransfiniteSequences I ((lr_iter_s (𝒞 := 𝒞) Φ).denote ρ) := by
    intro s hs
    obtain_dep ⟨x, hx, hu⟩ := ht s hs
    exact ⟨x, (lr_iter_sat_l I hZF.1 Φ ρ s x).mpr hx,
      fun y hy => hu y ((lr_iter_sat_l I hZF.1 Φ ρ s y).mp hy)⟩
  obtain_dep ⟨Q, hQ⟩ := recursiveSequence_exists hZF I ρ (lr_iter_s Φ) hop (hω.isOrdinal (ZF.modelsKP hZF))
  obtain_dep ⟨P, hP⟩ := exists_range_of_setFunction hZF I hQ.1.2.1 hQ.1.2.2
  refine ⟨P, Q, ⟨hQ.1.2.1, hQ.1.2.2, fun i hi => ?_⟩, ?_, ?_⟩
  · obtain_dep ⟨x, hx⟩ := (hQ.1.2.2 i).mp hi
    exact ⟨x, (hP x).mpr ⟨i, hx⟩, hx⟩
  · intro e he
    obtain_dep ⟨e', he', heω⟩ := hω.1.1
    have heq := hZF.1.eq_of_same_members e' e (fun x => iff_of_false (he' x) (he x))
    subst e'
    obtain_dep ⟨x, hx⟩ := (hQ.1.2.2 e).mp heω
    obtain_dep ⟨s, hs, hsx⟩ := hQ.2 e heω x hx
    have hs0 : M.IsZeroLengthSequence I s := ⟨e, hQ.1.restriction heω hs, he⟩
    rcases (lr_iter_sat_l I hZF.1 Φ ρ s x).mp hsx with hz | ⟨y, hy, _⟩ | hl
    · have hxA : x = A := hz.2
      exact hxA ▸ hx
    · exact (hs0.not_successorLength hZF.1 hy).elim
    · exact (hs0.not_limitLength hZF.1 hl).elim
  · intro i j X Y hij hi hj
    have hjω := (hQ.1.2.2 j).mpr ⟨Y, hj⟩
    obtain_dep ⟨s, hs, hsy⟩ := hQ.2 j hjω Y hj
    have hsl : M.IsSuccessorLengthSequenceWithLast I s X :=
      ⟨i, hQ.1.1.mem ((hQ.1.2.2 i).mpr ⟨X, hi⟩), j, hij, hQ.1.restriction hjω hs,
        (hs.2 i X).mpr ⟨hij.predecessor_mem, hi⟩⟩
    rcases (lr_iter_sat_l I hZF.1 Φ ρ s Y).mp hsy with hz | ⟨Z, hz, hnext⟩ | hl
    · exact (hz.1.not_successorLength hZF.1 hsl).elim
    · exact hz.last_eq hZF.1 hsl ▸ hnext
    · exact (hsl.not_limitLength hZF.1 hl).elim

end YesMetaZFC.SetTheory
end _merged_0_Chain

section _merged_1_Closure
/-! # 有限反射族在任意高累积层中的见证闭包

实际内部 ω 链的并仍是一层 V。有限参数由已有的内部有限序列截取定理归入
同一阶段，下一阶段便提供见证；这一步不使用外部枚举模型对象。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem lr_params_bound_l (hZF : M.Models ZF) {ω P Q X} (hω : M.IsOmega ω)
    (hQ : M.IsSetFunctionFromTo I Q ω P) (hm : Cc_increasing_d I Q) (hu : Cc_union_d I Q X)
    (hX : ∃ x, M.mem x X) {n} (v : Fin n → M.Domain) (hv : ∀ i, M.mem (v i) X) :
    ∃ j Y, M.PairMember I j Y Q ∧ ∀ i, M.mem (v i) Y := by
  obtain_dep ⟨k, hk⟩ := Classical.axiomOfChoice (fun i : Fin n => num_exists_l (ZF.modelsKP hZF) i.val)
  obtain_dep ⟨d, hd⟩ := num_exists_l (ZF.modelsKP hZF) n
  have hinj : Function.Injective k := fun i j hij => Fin.ext
    (num_injective_l (ZF.modelsKP hZF) (hk i) (hij.symm ▸ hk j))
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  obtain_dep ⟨f, hf, he⟩ := senv_params_l I hZF hE hX k v hinj (fun i => num_mem_l hZF.1 hω (hk i)) hv
  obtain_dep ⟨g, hg⟩ := ZF.exists_restriction hZF I f d
  have hdω := num_mem_l hZF.1 hω hd
  have hgX := hg.isSetFunctionFromTo ((hE f).mp hf) (hω.transitive (ZF.modelsKP hZF) d hdω)
  obtain_dep ⟨j, Y, hj, hy⟩ := ZF.cc_fseq_bound_l I hZF hω hQ hm hu hdω hgX
  exact ⟨j, Y, hj, fun i => hy.output_mem_of_pairMember
    ((hg.2 (k i) (v i)).mpr ⟨num_lt_l hZF.1 (hk i) hd i.isLt, he i⟩)⟩

/-- 任意有限见证族都有任意高的实际 V 层，对其中全部参数统一闭合。 -/
theorem ZF.lr_closed_layer_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω)
    (Φ : Lr_family) (A : M.Domain) : ∃ α X, V_d I α X ∧ M.IsLimitOrdinal α ∧ M.mem A X ∧ Lr_step_d Φ X X := by
  obtain_dep ⟨β, B, hB, hAB⟩ := v_cover_l I hZF A
  obtain_dep ⟨P, Q, hQ, hz, hs⟩ := lr_chain_l I hZF hω Φ B
  have ascend {i j Y Z} (hij : M.SuccessorOf j i) (hi : M.PairMember I i Y Q)
      (hj : M.PairMember I j Z Q) : M.MemberSubset Y Z := by
    obtain_dep ⟨⟨α, hZ⟩, hyZ, _⟩ := (hs i j Y Z hij hi hj).cover_l I hZF
    exact v_transitive_l I hZ Y hyZ
  have inc := cc_increasing_of_successor_l I hZF hω hQ (fun _ _ _ _ => ascend)
  have layers {i Y} (hi : M.PairMember I i Y Q) : ∃ α, V_d I α Y := by
    classical
    by_cases he : ∃ j, M.mem j i
    · obtain_dep ⟨j, hjω, hij⟩ := hω.exists_predecessor_of_mem_of_nonempty hZF (hQ.input_mem_of_pairMember hi) he
      obtain_dep ⟨Z, _, hj⟩ := hQ.2.2 j hjω
      exact ((hs j i Z Y hij hj hi).cover_l I hZF).1
    · have h0 : ∀ x, ¬ M.mem x i := fun x hx => he ⟨x, hx⟩
      exact hQ.1.2 i B Y (hz i h0) hi ▸ ⟨β, hB⟩
  obtain_dep ⟨C, hC⟩ := exists_range_of_setFunction hZF I hQ.1 hQ.2.1
  obtain_dep ⟨X, hX⟩ := KP.exists_union (modelsKP hZF) C
  have hu : Cc_union_d I Q X := fun x => (hX x).trans
    ⟨fun ⟨Y, hY, hx⟩ => (hC Y).mp hY |>.elim fun i hi => ⟨i, Y, hi, hx⟩,
      fun ⟨i, Y, hi, hx⟩ => ⟨Y, (hC Y).mpr ⟨i, hi⟩, hx⟩⟩
  obtain ⟨α, hV⟩ := v_union_l I hZF hX (fun Y hY => (hC Y).mp hY |>.elim fun _ hi => layers hi)
  obtain_dep ⟨e, he, _⟩ := hω.1.1
  have hAX := (hu A).mpr ⟨e, B, hz e he, hAB⟩
  have limit : M.IsLimitOrdinal α := by
    obtain_dep ⟨β, _, hβ, _⟩ := (v_unfold_l I hZF hV A).mp hAX
    refine ⟨v_ordinal_l I hV, ⟨β, hβ⟩, fun γ hγ => ?_⟩
    obtain_dep ⟨i, Y, hi, hγY⟩ := (hu γ).mp (v_ordinal_mem_l I hZF hV hγ)
    obtain_dep ⟨j, hij, hjω⟩ := hω.1.2 i (hQ.input_mem_of_pairMember hi)
    obtain_dep ⟨Z, _, hj⟩ := hQ.2.2 j hjω
    have hYX := (hu Y).mpr ⟨j, Z, hj, ((hs i j Y Z hij hi hj).cover_l I hZF).2.1⟩
    obtain_dep ⟨δ, W, hδ, hW, sub⟩ := (v_unfold_l I hZF hV Y).mp hYX
    exact ⟨δ, hδ, v_ordinal_height_l hZF hW ((v_ordinal_l I hV).mem hγ) (sub γ hγY)⟩
  refine_pack ⟨α, X, hV, limit, hAX, fun q hq ρ hρ hx => ?_⟩
  obtain_dep ⟨i, Y, hi, hy⟩ := lr_params_bound_l I hZF hω hQ inc hu ⟨A, hAX⟩ ρ.bound hρ
  obtain_dep ⟨j, hij, hjω⟩ := hω.1.2 i (hQ.input_mem_of_pairMember hi)
  obtain_dep ⟨Z, _, hj⟩ := hQ.2.2 j hjω
  obtain_dep ⟨x, hxZ, hx⟩ := ((hs i j Y Z hij hi hj).cover_l I hZF).2.2 q hq ρ hy hx
  exact ⟨x, (hu x).mpr ⟨j, Z, hj, hxZ⟩, hx⟩

end YesMetaZFC.SetTheory
end _merged_1_Closure
