import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax
import YesMetaZFC.Model.Forcing.Iteration.Stage.SystemSuccessor
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Check.SupportBound
import YesMetaZFC.SetTheory.PartialFunction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # `P-MA` 预备强迫的规范检查表、决定条件池与安全后继步

在固定无限基数 `κ` 与 `η`（通常取 `ω₁` 与 `ω₂`）上，构造完全不依赖于后续迭代阶段的四项核心数据：
1. 空基点 `e` 处的检查名称表 `Check_table_d`（`κ ≃ C_chk`）与有序对检查名称表 `Check_pair_d`
   （`κ × κ ≃ P_chk`），以及载体名称 `A_κ = check_e(κ)`；
2. 预先固定的接地决定条件池 `B_dec = Fn(ω, η, C_chk)`，并证明 `B_dec ≈ η`（`b_dec_equinumerous_l`）；
3. 任意漂亮关系编码 `τ : κ × κ → 𝒫(B)` 在阶段 `(B, R)` 上的安全解码 `Ma_dec_rel_d` 与全定义决定步
   `Ma_step_rel_d`：当条件迫使所编码关系构成顶元为 `e` 的 ω-c.c. 预序时取该关系，否则迫使取
   不可区分预序 `check_e(κ × κ)`；
4. 通过可数反射无条件证明：`e ∈ B` 迫使 `(A_κ, T, e)` 同时满足 `preord_m`、`top_m` 与 `ccc_exists_m`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section CheckTables

variable (M : Structure.{u})

/-- 空集的规范检查名称恰为空集自身，与基点选取无关。 -/
theorem check_empty_l {M : Structure.{u}} (hZF : M.Models ZF) {b e : M.Domain}
    (he : ∀ x, ¬ M.mem x e) : Check_d M b e e := by
  have hI : Mem_ind_d M := check_ind_l M hZF
  obtain ⟨B₀, hB₀⟩ := KP.exists_pair (ZF.modelsKP hZF) b b
  obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF ((hB₀ b).mpr (Or.inl rfl)) e
  suffices t = e from this ▸ ht
  apply hZF.1.eq_of_same_members
  intro p
  exact ⟨fun hp => by
    obtain_dep ⟨y, _, hy, _⟩ := (check_mem_l M hZF.1 hI ht p).mp hp
    exact False.elim (he y hy), fun hp => False.elim (he p hp)⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 空基点 `e` 上对 `κ` 中元素的规范检查名称表 `C_chk` 及其索引双射 `G_chk`。 -/
set_predicate Check_table_d[M] / check_table_m[𝒞] (e κ C_chk G_chk) in M using I :=
  ⟪(∀ s, s ∈ C_chk ↔ ∃ ξ, ξ ∈ κ ∧ check_sat_l(e, ξ, s)) ∧
    Formula.satisfies_isBijectionFromTo_iff(G_chk, κ, C_chk) ∧ ∀ ξ' s', Formula.satisfies_orderedPairMem_iff(ξ', s', G_chk) ↔ ξ' ∈ κ ∧
    check_sat_l(e, ξ', s')⟫

end

/-- 任意集合 `X` 的规范检查名称表与其索引双射在 `ZF` 中存在。 -/
theorem check_image_exists_l {M : Structure.{u}} (hZF : M.Models ZF) (e X : M.Domain) :
    ∃ C_chk G_chk,
      Check_table_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
        e X C_chk G_chk := by
  let hP := KP.exists_pair (ZF.modelsKP hZF)
  let I := kpair_interpretation_l M hZF.1 hP
  have hI : Mem_ind_d M := check_ind_l M hZF
  obtain ⟨B₀, hB₀⟩ := hP e e
  have heB : M.mem e B₀ := (hB₀ e).mpr (Or.inl rfl)
  let ρ : Env M 1 := ⟨fun _ => e, fun _ => e⟩
  let φ : BinarySchema 1 := { code := closedₛ check_m (.bound 2) (.bound 1) .newest }
  have hφ ξ s : φ.denote ρ ξ s ↔ Check_d M e ξ s := by
    simp only [schema_eval, φ, check_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨C_chk, hC⟩ := ZF.exists_functionalImage hZF φ ρ X
    (fun ξ _ => let ⟨s, hs, _, _⟩ := zf_check_l M hZF heB ξ; ⟨s, (hφ ξ s).mpr hs⟩)
    (fun ξ s₁ s₂ h1 h2 => check_unique_l M hZF.1 hI e ξ s₁ s₂ ((hφ ξ s₁).mp h1) ((hφ ξ s₂).mp h2))
  have specC s : M.mem s C_chk ↔ ∃ ξ, M.mem ξ X ∧ Check_d M e ξ s :=
    (hC s).trans (exists_congr fun ξ => and_congr_right fun _ => hφ ξ s)
  obtain_dep ⟨G_chk, hGFn, hG⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := X) (target := C_chk)
    (fun ξ _ => let ⟨s, hs, _, _⟩ := zf_check_l M hZF heB ξ; ⟨s, (hφ ξ s).mpr hs⟩)
    (fun ξ _ s₁ s₂ h1 h2 => check_unique_l M hZF.1 hI e ξ s₁ s₂ ((hφ ξ s₁).mp h1) ((hφ ξ s₂).mp h2))
    (fun ξ s hξ hs => (specC s).mpr ⟨ξ, hξ, (hφ ξ s).mp hs⟩)
  have specG ξ s : M.PairMember I ξ s G_chk ↔ M.mem ξ X ∧ Check_d M e ξ s :=
    (hG ξ s).trans (and_congr_right fun _ => hφ ξ s)
  have hBij : M.IsSetBijectionFromTo I G_chk X C_chk := by
    refine ⟨⟨hGFn, fun ξ₁ ξ₂ s h1 h2 => ?_⟩, fun s hs => ?_⟩
    · exact check_injective_l M hZF.1 hI hP e ξ₁ ξ₂ s
        ((specG ξ₁ s).mp h1).2 ((specG ξ₂ s).mp h2).2
    · obtain_dep ⟨ξ, hξX, hξs⟩ := (specC s).mp hs
      exact ⟨ξ, hξX, (specG ξ s).mpr ⟨hξX, hξs⟩⟩
  exact ⟨C_chk, G_chk, specC, hBij, specG⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 空基点 `e` 上 `κ × κ` 的有序对检查名称表。 -/
set_predicate Check_pair_d[M] / check_pair_m[𝒞] (e κ K_sq P_chk G_pair) in M using I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(K_sq, κ, κ) ∧ Check_table_d(e, K_sq, P_chk, G_pair)⟫

end

theorem check_pair_exists_l {M : Structure.{u}} (hZF : M.Models ZF) (e κ : M.Domain) :
    ∃ K_sq P_chk G_pair,
      Check_pair_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
        e κ K_sq P_chk G_pair := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨K_sq, hK⟩ := ZF.exists_cartesianProduct hZF I κ κ
  obtain_dep ⟨P_chk, G_pair, hT⟩ := check_image_exists_l hZF e K_sq
  exact ⟨K_sq, P_chk, G_pair, hK, hT⟩

/-- 对任意空基点名表 `P_chk` 与包含 `e` 的条件集 `B`，任意关系 `T ⊆ P_chk × B` 皆为 `B`-名称。 -/
theorem check_pair_name_pool_l {M : Structure.{u}} (hZF : M.Models ZF) {B e P_chk : M.Domain}
    (heB : M.mem e B) (hP : ∀ π, M.mem π P_chk → ∃ x, Check_d M e x π) :
    ∀ T, (∀ v, M.mem v T → ∃ π p, KPair_d M v π p ∧ M.mem π P_chk ∧ M.mem p B) →
      Name_d M B T := by
  let hKP := ZF.modelsKP hZF
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (.mem (.bound 1) .newest) (supp_m (.bound 3) .newest) }
  let ρ : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push P_chk
  have hφ π S : φ.denote ρ π S ↔ M.mem π S ∧ Supp_d M B S := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      supp_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_three_push, Term.eval_bound_two_push]
    rfl
  obtain ⟨C₀, hC₀⟩ := ZF.collection_exists_d hZF φ ρ P_chk (fun π hπ => by
    obtain_dep ⟨x, hx⟩ := hP π hπ
    have hN : Name_d M B π := check_name_l M (check_range_l M hZF) heB hx
    obtain_dep ⟨S, hSπ, hSupp⟩ := hN
    exact ⟨S, (hφ π S).mpr ⟨hSπ, hSupp⟩⟩)
  let ψ : UnarySchema 1 := { code := closedₛ supp_m (.bound 1) .newest }
  obtain ⟨𝒞, h𝒞⟩ := ZF.separation_exists_d hZF ψ (⟨fun _ => B, fun _ => B⟩ : Env M 1) C₀
  have spec𝒞 S : M.mem S 𝒞 ↔ M.mem S C₀ ∧ Supp_d M B S :=
    (h𝒞 S).trans (and_congr_right fun _ => by
      simp only [schema_read, ψ, supp_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound_one_push]
      rfl)
  obtain_dep ⟨U, hU⟩ := KP.exists_union hKP 𝒞
  have hPS π (hπ : M.mem π P_chk) : M.mem π U := by
    obtain_dep ⟨S, hSC₀, hφS⟩ := hC₀ π hπ
    obtain ⟨hπS, hSupp⟩ := (hφ π S).mp hφS
    exact (hU π).mpr ⟨S, (spec𝒞 S).mpr ⟨hSC₀, hSupp⟩, hπS⟩
  intro T hT
  obtain_dep ⟨S_T, hST⟩ := KP.exists_insert hKP U T
  refine ⟨S_T, (hST T).mpr (Or.inr rfl), fun s hs v hv => ?_⟩
  rcases (hST s).mp hs with hsU | rfl
  · obtain_dep ⟨S, hS𝒞, hsS⟩ := (hU s).mp hsU
    obtain_dep ⟨π, p, hvp, hπS, hpB⟩ := ((spec𝒞 S).mp hS𝒞).2 s hsS v hv
    exact ⟨π, p, hvp, (hST π).mpr (Or.inl ((hU π).mpr ⟨S, hS𝒞, hπS⟩)), hpB⟩
  · obtain_dep ⟨π, p, hvp, hπP, hpB⟩ := hT v hv
    exact ⟨π, p, hvp, (hST π).mpr (Or.inl (hPS π hπP)), hpB⟩

end CheckTables

section DecidedPool

variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate has_img_native_d / has_img_m[𝒞] (S G f) in M using I satisfies has_img_native_sat_l :=
  ⟪∀ x3, (∃ x4, Formula.satisfies_orderedPairMem_iff(x4, x3, f)) ↔ ∃ x5, x5 ∈ S ∧ Formula.satisfies_orderedPairMem_iff(x5, x3, G)⟫

end

private theorem has_img_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {n} (ρ : Env M n) (S G f : Term n) :
    Formula.satisfies ρ (has_img_m 𝒞 S G f) ↔
      ∀ y, (∃ i, M.PairMember I i y (f.eval ρ)) ↔
        ∃ x, M.mem x (S.eval ρ) ∧ M.PairMember I x y (G.eval ρ) :=
  has_img_native_sat_l I ρ S G f

/-- 无限基数 `η` 上任意 `≤ η` 集合的有限子集族大小仍不超过 `η`。 -/
theorem finite_subsets_card_le_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω η X F : M.Domain} (hω : M.IsOmega ω)
    (hη : M.IsInfiniteCardinal I ω η) (hX : M.CardinalLessOrEqual I X η)
    (hF : ∀ S, M.mem S F → M.MemberSubset S X ∧ Finite_d I ω S) :
    M.CardinalLessOrEqual I F η := by
  let hKP := ZF.modelsKP hZF
  obtain_dep ⟨G, hG⟩ := hX
  obtain_dep ⟨S_seq, hS_seq⟩ := ZF.fseq_space_exists_l I hZF hω η
  obtain_dep ⟨J, hJ⟩ := ZF.fseq_bound_l I hZF hω hη
    (ZF.exists_inclusionInjection hZF I (fun _ h => h)) hS_seq
  let ρ : Env M 4 := (((⟨fun _ => η, fun _ => η⟩ : Env M 1).push S_seq).push J).push G
  let φ : BinarySchema 4 := {
    code := closedₛ .conj (.mem .newest (.bound 5))
      (.conj (.existsE (.conj (.mem .newest (.bound 5))
          (.conj (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 4))
            (has_img_m 𝒞 (.bound 2) (.bound 3) .newest))))
        (Formula.forallMem .newest (.neg (.existsE (.conj (.mem .newest (.bound 6))
          (.conj (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 5))
            (has_img_m 𝒞 (.bound 3) (.bound 4) .newest))))))) }
  have hφ S α : φ.denote ρ S α ↔ M.mem α η ∧
      (∃ f, M.mem f S_seq ∧ M.PairMember I f α J ∧
        ∀ y, (∃ i, M.PairMember I i y f) ↔ ∃ x, M.mem x S ∧ M.PairMember I x y G) ∧
      ∀ β, M.mem β α → ¬ ∃ f, M.mem f S_seq ∧ M.PairMember I f β J ∧
        ∀ y, (∃ i, M.PairMember I i y f) ↔ ∃ x, M.mem x S ∧ M.PairMember I x y G := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I,
      has_img_sat_l I, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push]
    rfl
  refine ZF.exists_setInjectionFromTo_of_denote hZF I φ ρ (source := F) (target := η)
    (fun S hS => by
      obtain_dep ⟨hSX, n, hn, g, hg⟩ := hF S hS
      obtain_dep ⟨n₀, f, hn₀ω, hff, hImg⟩ : ∃ n₀ f, M.mem n₀ ω ∧ M.IsSetFunctionFromTo I f n₀ η ∧
          ∀ y, (∃ i, M.PairMember I i y f) ↔ ∃ x, M.mem x S ∧ M.PairMember I x y G := by
        classical
        by_cases hSne : ∃ a₀, M.mem a₀ S
        · obtain ⟨a₀, ha₀⟩ := hSne
          let δ : Env M 4 := (((⟨fun _ => G, fun _ => G⟩ : Env M 1).push g).push S).push a₀
          let ψ : BinarySchema 4 := {
            code := closedₛ .disj
              (.existsE (.conj (.mem .newest (.bound 4))
                (.conj (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 5))
                  (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 6)))))
              (.conj (.neg (.existsE (.conj (.mem .newest (.bound 4))
                  (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 5)))))
                (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 0) (.bound 5))) }
          have hψ k y : ψ.denote δ k y ↔
              (∃ x, M.mem x S ∧ M.PairMember I x k g ∧ M.PairMember I x y G) ∨
              ((¬ ∃ x, M.mem x S ∧ M.PairMember I x k g) ∧ M.PairMember I a₀ y G) := by
            simp only [schema_eval, ψ, δ, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
              Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
              Formula.satisfies_neg_iff, Definitional.Term.eval_newest,
              Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
              Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
              Term.eval_bound_six_push]
            simp only [Term.eval_bound]
          obtain_dep ⟨f, hff, hfSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ δ
            (source := n) (target := η)
            (fun k _ => by
              by_cases hk : ∃ x, M.mem x S ∧ M.PairMember I x k g
              · obtain_dep ⟨x, hxS, hxk⟩ := hk
                obtain_dep ⟨y, _, hxy⟩ := hG.1.2.2 x (hSX x hxS)
                exact ⟨y, (hψ k y).mpr (Or.inl ⟨x, hxS, hxk, hxy⟩)⟩
              · obtain_dep ⟨y, _, ha₀y⟩ := hG.1.2.2 a₀ (hSX a₀ ha₀)
                exact ⟨y, (hψ k y).mpr (Or.inr ⟨hk, ha₀y⟩)⟩)
            (fun k _ y₁ y₂ h1 h2 => by
              rcases (hψ k y₁).mp h1 with ⟨x₁, _, hx1k, hx1y⟩ | ⟨hno1, ha1⟩ <;>
                rcases (hψ k y₂).mp h2 with ⟨x₂, _, hx2k, hx2y⟩ | ⟨hno2, ha2⟩
              · have heq := hg.2 x₁ x₂ k hx1k hx2k
                subst x₂
                exact hG.1.1.2 x₁ y₁ y₂ hx1y hx2y
              · exact False.elim (hno2 ⟨x₁, ‹_›, hx1k⟩)
              · exact False.elim (hno1 ⟨x₂, ‹_›, hx2k⟩)
              · exact hG.1.1.2 a₀ y₁ y₂ ha1 ha2)
            (fun k y _ hy => by
              rcases (hψ k y).mp hy with ⟨x, _, _, hxy⟩ | ⟨_, ha₀y⟩
              · exact hG.1.output_mem_of_pairMember hxy
              · exact hG.1.output_mem_of_pairMember ha₀y)
          refine ⟨n, f, hn, hff, fun y => ⟨?_, ?_⟩⟩
          · rintro ⟨i, hi⟩
            have hi' := (hfSpec i y).mp hi
            rcases (hψ i y).mp hi'.2 with ⟨x, hxS, _, hxy⟩ | ⟨_, ha₀y⟩
            · exact ⟨x, hxS, hxy⟩
            · exact ⟨a₀, ha₀, ha₀y⟩
          · rintro ⟨x, hxS, hxy⟩
            obtain_dep ⟨k, _, hxk⟩ := hg.1.2.2 x hxS
            refine ⟨k, (hfSpec k y).mpr ⟨hg.1.output_mem_of_pairMember hxk, ?_⟩⟩
            exact (hψ k y).mpr (Or.inl ⟨x, hxS, hxk, hxy⟩)
        · obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
          obtain ⟨f₀, hf₀⟩ := ZF.exists_inclusionInjection hZF I
            (show M.MemberSubset e₀ η from fun x hx => False.elim (he₀ x hx))
          exact ⟨e₀, f₀, he₀ω, hf₀.1, fun y =>
            ⟨fun ⟨_, hy⟩ => False.elim (he₀ _ (hf₀.1.input_mem_of_pairMember hy)),
             fun ⟨x, hxS, _⟩ => False.elim (hSne ⟨x, hxS⟩)⟩⟩
      have hfSeq : M.mem f S_seq := (hS_seq f).mpr ⟨n₀, hn₀ω, hff⟩
      obtain_dep ⟨α₀, hα₀η, hfα₀⟩ := hJ.1.2.2 f hfSeq
      let ρA : Env M 4 := (((⟨fun _ => η, fun _ => η⟩ : Env M 1).push S_seq).push J).push G
      let φA : UnarySchema 5 := {
        code := closedₛ .existsE (.conj (.mem .newest (.bound 5))
          (.conj (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 4))
            (has_img_m 𝒞 (.bound 2) (.bound 3) .newest))) }
      obtain_dep ⟨A, hA⟩ := ZF.separation_exists_d hZF φA (ρA.push S) η
      have hA_iff β : M.mem β A ↔ M.mem β η ∧ ∃ f, M.mem f S_seq ∧ M.PairMember I f β J ∧
          ∀ y, (∃ i, M.PairMember I i y f) ↔ ∃ x, M.mem x S ∧ M.PairMember I x y G := by
        refine (hA β).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φA, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_orderedPairMem_iff I, has_img_sat_l I, Definitional.Term.eval_newest,
          Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
        rfl
      obtain_dep ⟨α, hαA, hmin⟩ := hη.1.1.wellOrder.least A (fun a ha => ((hA_iff a).mp ha).1)
        ⟨α₀, (hA_iff α₀).mpr ⟨hα₀η, f, hfSeq, hfα₀, hImg⟩⟩
      obtain ⟨hαη, hWit⟩ := (hA_iff α).mp hαA
      refine ⟨α, (hφ S α).mpr ⟨hαη, hWit, fun β hβα hβW => ?_⟩⟩
      have hβη := hη.1.1.transitive α hαη β hβα
      rcases hmin β ((hA_iff β).mpr ⟨hβη, hβW⟩) with hsame | hlt
      · exact hη.1.1.wellOrder.linear.irrefl β hβη ((hZF.1.eq_of_same_members α β hsame) ▸ hβα)
      · exact hη.1.1.wellOrder.linear.irrefl α hαη
          (hη.1.1.wellOrder.linear.trans α hαη β hβη α hαη hlt hβα))
    (fun S _ α₁ α₂ h1 h2 => by
      obtain_dep ⟨h1η, hw1, _⟩ := (hφ S α₁).mp h1
      obtain_dep ⟨h2η, hw2, hm2⟩ := (hφ S α₂).mp h2
      obtain_dep ⟨h1η', hw1', hm1⟩ := (hφ S α₁).mp h1
      rcases hη.1.1.wellOrder.linear.compare α₁ h1η α₂ h2η with heq | h12 | h21
      · exact hZF.1.eq_of_same_members α₁ α₂ heq
      · exact False.elim (hm2 α₁ h12 hw1)
      · exact False.elim (hm1 α₂ h21 hw2))
    (fun S α _ h => ((hφ S α).mp h).1)
    (fun S₁ S₂ α hS1 hS2 h1 h2 => by
      obtain_dep ⟨_, ⟨f₁, _, hf1α, hI1⟩, _⟩ := (hφ S₁ α).mp h1
      obtain_dep ⟨_, ⟨f₂, _, hf2α, hI2⟩, _⟩ := (hφ S₂ α).mp h2
      have heq := hJ.2 f₁ f₂ α hf1α hf2α
      subst f₂
      apply hZF.1.eq_of_same_members
      intro x
      have hx1 : M.mem x S₁ → M.mem x S₂ := fun hxS1 => by
        obtain_dep ⟨y, _, hxy⟩ := hG.1.2.2 x ((hF S₁ hS1).1 x hxS1)
        obtain_dep ⟨x₂, hx2S, hx2y⟩ := (hI2 y).mp ((hI1 y).mpr ⟨x, hxS1, hxy⟩)
        exact (hG.2 x x₂ y hxy hx2y) ▸ hx2S
      have hx2 : M.mem x S₂ → M.mem x S₁ := fun hxS2 => by
        obtain_dep ⟨y, _, hxy⟩ := hG.1.2.2 x ((hF S₂ hS2).1 x hxS2)
        obtain_dep ⟨x₁, hx1S, hx1y⟩ := (hI1 y).mp ((hI2 y).mpr ⟨x, hxS2, hxy⟩)
        exact (hG.2 x x₁ y hxy hx1y) ▸ hx1S
      exact ⟨hx1, hx2⟩)

/-- 预先固定的接地决定条件池：`B_dec = Fn(ω, η, C_chk)`。 -/
noncomputable def B_dec_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω η C_chk B_dec : M.Domain) : Prop :=
  ∀ p, M.mem p B_dec ↔ Fn_d I ω η C_chk p

theorem b_dec_exists_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    (ω η C_chk : M.Domain) : ∃ B_dec, B_dec_d I ω η C_chk B_dec :=
  ZF.fn_set_l I hZF ω η C_chk

theorem b_dec_equinumerous_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω η C_chk B_dec : M.Domain} (hω : M.IsOmega ω)
    (hη : M.IsInfiniteCardinal I ω η) (hC : M.CardinalLessOrEqual I C_chk η)
    (hCne : ∃ c, M.mem c C_chk) (hB : B_dec_d I ω η C_chk B_dec) :
    M.Equinumerous I B_dec η := by
  let hKP := ZF.modelsKP hZF
  obtain ⟨c₀, hc₀⟩ := hCne
  obtain_dep ⟨P_sp, hP_sp⟩ := ZF.exists_cartesianProduct hZF I η C_chk
  have hP_le : M.CardinalLessOrEqual I P_sp η :=
    ZF.infinite_product_l I hZF hω hη (ZF.exists_inclusionInjection hZF I (fun _ h => h)) hC hP_sp
  have hB_le : M.CardinalLessOrEqual I B_dec η := by
    refine finite_subsets_card_le_l I hZF hω hη hP_le fun p hp => ?_
    have hFn := (hB p).mp hp
    refine ⟨fun a ha => ?_, hFn.2⟩
    obtain_dep ⟨ξ, c, hxc⟩ := hFn.1.1.1 a ha
    have hbd := hFn.1.2 ξ c ⟨a, hxc, ha⟩
    exact (hP_sp a).mpr ⟨ξ, hbd.1, c, hbd.2, hxc⟩
  -- 下界：单元素部分函数 `ξ ↦ {(ξ, c₀)}` 给出 `η ↪ B_dec`
  let ρSing : Env M 1 := ⟨fun _ => c₀, fun _ => c₀⟩
  let φSing : BinarySchema 1 := {
    code := closedₛ .existsE (.conj (𝒞.code .newest (.bound 2) (.bound 3))
      (.forallE (.iff (.mem .newest (.bound 2)) (Formula.extensionalEq .newest (.bound 1))))) }
  have hφSing ξ p : φSing.denote ρSing ξ p ↔ ∃ a, I.Codes a ξ c₀ ∧ ∀ z, M.mem z p ↔ z = a := by
    simp only [schema_eval, φSing, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      I.satisfies_code_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push]
    rfl
  have hη_le : M.CardinalLessOrEqual I η B_dec := by
    refine ZF.exists_setInjectionFromTo_of_denote hZF I φSing ρSing (source := η) (target := B_dec)
      (fun ξ _ => by
        obtain_dep ⟨a, ha⟩ := I.total ξ c₀
        obtain_dep ⟨q, hq⟩ := KP.exists_singleton hKP a
        exact ⟨q, (hφSing ξ q).mpr ⟨a, ha, hq⟩⟩)
      (fun ξ _ q₁ q₂ h1 h2 => by
        obtain_dep ⟨a₁, ha1, hq1⟩ := (hφSing ξ q₁).mp h1
        obtain_dep ⟨a₂, ha2, hq2⟩ := (hφSing ξ q₂).mp h2
        have he := I.unique ha1 ha2
        subst a₂
        exact hZF.1.eq_of_same_members q₁ q₂ fun z => (hq1 z).trans (hq2 z).symm)
      (fun ξ q hξ h => by
        obtain_dep ⟨a, ha, hq⟩ := (hφSing ξ q).mp h
        obtain_dep ⟨e₁, he₁, he₁ω⟩ := hω.1.1
        obtain_dep ⟨o₁, ho₁, ho₁ω⟩ := hω.1.2 e₁ he₁ω
        have ho₁_eq x : M.mem x o₁ ↔ x = e₁ :=
          ⟨fun hx => ((ho₁ x).mp hx).elim (fun hxe => False.elim (he₁ x hxe))
            (hZF.1.eq_of_same_members x e₁),
           fun hx => hx ▸ (ho₁ e₁).mpr (Or.inr fun _ => Iff.rfl)⟩
        obtain_dep ⟨c_map, hc_map⟩ := I.total a e₁
        obtain_dep ⟨g_map, hg_map⟩ := KP.exists_singleton hKP c_map
        have hg_inj : M.IsSetInjectionFromTo I g_map q o₁ := by
          refine ⟨⟨⟨fun z hz => ⟨a, e₁, ((hg_map z).mp hz) ▸ hc_map⟩,
            fun x y₁ y₂ ⟨b₁, hb1, hbg1⟩ ⟨b₂, hb2, hbg2⟩ => by
              have h1 := (hg_map b₁).mp hbg1
              have h2 := (hg_map b₂).mp hbg2
              subst b₁; subst b₂
              exact (I.injective hb1 hb2).2⟩, ?_, ?_⟩, ?_⟩
          · intro x
            constructor
            · intro hx
              have hxa := (hq x).mp hx
              subst x
              exact ⟨e₁, c_map, hc_map, (hg_map c_map).mpr rfl⟩
            · rintro ⟨y, b, hb, hbg⟩
              have heb := (hg_map b).mp hbg
              subst b
              obtain ⟨rfl, _⟩ := I.injective hb hc_map
              exact (hq x).mpr rfl
          · intro x hx
            have hxa := (hq x).mp hx
            subst x
            exact ⟨e₁, (ho₁_eq e₁).mpr rfl, c_map, hc_map, (hg_map c_map).mpr rfl⟩
          · intro x₁ x₂ y ⟨b₁, hb1, hbg1⟩ ⟨b₂, hb2, hbg2⟩
            have h1 := (hg_map b₁).mp hbg1
            have h2 := (hg_map b₂).mp hbg2
            subst b₁; subst b₂
            exact (I.injective hb1 hc_map).1.trans (I.injective hb2 hc_map).1.symm
        have hqFn : Fn_d I ω η C_chk q := by
          refine ⟨⟨⟨fun z hz => ⟨ξ, c₀, ((hq z).mp hz) ▸ ha⟩,
            fun x y₁ y₂ ⟨b₁, hb1, hbq1⟩ ⟨b₂, hb2, hbq2⟩ => by
              have h1 := (hq b₁).mp hbq1
              have h2 := (hq b₂).mp hbq2
              subst b₁; subst b₂
              exact (I.injective hb1 hb2).2⟩, ?_⟩, ⟨o₁, ho₁ω, g_map, hg_inj⟩⟩
          intro x y ⟨b, hb, hbq⟩
          have heb := (hq b).mp hbq
          subst b
          obtain ⟨rfl, rfl⟩ := I.injective hb ha
          exact ⟨hξ, hc₀⟩
        exact (hB q).mpr hqFn)
      (fun ξ₁ ξ₂ q _ _ h1 h2 => by
        obtain_dep ⟨a₁, ha1, hq1⟩ := (hφSing ξ₁ q).mp h1
        obtain_dep ⟨a₂, ha2, hq2⟩ := (hφSing ξ₂ q).mp h2
        have hmem : a₁ = a₂ := (hq2 a₁).mp ((hq1 a₁).mpr rfl)
        subst a₂
        exact (I.injective ha1 ha2).1)
  exact ZF.equinumerous_of_cardinalLessOrEqual hZF I hB_le hη_le

end DecidedPool

section StepRel

variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

/-- 被迫构造同时实现顶元为 `t` 的 ω-c.c. 预序：`(A, T)` 是预序、`t` 为顶元且存在内部 ω 使 `(A, T)` 满足 CCC。 -/
set_predicate ma_good_native_d / ma_good_m (A T t) in M using I satisfies ma_good_native_sat_l :=
  ⟪preord_sat_l(A, T) ∧ top_sat_l(A, T, t) ∧ ccc_exists_sat_l(A, T)⟫

end

theorem ma_good_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {n} (ρ : Env M n) (A T t : Term n) :
    Formula.satisfies ρ (ma_good_m A T t) ↔
      Preord_d M (A.eval ρ) (T.eval ρ) ∧
      (M.mem (t.eval ρ) (A.eval ρ) ∧ ∀ y, M.mem y (A.eval ρ) → Entry_d M y (t.eval ρ) (T.eval ρ)) ∧
      ∃ ω, M.IsOmega ω ∧ Ccc_d M I ω (A.eval ρ) (T.eval ρ) (A.eval ρ) :=
  ma_good_native_sat_l I hE ρ A T t

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任务函数 `τ : (κ × κ) → 𝒫(B_dec)` 在条件集 `B` 处的截断关系名称解码。 -/
set_predicate Ma_dec_rel_d / ma_dec_rel_m[𝒞] (B G_pair τ T) in M using I :=
  ⟪∀ v, v ∈ T ↔ ∃ u π S p, KPair_d(v, π, p) ∧ Formula.satisfies_orderedPairMem_iff(u, π, G_pair) ∧ Formula.satisfies_orderedPairMem_iff(u, S, τ) ∧ p ∈ S ∧ p ∈ B⟫

end

theorem ma_dec_rel_unique_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hE : Extensional M)
    {B G_pair τ T₁ T₂} (h1 : Ma_dec_rel_d I B G_pair τ T₁) (h2 : Ma_dec_rel_d I B G_pair τ T₂) :
    T₁ = T₂ :=
  hE.eq_of_same_members T₁ T₂ fun v => (h1 v).trans (h2 v).symm

theorem ma_dec_rel_exists_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (B G_pair τ : M.Domain) : ∃ T, Ma_dec_rel_d I B G_pair τ T := by
  let IK := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let φCol : BinarySchema 0 := {
    code := closedₛ .disj (.existsE (𝒞.code (.bound 2) .newest (.bound 1)))
      (.conj (.neg (.existsE (.existsE (𝒞.code (.bound 3) (.bound 1) .newest))))
        (Formula.extensionalEq .newest (.bound 1))) }
  let ρ0 : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  have hCol_iff w π : φCol.denote ρ0 w π ↔
      (∃ u, I.Codes w u π) ∨ ((¬ ∃ u π', I.Codes w u π') ∧ π = w) := by
    simp only [schema_eval, φCol, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      I.satisfies_code_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  obtain ⟨Ran, hRan⟩ := ZF.collection_exists_d hZF φCol ρ0 G_pair (fun w _ => by
    classical
    by_cases h : ∃ u π, I.Codes w u π
    · obtain_dep ⟨u, π, huπ⟩ := h
      exact ⟨π, (hCol_iff w π).mpr (Or.inl ⟨u, huπ⟩)⟩
    · exact ⟨w, (hCol_iff w w).mpr (Or.inr ⟨h, rfl⟩)⟩)
  obtain_dep ⟨Prod, hProd⟩ := ZF.exists_cartesianProduct hZF IK Ran B
  let ρSep : Env M 3 := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push G_pair).push τ
  let φSep : UnarySchema 3 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (kpair_m (.bound 4) (.bound 2) .newest)
        (.conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 2) (.bound 6))
          (.conj (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) (.bound 5))
            (.conj (.mem .newest (.bound 1)) (.mem .newest (.bound 7))))))))) }
  obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d hZF φSep ρSep Prod
  refine ⟨T, fun v => (hT v).trans ?_⟩
  have hSep_iff : φSep.denote ρSep v ↔
      ∃ u π S p, KPair_d M v π p ∧ M.PairMember I u π G_pair ∧ M.PairMember I u S τ ∧
        M.mem p S ∧ M.mem p B := by
    simp only [schema_eval, φSep, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push]
    rfl
  change M.mem v Prod ∧ φSep.denote ρSep v ↔ _
  rw [hSep_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain_dep ⟨u, π, S, p, hvp, ⟨w, hw, hwG⟩, _, _, hpB⟩ := h
  obtain_dep ⟨π', hπ'Ran, hwCol⟩ := hRan w hwG
  have hπRan : M.mem π Ran := by
    rcases (hCol_iff w π').mp hwCol with ⟨u', hu'⟩ | ⟨hno, _⟩
    · have heq := (I.injective hw hu').2
      exact heq ▸ hπ'Ran
    · exact False.elim (hno ⟨u, π, hw⟩)
  exact (hProd v).mpr ⟨π, hπRan, p, hpB, hvp⟩

section
variable {M : Structure.{u}}

private set_predicate ma_step_body_native_d / ma_step_body_m (B R e A_κ T_dec T_triv v) in M satisfies ma_step_body_shape_l :=
  ⟪∃ π p, kpair_sat_l(v, π, p) ∧ p ∈ B ∧ ((∃ q, entry_sat_l(π, q, T_dec) ∧ entry_sat_l(p, q, R)) ∧
    force_closed_read_l[⟨(ma_good_m (.bound 1) (.bound 2) .newest : Formula 1 3), ma_good_m_freeClosed _ _ _ rfl rfl rfl⟩] (consₛ(e, consₛ(A_κ,
    constₛ(1, T_dec))), B, R, B, p, T_dec) ∨ (∃ s, entry_sat_l(π, s, T_triv) ∧ entry_sat_l(p, s, R)) ∧
    force_closed_read_l[⟨(.neg (ma_good_m (.bound 1) (.bound 2) .newest : Formula 1 3) : Formula 1 3), ma_good_m_freeClosed _ _ _ rfl rfl rfl⟩]
    (consₛ(e, consₛ(A_κ, constₛ(1, T_dec))), B, R, B, p, T_dec))⟫

end

private theorem ma_step_body_sat_l (hE : Extensional M) {n} (ρ : Env M n)
    (B R e A_κ T_dec T_triv v : Term n) :
    Formula.satisfies ρ (ma_step_body_m B R e A_κ T_dec T_triv v) ↔
      ∃ π p, KPair_d M (v.eval ρ) π p ∧ M.mem p (B.eval ρ) ∧
        (((∃ q, Entry_d M π q (T_dec.eval ρ) ∧ Entry_d M p q (R.eval ρ)) ∧
            Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) (ma_good_m (.bound 1) (.bound 2) .newest)
              (top_env_l (A_κ.eval ρ) (T_dec.eval ρ) (e.eval ρ)) p) ∨
         ((∃ q, Entry_d M π q (T_triv.eval ρ) ∧ Entry_d M p q (R.eval ρ)) ∧
            Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
              (top_env_l (A_κ.eval ρ) (T_dec.eval ρ) (e.eval ρ)) p)) := by
  have env_eq (A T t : M.Domain) :
      (⟨Surface.sp_cons t (Surface.sp_cons A (fun _ => T)), fun _ => T⟩ : Env M 3) = top_env_l A T t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), rfl⟩
  simp only [ma_step_body_shape_l hE, ma_step_body_native_d, env_eq]

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 安全的 MA 迭代步关系名称：若条件迫使解码关系 `T_dec` 是顶元为 `e` 的 ω-c.c. 预序，取 `T_dec`；
否则（即迫使失败）回退至不可区分预序名称 `T_triv`。 -/
set_predicate Ma_step_rel_d / ma_step_rel_m[𝒞] (B R e A_κ G_pair T_triv τ T) in M using I :=
  ⟪∃ T_dec, ma_dec_rel_sat_l(B, G_pair, τ, T_dec) ∧ ∀ v, v ∈ T ↔
    ma_step_body_sat_l(B, R, e, A_κ, T_dec, T_triv, v)⟫

end


theorem ma_step_rel_unique_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hE : Extensional M)
    {B R e A_κ G_pair T_triv τ T₁ T₂}
    (h1 : Ma_step_rel_d I B R e A_κ G_pair T_triv τ T₁)
    (h2 : Ma_step_rel_d I B R e A_κ G_pair T_triv τ T₂) : T₁ = T₂ := by
  obtain_dep ⟨D₁, hD1, hv1⟩ := h1
  obtain_dep ⟨D₂, hD2, hv2⟩ := h2
  have heq := ma_dec_rel_unique_l I hE hD1 hD2
  subst D₂
  exact hE.eq_of_same_members T₁ T₂ fun v => (hv1 v).trans (hv2 v).symm

theorem ma_step_rel_exists_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (B R e A_κ G_pair T_triv τ : M.Domain) :
    ∃ T, Ma_step_rel_d I B R e A_κ G_pair T_triv τ T := by
  let hKP := ZF.modelsKP hZF
  let IK := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨T_dec, hDec⟩ := ma_dec_rel_exists_l hZF I B G_pair τ
  obtain ⟨D₁, hD₁⟩ := coord_exists_l M hZF T_dec
  obtain ⟨D₂, hD₂⟩ := coord_exists_l M hZF T_triv
  obtain ⟨P₂, hP₂⟩ := KP.exists_pair hKP D₁ D₂
  obtain ⟨D_π, hD_π⟩ := KP.exists_union hKP P₂
  obtain_dep ⟨Prod, hProd⟩ := ZF.exists_cartesianProduct hZF IK D_π B
  let ρSep : Env M 6 := (((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push e).push A_κ).push T_dec).push T_triv
  let φSep : UnarySchema 6 := {
    code := closedₛ ma_step_body_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d hZF φSep ρSep Prod
  refine ⟨T, T_dec, hDec, fun v => (hT v).trans ?_⟩
  have hSep_iff : φSep.denote ρSep v ↔
      ∃ π p, KPair_d M v π p ∧ M.mem p B ∧
        (((∃ q, Entry_d M π q T_dec ∧ Entry_d M p q R) ∧
            Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p) ∨
         ((∃ q, Entry_d M π q T_triv ∧ Entry_d M p q R) ∧
            Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p)) := by
    simp only [schema_eval, φSep]
    rw [ma_step_body_sat_l hZF.1]
    simp only [Definitional.Term.eval_newest, Term.eval_bound_zero_push,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
      Term.eval_bound_four_push, Term.eval_bound_five_push, Term.eval_bound_six_push, ρSep]
    simp only [Term.eval_bound]
  change M.mem v Prod ∧ φSep.denote ρSep v ↔ _
  rw [hSep_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain_dep ⟨π, p, hvp, hpB, hbr⟩ := h
  have hπDom : M.mem π D_π := by
    rcases hbr with ⟨⟨q, hπq, _⟩, _⟩ | ⟨⟨q, hπq, _⟩, _⟩
    · exact (hD_π π).mpr ⟨D₁, (hP₂ D₁).mpr (Or.inl rfl), (hD₁ π).mpr ⟨q, hπq⟩⟩
    · exact (hD_π π).mpr ⟨D₂, (hP₂ D₂).mpr (Or.inr rfl), (hD₂ π).mpr ⟨q, hπq⟩⟩
  exact (hProd v).mpr ⟨π, hπDom, p, hpB, hvp⟩

end StepRel

section ForcingValidation

variable {M : Structure.{u}}

theorem ma_dec_rel_name_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {e κ K_sq P_chk G_pair B τ T_dec : M.Domain}
    (heB : M.mem e B) (hPair : Check_pair_d M I e κ K_sq P_chk G_pair)
    (hDec : Ma_dec_rel_d I B G_pair τ T_dec) : Name_d M B T_dec := by
  apply check_pair_name_pool_l hZF heB (fun π hπ => let ⟨u, _, hC⟩ := (hPair.2.1 π).mp hπ; ⟨u, hC⟩)
  intro v hv
  obtain_dep ⟨u, π, S, p, hvp, huπ, _, _, hpB⟩ := (hDec v).mp hv
  exact ⟨π, p, hvp, (hPair.2.1 π).mpr ⟨u, ((hPair.2.2.2 u π).mp huπ).1, ((hPair.2.2.2 u π).mp huπ).2⟩, hpB⟩

theorem ma_step_rel_name_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {e κ K_sq P_chk G_pair T_triv A_κ B R τ T : M.Domain}
    (heB : M.mem e B) (hPair : Check_pair_d M I e κ K_sq P_chk G_pair)
    (hTriv : Check_d M e K_sq T_triv)
    (hStep : Ma_step_rel_d I B R e A_κ G_pair T_triv τ T) : Name_d M B T := by
  have hI : Mem_ind_d M := check_ind_l M hZF
  have hP := KP.exists_pair (ZF.modelsKP hZF)
  apply check_pair_name_pool_l hZF heB (fun π hπ => let ⟨u, _, hC⟩ := (hPair.2.1 π).mp hπ; ⟨u, hC⟩)
  intro v hv
  obtain_dep ⟨T_dec, hDec, hvT⟩ := hStep
  obtain_dep ⟨π, p, hvp, hpB, hbr⟩ := (hvT v).mp hv
  have hπP : M.mem π P_chk := by
    rcases hbr with ⟨⟨q, ⟨w, hwp, hwD⟩, _⟩, _⟩ | ⟨⟨q, ⟨w, hwp, hwT⟩, _⟩, _⟩
    · obtain_dep ⟨u, π', S, p', hwp', huπ, _, _, _⟩ := (hDec w).mp hwD
      obtain ⟨rfl, _⟩ := kpair_injective_l M hwp hwp'
      exact (hPair.2.1 π).mpr ⟨u, ((hPair.2.2.2 u π).mp huπ).1, ((hPair.2.2.2 u π).mp huπ).2⟩
    · obtain_dep ⟨_, u, huK, huπ⟩ := (check_entry_l M hZF.1 hI hP hTriv π q).mp ⟨w, hwp, hwT⟩
      exact (hPair.2.1 π).mpr ⟨u, huK, huπ⟩
  exact ⟨π, p, hvp, hπP, hpB⟩

theorem ma_step_rel_val_eq_l {B R : M.Domain} (O : Cond_order_d M B R B) (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {e A_κ G_pair T_triv τ T T_dec : M.Domain}
    (hA : Name_d M B A_κ) (hDecName : Name_d M B T_dec) (heName : Name_d M B e)
    (hDec : Ma_dec_rel_d I B G_pair τ T_dec)
    (hStep : ∀ v, M.mem v T ↔ ∃ π p, KPair_d M v π p ∧ M.mem p B ∧
      (((∃ q, Entry_d M π q T_dec ∧ Entry_d M p q R) ∧
          Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p) ∨
       ((∃ q, Entry_d M π q T_triv ∧ Entry_d M p q R) ∧
          Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p)))
    {U : M.Domain → Prop} (hU : Generic_d M B R B U)
    {V_dec V_step : (extension_l M hZF B R B U).Domain}
    (hVd : Qval_d M B R B U T_dec V_dec) (hVs : Qval_d M B R B U T V_step)
    {p₀} (hp₀ : U p₀)
    (hF : Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p₀) :
    V_step = V_dec := by
  have hG : (ma_good_m (.bound 1) (.bound 2) (.newest : Term 3)).FreeClosed :=
    ma_good_m_freeClosed _ _ _ rfl rfl rfl
  have hEnvNames : ∀ t : Term 3, Name_d M B (t.eval (top_env_l A_κ T_dec e)) := fun t => by
    cases t with
    | free _ => exact hDecName
    | bound i => exact Fin.cases heName (Fin.cases hA (fun _ => hDecName)) i
  have hReg := forces_regular_l O hZF (ma_good_m (.bound 1) (.bound 2) .newest)
    (top_env_l A_κ T_dec e) hEnvNames
  let ξ : Env (extension_l M hZF B R B U) 3 :=
    qenv_l hZF (top_env_l A_κ T_dec e) hEnvNames
  have hξ : Env_val_d hZF (top_env_l A_κ T_dec e) ξ :=
    qenv_val_l hZF (top_env_l A_κ T_dec e) hEnvNames
  have hSat : Formula.satisfies ξ (ma_good_m (.bound 1) (.bound 2) .newest) :=
    (forcing_truth_l O hZF hU _ hG _ ξ hξ).mp ⟨p₀, hp₀, hF⟩
  apply (extension_ext_l O hZF hU).eq_of_same_members
  intro x
  constructor
  · intro hx
    obtain_dep ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩ := (qval_mem_l O hZF hU hVs).mp hx
    obtain_dep ⟨π', p', hvp', _, hbr⟩ := (hStep v).mp hvT
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hvp hvp'
    rcases hbr with ⟨⟨q, hπq, hpq⟩, _⟩ | ⟨_, hneg⟩
    · obtain_dep ⟨w, hw, hwD⟩ := hπq
      obtain_dep ⟨_, _, _, q', hwq, _, _, _, hqB⟩ := (hDec w).mp hwD
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw hwq
      exact (qval_mem_l O hZF hU hVd).mpr ⟨π, q, ⟨w, hw, hwD⟩, hU.upward p q hpU hqB hpq, hπx⟩
    · have hFalse := (Formula.satisfies_neg_iff ξ _).mp
        ((forcing_truth_l O hZF hU (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
          (by simpa only [Definitional.Formula.FreeClosed] using hG)
          _ ξ hξ).mp ⟨p, hpU, hneg⟩)
      exact False.elim (hFalse hSat)
  · intro hx
    obtain_dep ⟨π, q, hπq, hqU, hπx⟩ := (qval_mem_l O hZF hU hVd).mp hx
    obtain_dep ⟨p, hpU, hpq, hpp₀⟩ := hU.directed q p₀ hqU hp₀
    have hp' := hU.proper p hpU
    have hF_p : Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p :=
      hReg.1 p₀ p (hU.proper p₀ hp₀).1 ⟨hp'.1, hp'.2, hpp₀⟩ hF
    obtain_dep ⟨v, hvp⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total π p
    have hvT : M.mem v T := (hStep v).mpr ⟨π, p, hvp, hp'.1, Or.inl ⟨⟨q, hπq, hpq⟩, hF_p⟩⟩
    exact (qval_mem_l O hZF hU hVs).mpr ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩

theorem ma_step_rel_val_triv_l {B R : M.Domain} (O : Cond_order_d M B R B) (hZF : M.Models ZF)
    {e K_sq A_κ T_triv T T_dec : M.Domain}
    (heB : M.mem e B) (hA : Name_d M B A_κ) (hDecName : Name_d M B T_dec) (heName : Name_d M B e)
    (hTriv : Check_d M e K_sq T_triv)
    (hStep : ∀ v, M.mem v T ↔ ∃ π p, KPair_d M v π p ∧ M.mem p B ∧
      (((∃ q, Entry_d M π q T_dec ∧ Entry_d M p q R) ∧
          Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p) ∨
       ((∃ q, Entry_d M π q T_triv ∧ Entry_d M p q R) ∧
          Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p)))
    {U : M.Domain → Prop} (hU : Generic_d M B R B U)
    {V_triv V_step : (extension_l M hZF B R B U).Domain}
    (hVt : Qval_d M B R B U T_triv V_triv) (hVs : Qval_d M B R B U T V_step)
    {p₀} (hp₀ : U p₀)
    (hFneg : Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p₀) :
    V_step = V_triv := by
  have hG : (ma_good_m (.bound 1) (.bound 2) (.newest : Term 3)).FreeClosed :=
    ma_good_m_freeClosed _ _ _ rfl rfl rfl
  have hEnvNames : ∀ t : Term 3, Name_d M B (t.eval (top_env_l A_κ T_dec e)) := fun t => by
    cases t with
    | free _ => exact hDecName
    | bound i => exact Fin.cases heName (Fin.cases hA (fun _ => hDecName)) i
  have hReg := forces_regular_l O hZF (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
    (top_env_l A_κ T_dec e) hEnvNames
  let ξ : Env (extension_l M hZF B R B U) 3 :=
    qenv_l hZF (top_env_l A_κ T_dec e) hEnvNames
  have hξ : Env_val_d hZF (top_env_l A_κ T_dec e) ξ :=
    qenv_val_l hZF (top_env_l A_κ T_dec e) hEnvNames
  have hNotSat : ¬ Formula.satisfies ξ (ma_good_m (.bound 1) (.bound 2) .newest) :=
    (Formula.satisfies_neg_iff ξ _).mp
      ((forcing_truth_l O hZF hU (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
        (by simpa only [Definitional.Formula.FreeClosed] using hG)
        _ ξ hξ).mp ⟨p₀, hp₀, hFneg⟩)
  have hI : Mem_ind_d M := check_ind_l M hZF
  have hP := KP.exists_pair (ZF.modelsKP hZF)
  apply (extension_ext_l O hZF hU).eq_of_same_members
  intro x
  constructor
  · intro hx
    obtain_dep ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩ := (qval_mem_l O hZF hU hVs).mp hx
    obtain_dep ⟨π', p', hvp', _, hbr⟩ := (hStep v).mp hvT
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hvp hvp'
    rcases hbr with ⟨_, hpos⟩ | ⟨⟨q, hπq, hpq⟩, _⟩
    · exact False.elim (hNotSat ((forcing_truth_l O hZF hU _ hG _ ξ hξ).mp ⟨p, hpU, hpos⟩))
    · obtain_dep ⟨hqe, _, _, _⟩ := (check_entry_l M hZF.1 hI hP hTriv π q).mp hπq
      subst q
      exact (qval_mem_l O hZF hU hVt).mpr ⟨π, e, hπq, hU.upward p e hpU heB hpq, hπx⟩
  · intro hx
    obtain_dep ⟨π, q, hπq, hqU, hπx⟩ := (qval_mem_l O hZF hU hVt).mp hx
    obtain_dep ⟨p, hpU, hpq, hpp₀⟩ := hU.directed q p₀ hqU hp₀
    have hp' := hU.proper p hpU
    have hFn_p : Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p :=
      hReg.1 p₀ p (hU.proper p₀ hp₀).1 ⟨hp'.1, hp'.2, hpp₀⟩ hFneg
    obtain_dep ⟨v, hvp⟩ := (kpair_interpretation_l M hZF.1 hP).total π p
    have hvT : M.mem v T := (hStep v).mpr ⟨π, p, hvp, hp'.1, Or.inr ⟨⟨q, hπq, hpq⟩, hFn_p⟩⟩
    exact (qval_mem_l O hZF hU hVs).mpr ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩

theorem ma_step_rel_forces_l {B R : M.Domain} (O : Cond_order_d M B R B) (hZF : M.Models ZF)
    {e κ K_sq P_chk G_pair T_triv A_κ τ T : M.Domain}
    (he : ∀ x, ¬ M.mem x e) (heB : M.mem e B) (heκ : M.mem e κ)
    (hA : Check_d M e κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      e κ K_sq P_chk G_pair)
    (hTriv : Check_d M e K_sq T_triv)
    (hStep : Ma_step_rel_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      B R e A_κ G_pair T_triv τ T) :
    Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T e) e ∧
    Forces_d M B R B (preord_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) e ∧
    Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T e) e ∧
    Forces_d M B R B (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) e := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have heName : Name_d M B e := check_name_l M (check_range_l M hZF) heB (check_empty_l hZF he)
  have hAName : Name_d M B A_κ := check_name_l M (check_range_l M hZF) heB hA
  have hTName : Name_d M B T := ma_step_rel_name_l hZF I heB hPair hTriv hStep
  have hhne : e ≠ B := fun h => KP.mem_irrefl_d (ZF.modelsKP hZF) B (h ▸ heB)
  have hG : (ma_good_m (.bound 1) (.bound 2) (.newest : Term 3)).FreeClosed :=
    ma_good_m_freeClosed _ _ _ rfl rfl rfl
  let ρ : Env M 11 :=
    ((((((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push T).push τ).push T_triv).push G_pair).push P_chk).push K_sq).push A_κ).push κ).push e
  let e_args : Fin 3 → Term 11 := Fin.cases (.bound 0) (Fin.cases (.bound 2) (fun _ => .bound 8))
  let α : Formula 1 11 :=
    .conj (Formula.isEmpty (.bound 0))
      (.conj (.mem (.bound 0) (.bound 10))
        (.conj (.mem (.bound 0) (.bound 1))
          (.conj (check_m (.bound 0) (.bound 1) (.bound 2))
            (.conj (check_pair_m kpair_convention_l (.bound 0) (.bound 1) (.bound 3) (.bound 4) (.bound 5))
              (.conj (check_m (.bound 0) (.bound 3) (.bound 6))
                (ma_step_rel_m kpair_convention_l (.bound 10) (.bound 9) (.bound 0) (.bound 2)
                  (.bound 5) (.bound 6) (.bound 7) (.bound 8)))))))
  have hα : α.FreeClosed := by
    simp only [α, Definitional.Formula.FreeClosed]
    exact_pack ⟨Formula.isEmpty_freeClosed _ rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, check_m_freeClosed _ _ _ rfl rfl rfl,
      check_pair_m_freeClosed kpair_convention_l _ _ _ _ _ rfl rfl rfl rfl rfl,
      check_m_freeClosed _ _ _ rfl rfl rfl,
      ma_step_rel_m_freeClosed kpair_convention_l _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have raw (K : Structure.{u}) (hK : K.Models ZF) (η : Env K 11) :
      Formula.satisfies η α ↔
        (∀ x, ¬ K.mem x (η.bound 0)) ∧ K.mem (η.bound 0) (η.bound 10) ∧ K.mem (η.bound 0) (η.bound 1) ∧
        Check_d K (η.bound 0) (η.bound 1) (η.bound 2) ∧
        Check_pair_d K (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK)))
          (η.bound 0) (η.bound 1) (η.bound 3) (η.bound 4) (η.bound 5) ∧
        Check_d K (η.bound 0) (η.bound 3) (η.bound 6) ∧
        Ma_step_rel_d (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK)))
          (η.bound 10) (η.bound 9) (η.bound 0) (η.bound 2)
          (η.bound 5) (η.bound 6) (η.bound 7) (η.bound 8) := by
    let J_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
    simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_isEmpty_iff, Formula.satisfies_mem_iff,
      check_sat_l K hK.1, check_pair_sat_l K J_K hK.1, ma_step_rel_sat_l J_K hK.1]
    rfl
  have names : ∀ i : Fin 3, Name_d M B ((e_args i).eval ρ) :=
    Fin.cases heName (Fin.cases hAName (fun _ => hTName))
  have hMain : Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T e) e := by
    have hf := forces_of_generics_l (ma_good_m (.bound 1) (.bound 2) .newest) hG α hα e_args
      (.bound 10) (.bound 9) (.bound 10) (.bound 0)
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
      (fun K hK η O' _ _ _ hRaw U hU heU ξ hξ => ?_) hZF ρ O names heB hhne
      ((raw M hZF ρ).mpr ⟨he, heB, heκ, hA, hPair, hTriv, hStep⟩)
    · exact (forces_env_l hZF.1 (ma_good_m (.bound 1) (.bound 2) .newest) hG
        ⟨fun i => (e_args i).eval ρ, ρ.free⟩ (top_env_l A_κ T e)
        (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) e).mp hf
    · let J_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
      obtain_dep ⟨he', heB', heκ', hA', hPair', hTriv', hStep'⟩ := (raw K hK η).mp hRaw
      have hStepCopy := hStep'
      let E := extension_l K hK ((Term.bound 10).eval η) ((Term.bound 9).eval η) ((Term.bound 10).eval η) U
      have hEZF : E.Models ZF := preserves_zf_l O' hK hU
      have hEext : Extensional E := extension_ext_l O' hK hU
      have hKP_E := ZF.modelsKP hEZF
      let J_E := kpair_interpretation_l E hEext (KP.exists_pair hKP_E)
      obtain_dep ⟨j, hj_val, hj_mem, hj_inj⟩ := check_map_l O' hK hU heU
      have hEv0 : ξ.bound 0 = j (η.bound 0) :=
        qval_unique_l (hξ 0) (hj_val (η.bound 0) (η.bound 0) (check_empty_l hK he'))
      have hEv1 : ξ.bound 1 = j (η.bound 1) :=
        qval_unique_l (hξ 1) (hj_val (η.bound 1) (η.bound 2) hA')
      have hVs : Qval_d K (η.bound 10) (η.bound 9) (η.bound 10) U (η.bound 8) (ξ.bound 2) := hξ 2
      obtain_dep ⟨T_dec, hDec', hvStep⟩ := hStep'
      have heName' : Name_d K (η.bound 10) (η.bound 0) :=
        check_name_l K (check_range_l K hK) heB' (check_empty_l hK he')
      have hAName' : Name_d K (η.bound 10) (η.bound 2) :=
        check_name_l K (check_range_l K hK) heB' hA'
      have hDecName : Name_d K (η.bound 10) T_dec :=
        ma_dec_rel_name_l hK J_K heB' hPair' hDec'
      have hEnvNames' : ∀ t : Term 3,
          Name_d K (η.bound 10) (t.eval (top_env_l (η.bound 2) T_dec (η.bound 0))) := fun t => by
        cases t with
        | free _ => exact hDecName
        | bound i => exact Fin.cases heName' (Fin.cases hAName' (fun _ => hDecName)) i
      let ξ_dec : Env E 3 := qenv_l hK (top_env_l (η.bound 2) T_dec (η.bound 0)) hEnvNames'
      have hξ_dec : Env_val_d hK (top_env_l (η.bound 2) T_dec (η.bound 0)) ξ_dec :=
        qenv_val_l hK (top_env_l (η.bound 2) T_dec (η.bound 0)) hEnvNames'
      have hVd : Qval_d K (η.bound 10) (η.bound 9) (η.bound 10) U T_dec (ξ_dec.bound 2) :=
        hξ_dec (.bound 2)
      have hDecEv0 : ξ_dec.bound 0 = j (η.bound 0) :=
        qval_unique_l (hξ_dec (.bound 0)) (hj_val (η.bound 0) (η.bound 0) (check_empty_l hK he'))
      have hDecEv1 : ξ_dec.bound 1 = j (η.bound 1) :=
        qval_unique_l (hξ_dec (.bound 1)) (hj_val (η.bound 1) (η.bound 2) hA')
      classical
      by_cases hGood : Formula.satisfies ξ_dec (ma_good_m (.bound 1) (.bound 2) .newest)
      · obtain_dep ⟨p₀, hp₀, hFp₀⟩ :=
          (forcing_truth_l O' hK hU (ma_good_m (.bound 1) (.bound 2) .newest) hG
            (top_env_l (η.bound 2) T_dec (η.bound 0)) ξ_dec hξ_dec).mpr hGood
        have hEqV : ξ.bound 2 = ξ_dec.bound 2 :=
          ma_step_rel_val_eq_l O' hK J_K hAName' hDecName heName' hDec' hvStep hU hVd hVs hp₀ hFp₀
        apply (ma_good_sat_l J_E hEext ξ (.bound 1) (.bound 2) .newest).mpr
        change Preord_d E (ξ.bound 1) (ξ.bound 2) ∧
          (E.mem (ξ.bound 0) (ξ.bound 1) ∧ ∀ y, E.mem y (ξ.bound 1) → Entry_d E y (ξ.bound 0) (ξ.bound 2)) ∧
          ∃ ω_E, E.IsOmega ω_E ∧ Ccc_d E J_E ω_E (ξ.bound 1) (ξ.bound 2) (ξ.bound 1)
        rw [hEv0, hEv1, hEqV, ← hDecEv0, ← hDecEv1]
        exact (ma_good_sat_l J_E hEext ξ_dec (.bound 1) (.bound 2) .newest).mp hGood
      · have hNegSat : Formula.satisfies ξ_dec (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) :=
          (Formula.satisfies_neg_iff ξ_dec _).mpr hGood
        obtain_dep ⟨p₀, hp₀, hFnp₀⟩ :=
          (forcing_truth_l O' hK hU (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
            (by simpa only [Definitional.Formula.FreeClosed] using hG)
            (top_env_l (η.bound 2) T_dec (η.bound 0)) ξ_dec hξ_dec).mpr hNegSat
        have hVt : Qval_d K (η.bound 10) (η.bound 9) (η.bound 10) U (η.bound 6) (j (η.bound 3)) :=
          hj_val (η.bound 3) (η.bound 6) hTriv'
        have hEqV : ξ.bound 2 = j (η.bound 3) :=
          ma_step_rel_val_triv_l O' hK heB' hAName' hDecName heName' hTriv'
            hvStep hU hVt hVs hp₀ hFnp₀
        have hProdE : E.IsCartesianProduct J_E (j (η.bound 3)) (j (η.bound 1)) (j (η.bound 1)) :=
          image_product_l j hj_inj hj_mem hPair'.1
        have hEntryK {x y : E.Domain} (hx : E.mem x (j (η.bound 1))) (hy : E.mem y (j (η.bound 1))) :
            Entry_d E x y (j (η.bound 3)) := by
          obtain_dep ⟨v, hvC⟩ := J_E.total x y
          have hvK : KPair_d E v x y := by
            let δ : Env E 3 := ((⟨fun _ => v, fun _ => v⟩ : Env E 1).push x).push y
            exact (kpair_sat_l E hEext δ (.bound 2) (.bound 1) .newest).mp
              ((J_E.satisfies_code_iff δ (.bound 2) (.bound 1) .newest).mpr hvC)
          exact ⟨v, hvK, (hProdE v).mpr ⟨x, hx, y, hy, hvK⟩⟩
        apply (ma_good_sat_l J_E hEext ξ (.bound 1) (.bound 2) .newest).mpr
        change Preord_d E (ξ.bound 1) (ξ.bound 2) ∧
          (E.mem (ξ.bound 0) (ξ.bound 1) ∧ ∀ y, E.mem y (ξ.bound 1) → Entry_d E y (ξ.bound 0) (ξ.bound 2)) ∧
          ∃ ω_E, E.IsOmega ω_E ∧ Ccc_d E J_E ω_E (ξ.bound 1) (ξ.bound 2) (ξ.bound 1)
        rw [hEv0, hEv1, hEqV]
        refine ⟨⟨fun x hx => hEntryK hx hx, fun x _ z hx _ hz _ _ => hEntryK hx hz⟩,
          ⟨(image_member_l j hj_inj hj_mem).mpr heκ',
            fun y hy => hEntryK hy ((image_member_l j hj_inj hj_mem).mpr heκ')⟩, ?_⟩
        obtain ⟨ω_E, hωE⟩ := ZF.exists_omega hEZF
        refine ⟨ω_E, hωE, fun A hAnti => ?_⟩
        have hSubsing : ∀ p q, E.mem p A → E.mem q A → p = q := fun p q hpA hqA => by
          obtain_dep ⟨hpK, hpNe⟩ := hAnti.1 p hpA
          obtain_dep ⟨hqK, _⟩ := hAnti.1 q hqA
          exact hAnti.2 p q hpA hqA ⟨p, ⟨hpK, hpNe, hEntryK hpK hpK⟩, hEntryK hpK hqK⟩
        by_cases hAne : ∃ a, E.mem a A
        · obtain_dep ⟨a, haA⟩ := hAne
          obtain_dep ⟨e₀, _, he₀ω⟩ := hωE.1.1
          obtain_dep ⟨cp, hcp⟩ := J_E.total a e₀
          obtain_dep ⟨F_inj, hF_inj⟩ := KP.exists_singleton hKP_E cp
          refine ⟨F_inj, ⟨⟨⟨fun z hz => ⟨a, e₀, ((hF_inj z).mp hz) ▸ hcp⟩,
            fun x y₁ y₂ ⟨b₁, hb1, hbf1⟩ ⟨b₂, hb2, hbf2⟩ => by
              have h1 := (hF_inj b₁).mp hbf1
              have h2 := (hF_inj b₂).mp hbf2
              subst b₁; subst b₂
              exact (J_E.injective hb1 hb2).2⟩, ?_, ?_⟩, ?_⟩⟩
          · intro x
            constructor
            · intro hxA
              have hxa := hSubsing x a hxA haA
              subst x
              exact ⟨e₀, cp, hcp, (hF_inj cp).mpr rfl⟩
            · rintro ⟨y, b, hb, hbf⟩
              have heb := (hF_inj b).mp hbf
              subst b
              obtain ⟨rfl, _⟩ := J_E.injective hb hcp
              exact haA
          · intro x hx
            have hxa := hSubsing x a hx haA
            subst x
            exact ⟨e₀, he₀ω, cp, hcp, (hF_inj cp).mpr rfl⟩
          · intro x₁ x₂ y ⟨b₁, hb1, hbf1⟩ ⟨b₂, hb2, hbf2⟩
            have h1 := (hF_inj b₁).mp hbf1
            have h2 := (hF_inj b₂).mp hbf2
            subst b₁; subst b₂
            exact (J_E.injective hb1 hcp).1.trans (J_E.injective hb2 hcp).1.symm
        · exact ZF.exists_inclusionInjection hEZF J_E
            (fun x hx => False.elim (hAne ⟨x, hx⟩))
  have hAllNames : ∀ t : Term 3, Name_d M B (t.eval (top_env_l A_κ T e)) := fun t => by
    cases t with
    | free _ => exact hTName
    | bound i => exact Fin.cases heName (Fin.cases hAName (fun _ => hTName)) i
  have h12 := (forces_conj_l (preord_m (.bound 1) (.bound 2))
    (.conj (top_m (.bound 1) (.bound 2) .newest) (ccc_exists_m (.bound 1) (.bound 2)))
    (top_env_l A_κ T e) e).mp hMain
  have h23 := (forces_conj_l (top_m (.bound 1) (.bound 2) .newest)
    (ccc_exists_m (.bound 1) (.bound 2)) (top_env_l A_κ T e) e).mp h12.2
  let j_shift : Fin 2 → Term 3 := Fin.cases (.bound 1) (fun _ => .bound 2)
  have hj_cl : ∀ i : Fin 2, (j_shift i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  have hPre_ord : Forces_d M B R B (preord_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) e := by
    let ψ : Formula 1 2 := preord_m (.bound 0) (.bound 1)
    have hψ : ψ.FreeClosed := preord_m_freeClosed _ _ rfl rfl
    let χ : Formula 1 3 := ψ.bind j_shift
    have hχ : χ.FreeClosed := (Definitional.Formula.freeClosed_bind_iff_of_closed _ hj_cl _).mpr hψ
    let φ : Formula 1 3 := .imp (preord_m (.bound 1) (.bound 2)) χ
    have hφ : φ.FreeClosed := ⟨preord_m_freeClosed _ _ rfl rfl, hχ⟩
    have hImp := forces_zf_valid_l O hZF φ hφ (fun K hK η => by
      apply (Formula.satisfies_imp_iff _ _ _).mpr
      intro hpre
      apply (Formula.satisfies_bind _ _ _).mpr
      exact (preord_sat_l hK.1 _ _ _).mpr ((preord_sat_l hK.1 η (.bound 1) (.bound 2)).mp hpre))
      (top_env_l A_κ T e) (fun i => hAllNames (.bound i)) heB hhne
    have hc := forces_mp_l hZF.1 (forces_regular_l O hZF _ _ hAllNames).1
      (forces_regular_l O hZF χ _ hAllNames) heB hhne hImp h12.1
    exact (forces_env_l hZF.1 ψ hψ _ (ord_env_l M A_κ T)
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) e).mp
      ((forces_bind_l hZF.1 ψ j_shift (top_env_l A_κ T e) e).mp hc)
  have hCcc_ord : Forces_d M B R B (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) e := by
    let ψ : Formula 1 2 := ccc_exists_m (.bound 0) (.bound 1)
    have hψ : ψ.FreeClosed := ccc_exists_m_freeClosed _ _ rfl rfl
    let χ : Formula 1 3 := ψ.bind j_shift
    have hχ : χ.FreeClosed := (Definitional.Formula.freeClosed_bind_iff_of_closed _ hj_cl _).mpr hψ
    let φ : Formula 1 3 := .imp (ccc_exists_m (.bound 1) (.bound 2)) χ
    have hφ : φ.FreeClosed := ⟨ccc_exists_m_freeClosed _ _ rfl rfl, hχ⟩
    have hImp := forces_zf_valid_l O hZF φ hφ (fun K hK η => by
      let J_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
      apply (Formula.satisfies_imp_iff _ _ _).mpr
      intro hc
      apply (Formula.satisfies_bind _ _ _).mpr
      exact (ccc_exists_sat_l J_K hK.1 _ _ _).mpr ((ccc_exists_sat_l J_K hK.1 η (.bound 1) (.bound 2)).mp hc))
      (top_env_l A_κ T e) (fun i => hAllNames (.bound i)) heB hhne
    have hc := forces_mp_l hZF.1 (forces_regular_l O hZF _ _ hAllNames).1
      (forces_regular_l O hZF χ _ hAllNames) heB hhne hImp h23.2
    exact (forces_env_l hZF.1 ψ hψ _ (ord_env_l M A_κ T)
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) e).mp
      ((forces_bind_l hZF.1 ψ j_shift (top_env_l A_κ T e) e).mp hc)
  exact ⟨hMain, hPre_ord, h23.1, hCcc_ord⟩

end ForcingValidation

end YesMetaZFC.SetTheory.Pmax.Prep
