import YesMetaZFC.SetTheory.FinitaryTraceSyntax
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 任意大小有限元壳的有向并与有限支撑

内部有限参数列落入有向族的某个成员，这由模型内 ω 的公式归纳证明。
因此有向闭集族的并仍闭；任意种子的最小壳是其有限种子壳的并。
种子与闭集均不要求可数。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 有向族的并中每条内部有限参数列都落在一个实际族成员中。 -/
theorem ZF.fc_directed_fseq_l (hZF : M.Models ZF) {ω D N : M.Domain} (hω : M.IsOmega ω)
    (hne : ∃ B, M.mem B D) (union : M.IsUnionOf N D)
    (directed : ∀ B C, M.mem B D → M.mem C D →
      ∃ E, M.mem E D ∧ M.MemberSubset B E ∧ M.MemberSubset C E) :
    ∀ n, M.mem n ω → ∀ s, M.IsSetFunctionFromTo I s n N →
      ∃ B, M.mem B D ∧ M.IsSetFunctionFromTo I s n B := by
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp
    (Formula.isFunctionFromTo 𝒞 .newest (.bound 1) (.bound 3))
    (Formula.existsMem (.bound 2) (Formula.isFunctionFromTo 𝒞 (.bound 1) (.bound 2) .newest))) }
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => N), fun _ => ω⟩
  have sat n : φ.denote ρ n ↔ ∀ s, M.IsSetFunctionFromTo I s n N →
      ∃ B, M.mem B D ∧ M.IsSetFunctionFromTo I s n B := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isFunctionFromTo_iff I hZF.1, Formula.satisfies_existsMem_iff]
    rfl
  apply hω.induction (fun n => ∀ s, M.IsSetFunctionFromTo I s n N →
    ∃ B, M.mem B D ∧ M.IsSetFunctionFromTo I s n B)
  · obtain_dep ⟨A, hA⟩ := ZF.separation_exists_d hZF φ ρ ω
    exact ⟨A, fun n => (hA n).trans (and_congr_right fun _ => sat n)⟩
  · intro z hz s hs
    obtain_dep ⟨B, hb⟩ := hne
    exact ⟨B, hb, hs.1, hs.2.1, fun i hi => (hz i hi).elim⟩
  · intro n hn ih m hm s hs
    obtain_dep ⟨t, ht⟩ := ZF.exists_restriction hZF I s n
    obtain_dep ⟨B, hb, hB⟩ := ih t (ht.isSetFunctionFromTo hs (fun i hi => (hm i).mpr (.inl hi)))
    obtain_dep ⟨x, hxN, hnx⟩ := hs.2.2 n hm.predecessor_mem
    obtain_dep ⟨C, hc, hxC⟩ := (union x).mp hxN
    obtain_dep ⟨E, he, hBE, hCE⟩ := directed B C hb hc
    refine ⟨E, he, hs.1, hs.2.1, fun i hi => ?_⟩
    obtain_dep ⟨y, _, hiy⟩ := hs.2.2 i hi
    refine ⟨y, ?_, hiy⟩
    rcases (hm i).mp hi with hin | eq
    · exact hBE y (hB.output_mem_of_pairMember ((ht.2 i y).mpr ⟨hin, hiy⟩))
    · have eq := hZF.1.eq_of_same_members i n eq
      exact (hs.1.2 n x y hnx (eq ▸ hiy)) ▸ hCE x hxC

/-- 此处仅使用有限参数截取，闭集族成员与其并都可以不可数。 -/
theorem ZF.fc_directed_union_l (hZF : M.Models ZF) {ω T K D N : M.Domain} (hω : M.IsOmega ω)
    (hne : ∃ B, M.mem B D) (union : M.IsUnionOf N D)
    (directed : ∀ B C, M.mem B D → M.mem C D →
      ∃ E, M.mem E D ∧ M.MemberSubset B E ∧ M.MemberSubset C E)
    (closed : ∀ B, M.mem B D → Fc_closed_d I ω T K B) : Fc_closed_d I ω T K N := by
  rintro x ⟨n, s, t, p, hn, hs, ht, hp, hpx⟩
  obtain_dep ⟨B, hb, hsB⟩ := fc_directed_fseq_l I hZF hω hne union directed n hn s hs
  exact (union x).mpr ⟨B, hb, closed B hb x ⟨n, s, t, p, hn, hsB, ht, hp, hpx⟩⟩

/-- 固定 A 后，只从变化种子 B 取一条内部有限参数列来生成闭包。 -/
set_predicate Fc_finite_seed_d / fc_finite_seed_m (ω X T K A B N) in M using I :=
  ⟪∃ n s P, n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(s, n, B) ∧ Formula.satisfies_isRange_iff(P, s) ∧
    Fc_seed_d(ω, X, T, K, A, P, N)⟫

/-- 任意种子的实际最小壳具有内部有限支撑；没有可数种子限制。 -/
theorem ZF.fc_seed_finite_l (hZF : M.Models ZF) {ω X T Q K A B N : M.Domain} (hω : M.IsOmega ω)
    (hK : M.IsSetFunctionFromTo I K Q X) (hN : Fc_seed_d I ω X T K A B N) :
    ∀ x, M.mem x N ↔ ∃ L, Fc_finite_seed_d I ω X T K A B L ∧ M.mem x L := by
  have hAX : M.MemberSubset A X := fun x hx => hN.2.2.1 x (hN.1 x hx)
  have hBX : M.MemberSubset B X := fun x hx => hN.2.2.1 x (hN.2.1 x hx)
  have build {n s} (hn : M.mem n ω) (hs : M.IsSetFunctionFromTo I s n B) :
      ∃ P L, M.IsRangeOf I P s ∧ Fc_seed_d I ω X T K A P L := by
    obtain_dep ⟨P, hp⟩ := ZF.exists_range_of_setFunction hZF I hs.1 hs.2.1
    obtain_dep ⟨L, hl⟩ := fc_seed_exists_l I hZF hω hK hAX
      (fun x hx => ((hp x).mp hx).elim (fun i hix => hBX x (hs.output_mem_of_pairMember hix)))
    exact ⟨P, L, hp, hl⟩
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet hZF X
  let φ : UnarySchema 6 := {
    code := closedₛ fc_finite_seed_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ
    ⟨Fin.cases B (Fin.cases A (Fin.cases K (Fin.cases T (Fin.cases X (fun _ => ω))))), fun _ => X⟩ P
  have raw L : M.mem L D ↔ M.mem L P ∧ Fc_finite_seed_d I ω X T K A B L :=
    (hD L).trans (and_congr_right fun _ => readₛ fc_finite_seed_sat_l I hZF.1 ..)
  have spec L : M.mem L D ↔ Fc_finite_seed_d I ω X T K A B L := by
    refine (raw L).trans ⟨And.right, fun h => ?_⟩
    obtain_dep ⟨n, s, P₁, hn, hs, hp₁, hl⟩ := h
    exact_pack ⟨(power L).mpr hl.2.2.1, n, s, P₁, hn, hs, hp₁, hl⟩
  obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
  have empty : M.IsSetFunctionFromTo I z z B :=
    ⟨(Structure.IsSequenceOfLength.empty I hz).2.1, (Structure.IsSequenceOfLength.empty I hz).2.2,
      fun i hi => (hz i hi).elim⟩
  obtain_dep ⟨P₀, L₀, hp₀, hl₀⟩ := build hzω empty
  have hL₀ : M.mem L₀ D := (spec L₀).mpr ⟨z, z, P₀, hzω, empty, hp₀, hl₀⟩
  have directed L M₀ (hl : M.mem L D) (hm : M.mem M₀ D) :
      ∃ E, M.mem E D ∧ M.MemberSubset L E ∧ M.MemberSubset M₀ E := by
    obtain_dep ⟨n, s, P₁, hn, hs, hp₁, hl⟩ := (spec L).mp hl
    obtain_dep ⟨m, t, P₂, hm, ht, hp₂, hm₀⟩ := (spec M₀).mp hm
    obtain_dep ⟨k, u, hk, _, hu, pr, tl⟩ := ZF.fseq_join_l I hZF hω hn hm hs ht
    obtain_dep ⟨P₃, E, hp₃, he⟩ := build hk hu
    refine ⟨E, (spec E).mpr ⟨k, u, P₃, hk, hu, hp₃, he⟩, fc_seed_mono_l I hl he ?_,
      fc_seed_mono_l I hm₀ he ?_⟩
    · intro x hx
      obtain_dep ⟨i, hix⟩ := (hp₁ x).mp hx
      exact (hp₃ x).mpr ⟨i, ((pr.2 i x).mp hix).2⟩
    · intro x hx
      obtain_dep ⟨i, hix⟩ := (hp₂ x).mp hx
      obtain_dep ⟨_, j, _, hjx⟩ := (tl.2 i x).mp hix
      exact (hp₃ x).mpr ⟨j, hjx⟩
  obtain_dep ⟨Y, union⟩ := KP.exists_union (ZF.modelsKP hZF) D
  have closed : Fc_closed_d I ω T K Y := by
    apply fc_directed_union_l I hZF hω ⟨L₀, hL₀⟩ union directed
    intro L hl
    obtain_dep ⟨n, s, P₁, _, _, _, seed⟩ := (spec L).mp hl
    exact seed.2.2.2.1
  have hAY : M.MemberSubset A Y := fun x hx => (union x).mpr ⟨L₀, hL₀, hl₀.1 x hx⟩
  have hBY : M.MemberSubset B Y := by
    intro x hx
    obtain_dep ⟨one, succ, hone⟩ := hω.1.2 z hzω
    obtain_dep ⟨s, hs, read⟩ := ZF.exists_constantFunction hZF I (source := one) hx
    obtain_dep ⟨P₁, L, hp₁, hl⟩ := build hone hs
    exact (union x).mpr ⟨L, (spec L).mpr ⟨one, s, P₁, hone, hs, hp₁, hl⟩,
      hl.2.1 x ((hp₁ x).mpr ⟨z, (read z x).mpr ⟨succ.predecessor_mem, rfl⟩⟩)⟩
  have below L (hl : Fc_finite_seed_d I ω X T K A B L) : M.MemberSubset L N := by
    obtain_dep ⟨n, s, P₁, _, hs, hp₁, hl⟩ := hl
    exact hl.2.2.2.2 N hN.1 (fun x hx => ((hp₁ x).mp hx).elim
      (fun i hix => hN.2.1 x (hs.output_mem_of_pairMember hix))) hN.2.2.2.1
  intro x
  exact ⟨fun hx => ((union x).mp (hN.2.2.2.2 Y hAY hBY closed x hx)).imp
    (fun L hl => ⟨(spec L).mp hl.1, hl.2⟩), fun ⟨L, hl, hx⟩ => below L hl x hx⟩

end YesMetaZFC.SetTheory
