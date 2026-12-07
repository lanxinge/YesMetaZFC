import YesMetaZFC.SetTheory.Stationary.FullSyntax
import YesMetaZFC.SetTheory.FinitaryDirected
import YesMetaZFC.SetTheory.FinitaryClub
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Stationary.SupportProjection

/-! # 有限生成壳的实际迹枚举

这里只有有限参数所生成的壳需要可数；后续闭点和变化种子允许任意大小。
单一有限元函数先成为一个单标签运算族，随后复用已构造的最小壳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 单个标量函数作为真实单标签运算族，且两种闭性完全相同。 -/
theorem fs_label_l (hZF : M.Models ZF) {ω Y S F : M.Domain} (hω : M.IsOmega ω)
    (hF : M.IsSetFunctionFromTo I F S Y) :
    ∃ T D K, M.CardinalLessOrEqual I T ω ∧ M.IsCartesianProduct I D T S ∧
      M.IsSetFunctionFromTo I K D Y ∧ ∀ a, Fs_closed_d I ω F a ↔ Fc_closed_d I ω T K a := by
  obtain_dep ⟨o, _, ho⟩ := hω.1.1
  obtain_dep ⟨T, ht⟩ := KP.exists_singleton (ZF.modelsKP hZF) o
  obtain_dep ⟨D, hd⟩ := ZF.exists_cartesianProduct hZF I T S
  obtain_dep ⟨f, hf, _⟩ := ZF.exists_constantFunction hZF I (source := T) ho
  have count : M.CardinalLessOrEqual I T ω := ⟨f, hf, fun x y _ hx hy =>
    ((ht x).mp (hf.input_mem_of_pairMember hx)).trans ((ht y).mp (hf.input_mem_of_pairMember hy)).symm⟩
  let φ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.conj
    (𝒞.code (.bound 3) (.bound 1) .newest) (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 4)))) }
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => Y⟩
  have sat p x : φ.denote ρ p x ↔ ∃ t s, I.Codes p t s ∧ M.PairMember I s x F := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      I.realizes, Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain_dep ⟨K, hk, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := D) (target := Y)
    (fun p hp => by
      obtain_dep ⟨t, _, s, hs, pair⟩ := (hd p).mp hp
      obtain_dep ⟨x, _, hsx⟩ := hF.2.2 s hs
      exact ⟨x, (sat p x).mpr ⟨t, s, pair, hsx⟩⟩)
    (fun p _ x y hx hy => by
      obtain_dep ⟨t, s, pair, hsx⟩ := (sat p x).mp hx
      obtain_dep ⟨t', s', pair', hsy⟩ := (sat p y).mp hy
      obtain ⟨rfl, rfl⟩ := I.injective pair pair'
      exact hF.1.2 s x y hsx hsy)
    (fun p x _ hx => ((sat p x).mp hx).elim fun _ hh => hh.elim fun _ hh => hF.output_mem_of_pairMember hh.2)
  refine_pack ⟨T, D, K, count, hd, hk, fun a => ⟨?_, ?_⟩⟩
  · rintro closed x ⟨n, s, t, p, hn, hs, _, pair, hpx⟩
    obtain_dep ⟨t', s', pair', hsx⟩ := (sat p x).mp ((read p x).mp hpx).2
    obtain ⟨rfl, rfl⟩ := I.injective pair pair'
    exact closed n s x hn hs hsx
  · intro closed n s x hn hs hsx
    obtain_dep ⟨p, pair⟩ := I.total o s
    have hoT := (ht o).mpr rfl
    exact closed x ⟨n, s, o, p, hn, hs, hoT, pair, (read p x).mpr
      ⟨(hd p).mpr ⟨o, hoT, s, hF.input_mem_of_pairMember hsx, pair⟩, (sat p x).mpr ⟨o, s, pair, hsx⟩⟩⟩

/-- 枚举指定有限种子的最小壳在 X 上的整个迹。 -/
set_predicate Ft_enum_d / ft_enum_m (ω Y T K A X s e) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(e, ω, X) ∧ ∃ P N, Formula.satisfies_isRange_iff(P, s) ∧ Fc_seed_d(ω, Y, T, K, A, P, N) ∧
    ∀ x, x ∈ N ∧ x ∈ X ↔ ∃ i ∈ ω, Formula.satisfies_orderedPairMem_iff(i, x, e)⟫

/-- 可数固定种子和一条内部有限列生成的壳有真实 ω 迹枚举。 -/
theorem ft_enum_exists_l (hZFC : M.Models ZFC) {ω Y S T D K A X u n s : M.Domain} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω Y S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D Y) (hT : M.CardinalLessOrEqual I T ω)
    (hAY : M.MemberSubset A Y) (hA : M.CardinalLessOrEqual I A ω) (hXY : M.MemberSubset X Y)
    (huA : M.mem u A) (huX : M.mem u X) (hn : M.mem n ω) (hs : M.IsSetFunctionFromTo I s n X) :
    ∃ e, Ft_enum_d I ω Y T K A X s e := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨P, hp⟩ := ZF.exists_range_of_setFunction hZF I hs.1 hs.2.1
  have hPX : M.MemberSubset P X := fun x hx => ((hp x).mp hx).elim fun i hix => hs.output_mem_of_pairMember hix
  have fn : M.IsSetFunctionFromTo I s n P := ⟨hs.1, hs.2.1,
    fun i hi => (hs.2.2 i hi).imp fun x hx => ⟨(hp x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I s n P := fun x hx =>
    ((hp x).mp hx).imp fun i hix => ⟨hs.input_mem_of_pairMember hix, hix⟩
  have countP := ZF.ordinal_image_bound_l I hZF (hω.isOrdinal (ZF.modelsKP hZF))
    (ZF.exists_inclusionInjection hZF I (hω.transitive (ZF.modelsKP hZF) n hn)) fn onto
  obtain_dep ⟨B, hb⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) A P
  have countB := ZF.countable_union_two_l I hZF hω hA countP hb
  obtain_dep ⟨C, hc, _⟩ := ZFC.cc_all_l I hZFC hω Y
  obtain_dep ⟨L, hl, hBL, closed⟩ := ZFC.fc_club_hull_l I hZFC hω hS hD hK hT hc
    (fun x hx => ((hb x).mp hx).elim (hAY x) (fun hx => hXY x (hPX x hx))) countB
  obtain_dep ⟨N, hull⟩ := ZF.fc_seed_exists_l I hZF hω hK hAY (fun x hx => hXY x (hPX x hx))
  have hNL : M.MemberSubset N L := hull.2.2.2.2 L
    (fun x hx => hBL x ((hb x).mpr (.inl hx))) (fun x hx => hBL x ((hb x).mpr (.inr hx))) closed
  obtain_dep ⟨Z, hz⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) N X
  have hZL : M.MemberSubset Z L := fun x hx => hNL x ((hz x).mp hx).1
  obtain_dep ⟨j, hj⟩ := (hc.members L hl).2
  obtain_dep ⟨k, hk⟩ := ZF.exists_inclusionInjection hZF I hZL
  obtain_dep ⟨d, hd⟩ := ZF.exists_compositionInjection hZF I hk hj
  obtain_dep ⟨e, he, retract⟩ := ZF.injection_retract_l I hZF hd (fun _ hx => hx)
    ((hz u).mpr ⟨hull.1 u huA, huX⟩)
  refine_pack ⟨e, he.mono_target_l I (fun x hx => ((hz x).mp hx).2), P, N, hp, hull, fun x => ?_⟩
  refine (hz x).symm.trans ⟨?_, ?_⟩
  · intro hx
    obtain_dep ⟨i, hi, hxi⟩ := hd.1.2.2 x hx
    exact ⟨i, hi, retract x i hxi⟩
  · rintro ⟨i, _, hix⟩
    exact he.output_mem_of_pairMember hix

/-- 实际构造可数投影规则；闭于这些规则的任意大种子具有精确壳迹。 -/
theorem ft_rules_l (hZFC : M.Models ZFC) {ω Y S T D K A X V u : M.Domain} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω Y S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D Y) (hT : M.CardinalLessOrEqual I T ω)
    (hAY : M.MemberSubset A Y) (hA : M.CardinalLessOrEqual I A ω) (hXY : M.MemberSubset X Y)
    (huA : M.mem u A) (huX : M.mem u X) (hV : Fseq_space_d I ω X V) :
    ∃ Q G, M.IsCartesianProduct I Q ω V ∧ M.IsSetFunctionFromTo I G Q X ∧
      ∀ B N, M.MemberSubset B X → Fc_closed_d I ω ω G B →
        Fc_seed_d I ω Y T K A B N → Sp_inter_d X N B := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨E, he⟩ := ZF.exists_functionSpace hZF I ω X
  let φ : BinarySchema 6 := {
    code := closedₛ ft_enum_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 6 := ⟨Fin.cases X (Fin.cases A (Fin.cases K
    (Fin.cases T (Fin.cases Y (fun _ => ω))))), fun _ => X⟩
  have sat s e : φ.denote ρ s e ↔ Ft_enum_d I ω Y T K A X s e := readₛ ft_enum_sat_l I hZF.1 ..
  obtain_dep ⟨L, hl, select⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := V) (Y := E) (by
    intro s hs
    obtain_dep ⟨n, hn, hs⟩ := (hV s).mp hs
    obtain_dep ⟨e, ht⟩ := ft_enum_exists_l I hZFC hω hS hD hK hT hAY hA hXY huA huX hn hs
    exact ⟨e, (he e).mpr ht.1, (sat s e).mpr ht⟩)
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_cartesianProduct hZF I ω V
  let ψ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.existsE (.conj
    (𝒞.code (.bound 4) (.bound 2) (.bound 1)) (.conj
      (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 5))
      (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 3) .newest))))) }
  let η : Env M 1 := ⟨fun _ => L, fun _ => X⟩
  have value p x : ψ.denote η p x ↔ ∃ i s e, I.Codes p i s ∧ M.PairMember I s e L ∧ M.PairMember I i x e := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      I.realizes, Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain_dep ⟨G, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ η (source := Q) (target := X)
    (fun p hp => by
      obtain_dep ⟨i, hi, s, hs, pair⟩ := (hQ p).mp hp
      obtain_dep ⟨e, heE, hse⟩ := hl.2.2 s hs
      obtain_dep ⟨x, _, hix⟩ := ((he e).mp heE).2.2 i hi
      exact ⟨x, (value p x).mpr ⟨i, s, e, pair, hse, hix⟩⟩)
    (fun p _ x y hx hy => by
      obtain_dep ⟨i, s, e, pair, hse, hix⟩ := (value p x).mp hx
      obtain_dep ⟨j, t, f, pair', htf, hjy⟩ := (value p y).mp hy
      obtain ⟨rfl, rfl⟩ := I.injective pair pair'
      have eq := hl.1.2 s f e htf hse
      subst f
      exact ((he e).mp (hl.output_mem_of_pairMember hse)).1.2 i x y hix hjy)
    (fun p x _ hx => by
      obtain_dep ⟨i, s, e, _, hse, hix⟩ := (value p x).mp hx
      exact ((he e).mp (hl.output_mem_of_pairMember hse)).output_mem_of_pairMember hix)
  refine ⟨Q, G, hQ, hg, fun B N hBX closed hull x => ⟨?_, ?_⟩⟩
  · exact fun hx => ⟨hull.2.1 x hx, hBX x hx⟩
  · rintro ⟨hxN, hxX⟩
    obtain_dep ⟨N₀, ⟨n, s, P₀, hn, hs, hp₀, hull₀⟩, hxN₀⟩ := (ZF.fc_seed_finite_l I hZF hω hK hull x).mp hxN
    have hsV := (hV s).mpr ⟨n, hn, hs.mono_target_l I hBX⟩
    obtain_dep ⟨e, _, hse⟩ := hl.2.2 s hsV
    obtain_dep ⟨_, P₁, N₁, hp₁, hull₁, trace⟩ := (sat s e).mp (select s e hse)
    have eq := hZF.1.eq_of_same_members P₁ P₀ (fun y => (hp₁ y).trans (hp₀ y).symm)
    subst P₁
    have eq := fc_seed_unique_l I hZF.1 hull₁ hull₀
    subst N₁
    obtain_dep ⟨i, hi, hix⟩ := (trace x).mp ⟨hxN₀, hxX⟩
    obtain_dep ⟨p, pair⟩ := I.total i s
    exact closed x ⟨n, s, i, p, hn, hs, hi, pair,
      (read p x).mpr ⟨(hQ p).mpr ⟨i, hi, s, hsV, pair⟩, (value p x).mpr ⟨i, s, e, pair, hse, hix⟩⟩⟩

end YesMetaZFC.SetTheory.Stationary
