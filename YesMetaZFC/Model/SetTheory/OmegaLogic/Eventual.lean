import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.OmegaLogic.Rank
import YesMetaZFC.Model.SetTheory.Embedding.Reflect
import YesMetaZFC.SetTheory.Ord.FiniteTail

section _merged_0_FiniteTail
/-! # 非紧致性所用的内部有限句子

在内部 ω 上积累实际指令。第 n 条句子断言有最大的极限序数 λ，且 λ+n 存在。
句子对全部传递载体正确，因此也能在力迫扩张中读取旧秩层的规范像。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ol_tail_row_d / ol_tail_row_m[𝒞] (ω n i j m F r) in M using I :=
  ⟪∀ X c R E f x y, Smem_d(c, X, R) → (∀ v ∈ X, v ⊆ X) →
    Formula.satisfies_isFunctionSpace_iff(E, ω, X) → f ∈ E → x ∈ X → y ∈ X →
    Formula.satisfies_orderedPairMem_iff(i, x, f) → Formula.satisfies_orderedPairMem_iff(j, y, f) →
    (Ssat_d(X, R, E, F, m, r, f) ↔ Formula.satisfies_isOrdinalAddition_iff(y, x, n))⟫

private set_predicate Ol_tail_build_d / ol_tail_build_m[𝒞] (ω n) in M using I :=
  ⟪∀ i ∈ ω, ∀ j ∈ ω, ¬ Formula.satisfies_extensionalEq_iff_eq(i, j) → ∃ m F r,
    Sfm_d(ω, m, F) ∧ r ∈ m ∧ Ol_tail_row_d(ω, n, i, j, m, F, r)⟫

private theorem ol_tail_build_l (hZF : M.Models ZF) {ω n : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) : Ol_tail_build_d I ω n := by
  let K := ZF.modelsKP hZF
  let w := hω.isOrdinal K
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : UnarySchema 1 := { code := closedₛ ol_tail_build_m 𝒞 (.bound 1) .newest }
  have read k : φ.denote ρ k ↔ Ol_tail_build_d I ω k := readₛ ol_tail_build_sat_l I hZF.1 ..
  apply (read n).mp
  refine hω.induction (fun k => φ.denote ρ k) (ZF.separation_exists_d hZF φ ρ ω) ?_ ?_ n hn
  · intro e he
    apply (read e).mpr
    intro i hi j hj _
    have empty : Sfm_d I ω e e := ⟨num_mem_l hZF.1 hω (show Num_d 0 e from he),
      Structure.IsSequenceOfLength.empty I he, fun _ _ h => h.elim fun p hp => (he p hp.2).elim⟩
    obtain_dep ⟨m, F, h, eq⟩ := sfm_eq_l I hZF hω empty hi hj
    exact_pack ⟨m, F, e, h.program, h.root, fun X _ R E f x y _ _ hE hf _ _ hx hy =>
      (eq X R E f x y hE hf hx hy).trans ((eq_comm).trans (ZF.ordinalAddition_zero_iff hZF I he).symm)⟩
  · intro n hn ih m hnm
    apply (read m).mpr
    intro i hi j hj ne
    obtain_dep ⟨b, hb, hi', hj'⟩ : ∃ b, M.mem b ω ∧ (M.mem i b ∨ i = b) ∧ (M.mem j b ∨ j = b) := by
      rcases w.wellOrder.linear.compare i hi j hj with e | ij | ji
      · exact ⟨j, hj, Or.inr (hZF.1.eq_of_same_members i j e), Or.inr rfl⟩
      · exact ⟨j, hj, Or.inl ij, Or.inr rfl⟩
      · exact ⟨i, hi, Or.inr rfl, Or.inl ji⟩
    obtain_dep ⟨k, hbk, hk⟩ := hω.1.2 b hb
    obtain_dep ⟨s, hks, hs⟩ := hω.1.2 k hk
    have ik : M.mem i k := hi'.elim (fun h => (hbk i).mpr (Or.inl h)) (fun e => e.symm ▸ hbk.predecessor_mem)
    have jk : M.mem j k := hj'.elim (fun h => (hbk j).mpr (Or.inl h)) (fun e => e.symm ▸ hbk.predecessor_mem)
    have nik : i ≠ k := fun e => KP.mem_irrefl_d K k (e ▸ ik)
    have njk : j ≠ k := fun e => KP.mem_irrefl_d K k (e ▸ jk)
    obtain_dep ⟨d, F, r, hF, hr, tail⟩ := (read n).mp ih i hi k hk nik
    let ψ : Formula 1 2 := KP.succ0_m (.bound 1) .newest
    have hc : ψ.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
    let v : Fin 2 → M.Domain := Fin.cases k (fun _ => j)
    obtain_dep ⟨d', F', r', b, comp⟩ := source_compile_core_l I hZF hω (source_core_l ψ)
      (source_core_closed_l ψ hc) v hs
      (Fin.cases hks.predecessor_mem (fun _ => (hks j).mpr (Or.inl jk))) hF
    obtain_dep ⟨d'', F'', r'', a, conj⟩ := sfm_and_l I hZF hω b.program (b.span r hr) b.root
    obtain_dep ⟨l, G, q, ex, hex⟩ := sfm_ex_l I hZF hω a.program hk a.root
    refine_pack ⟨l, G, q, ex.program, ex.root, fun X c R E f x y hX tr hE hf hx hy ix jy => ?_⟩
    let nx : Nonempty {x // M.mem x X} := ⟨⟨x, hx⟩⟩
    have step z g (hz : M.mem z X) (up : Senv_update_d I f k z g) :
        Ssat_d I X R E F'' d'' r'' g ↔ M.IsOrdinalAddition I z x n ∧ M.SuccessorOf y z := by
      have hg := (hE g).mpr (up.function_l I ((hE f).mp hf) hk hz)
      have ix' := (up.2 i x).mpr (Or.inr ⟨nik, ix⟩)
      have jy' := (up.2 j y).mpr (Or.inr ⟨njk, jy⟩)
      have kz := (up.2 k z).mpr (Or.inl ⟨rfl, rfl⟩)
      let η : Env (rt_model_l X nx) 2 := ⟨Fin.cases ⟨z, hz⟩ (fun _ => ⟨y, hy⟩), fun _ => ⟨x, hx⟩⟩
      have sat := (comp X R hX.1.2.1 E hE g hg ⟨η.bound, η.free⟩ (Fin.cases kz (fun _ => jy'))).trans
        (source_core_sat_l ψ _)
      have readSucc := (smem_formula_l I hX nx ψ η).symm.trans
        ((KP.succ0_sat_l (rt_model_ext_l hZF.1 tr nx) η (.bound 1) .newest).trans
          (rt_successor_l tr nx hZF.1 (η.bound 1) (η.bound 0)))
      exact (conj X R E g hg).trans (and_congr
        ((b.sat_l I hZF hF hr X R E g).symm.trans (tail X c R E g x z hX tr hE hg hx hz ix' kz))
        (sat.trans readSucc))
    rw [hex X R E f hf, ZF.ordinalAddition_successor_iff hZF I (w.mem hn) hnm]
    constructor
    · rintro ⟨z, g, hz, up, data⟩
      exact ⟨z, (step z g hz up).mp data⟩
    · rintro ⟨z, sum, suc⟩
      have hz := tr y hy z suc.predecessor_mem
      obtain_dep ⟨g, up, _⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hk hz
      exact ⟨z, g, hz, up, (step z g hz up).mpr ⟨sum, suc⟩⟩

noncomputable def Ol_last_d (X ℓ : M.Domain) : Prop := M.IsLimitOrdinal ℓ ∧
  ∀ b, M.mem b X → M.IsLimitOrdinal b → M.MemberSubset b ℓ

private set_predicate Ol_last_native_d / ol_last_m (x) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(x) ∧ (∀ b, Formula.satisfies_isLimitOrdinal_iff(b) → b ⊆ x)⟫

private theorem ol_last_read_l (hKP : M.Models KP) {X : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) (η : Env (rt_model_l X nx) 1) :
    Formula.satisfies η (ol_last_m .newest) ↔ Ol_last_d X (η.bound 0).val := by
  rw [ol_last_sat_l]
  refine and_congr (rt_limit_l tr nx hKP (η.bound 0)) ⟨?_, ?_⟩
  · intro h b hb lim z hz
    exact h ⟨b, hb⟩ ((rt_limit_l tr nx hKP ⟨b, hb⟩).mpr lim) ⟨z, tr b hb z hz⟩ hz
  · intro h b lim z hz
    exact h b.val b.property ((rt_limit_l tr nx hKP b).mp lim) z.val hz

/-- 每个内部自然数都有一条实际闭句，识别最大极限序数及其指定有限后继。 -/
theorem ol_tail_sentence_l (hZF : M.Models ZF) {ω n : M.Domain} (hω : M.IsOmega ω) (hn : M.mem n ω) :
    ∃ a m F r, Sformula_d I ω a m F r ∧ ∀ X c R E f, Smem_d I c X R → M.TransitiveSet X →
      M.IsFunctionSpace I E ω X → M.mem f E →
      (Satisfies_d I ω c a f ↔ ∃ x y, M.mem x X ∧ Ol_last_d X x ∧ M.mem y X ∧ M.IsOrdinalAddition I y x n) := by
  let K := ZF.modelsKP hZF
  obtain_dep ⟨i, zi, hi⟩ := hω.1.1
  obtain_dep ⟨j, ij, hj⟩ := hω.1.2 i hi
  have ne : i ≠ j := fun e => zi i (e.symm ▸ ij.predecessor_mem)
  obtain_dep ⟨m, F, r, hF, hr, tail⟩ := ol_tail_build_l I hZF hω hn i hi j hj ne
  let φ : Formula 1 1 := ol_last_m .newest
  have hc : φ.FreeClosed := ol_last_m_freeClosed _ rfl
  obtain_dep ⟨l, G, q, b, comp⟩ := source_compile_core_l I hZF hω (source_core_l φ)
    (source_core_closed_l φ hc) (fun _ => i) hj (fun _ => ij.predecessor_mem) hF
  obtain_dep ⟨v, H, k, h, both⟩ := sfm_and_l I hZF hω b.program (b.span r hr) b.root
  obtain_dep ⟨u, J, s, hJ, exY⟩ := sfm_ex_l I hZF hω h.program hj h.root
  obtain_dep ⟨d, L, t, hL, exX⟩ := sfm_ex_l I hZF hω hJ.program hi hJ.root
  obtain_dep ⟨a, ca⟩ := I.total L t
  have code : Sformula_d I ω a d L t := ⟨ca, hL.program, hL.root⟩
  refine_pack ⟨a, d, L, t, code, fun X c R E f hX tr hE hf => ?_⟩
  have both_read x y g (hx : M.mem x X) (hy : M.mem y X) (hg : M.mem g E)
      (ix : M.PairMember I i x g) (jy : M.PairMember I j y g) :
      Ssat_d I X R E H v k g ↔ M.IsOrdinalAddition I y x n ∧ Ol_last_d X x := by
    let nx : Nonempty {x // M.mem x X} := ⟨⟨x, hx⟩⟩
    let η : Env (rt_model_l X nx) 1 := ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
    have sat := (comp X R hX.1.2.1 E hE g hg ⟨η.bound, η.free⟩ (fun _ => ix)).trans (source_core_sat_l φ _)
    exact (both X R E g hg).trans (and_congr
      ((b.sat_l I hZF hF hr X R E g).symm.trans (tail X c R E g x y hX tr hE hg hx hy ix jy))
      (sat.trans ((smem_formula_l I hX nx φ η).symm.trans (ol_last_read_l K tr nx η))))
  rw [satisfies_decode_l I hZF.1 hX.1 code hE, exX X R E f hf]
  constructor
  · rintro ⟨x, g, hx, up, hg⟩
    have fg := (hE g).mpr (up.function_l I ((hE f).mp hf) hi hx)
    obtain_dep ⟨y, g', hy, up', sat⟩ := (exY X R E g fg).mp hg
    have hgg := (hE g').mpr (up'.function_l I ((hE g).mp fg) hj hy)
    have ix := (up'.2 i x).mpr (Or.inr ⟨ne, (up.2 i x).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    have jy := (up'.2 j y).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain_dep ⟨sum, last⟩ := (both_read x y g' hx hy hgg ix jy).mp sat
    exact_pack ⟨x, y, hx, last, hy, sum⟩
  · rintro ⟨x, y, hx, last, hy, sum⟩
    obtain_dep ⟨g, up, fg⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hi hx
    obtain_dep ⟨g', up', fg'⟩ := senv_update_exists_l I hZF fg hj hy
    have ix := (up'.2 i x).mpr (Or.inr ⟨ne, (up.2 i x).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    have jy := (up'.2 j y).mpr (Or.inl ⟨rfl, rfl⟩)
    exact ⟨x, g, hx, up, (exY X R E g ((hE g).mpr fg)).mpr
      ⟨y, g', hy, up', (both_read x y g' hx hy ((hE g').mpr fg') ix jy).mpr ⟨sum, last⟩⟩⟩

end YesMetaZFC.SetTheory.OmegaLogic
end _merged_0_FiniteTail

section _merged_1_Eventual
/-! # 后继秩层上的最终理论

在层高 β+1 上取 β 的最大极限序数为 ω。由内部公式全集分离既最终成立、
又在 V_(ω+ω) 成立的理论。每个内部有限片段都有共同的后继秩层见证。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Internal InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Ol_stage_d / ol_stage_m (ω b) in M using K :=
  ⟪KP.ord0_sat_l(b) ∧ ω ⊆ b ∧ (∀ d ∈ b, KP.limit0_sat_l(d) → d ⊆ ω) ∧ (KP.limit0_sat_l(b) → b ⊆ ω)⟫

private theorem ol_stage_delta_l {n} (ω b : Term n) : (ol_stage_m ω b).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (.atom _ _ _)
    (.conj (.forallMem _ (.imp (KP.limit0_delta_l _) (.atom _ _ _))) (.imp (KP.limit0_delta_l _) (.atom _ _ _))))

private theorem ol_stage_image_l {N : Structure.{v}} (K : M.Models KP) (L : N.Models KP)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) (ω b : M.Domain) :
    Ol_stage_d ω b ↔ Ol_stage_d (e ω) (e b) := by
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => ω), fun _ => b⟩
  exact (ol_stage_sat_l K ρ (.bound 1) .newest).symm.trans
    ((delta0_image_l e inj full (ol_stage_delta_l (.bound 1) .newest) ρ).trans
      (ol_stage_sat_l L (image_env_l e ρ) (.bound 1) .newest))

private theorem ol_ord_cases_l (K : M.Models KP) {a b : M.Domain} (ha : M.IsOrdinal a) (hb : M.IsOrdinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a :=
  (ha.trichotomy K.1 hb (KP.difference_exists_d K) (KP.intersection_exists_d K a b)).imp
    (K.1.eq_of_same_members a b) id

private theorem ol_stage_omega_l (K : M.Models KP) {ω : M.Domain} (hω : M.IsOmega ω) : Ol_stage_d ω ω :=
  ⟨hω.isOrdinal K, fun _ h => h, fun d hd _ => (hω.isOrdinal K).transitive d hd, fun _ _ h => h⟩

private theorem ol_stage_add_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ω n b : M.Domain} (hω : M.IsOmega ω) (hn : M.mem n ω) (sum : M.IsOrdinalAddition I b ω n) :
    Ol_stage_d ω b := by
  let K := ZF.modelsKP hZF
  have on := hω.members_areOrdinals K n hn
  have ow := hω.isOrdinal K
  have ob := ZF.ordinalAddition_isOrdinal hZF I ow on sum
  have le : M.MemberSubset ω b := (ZF.ordinalAddition_left_eq_or_mem hZF I on sum).elim
    (fun e _ h => e ▸ h) (ob.transitive ω)
  have limit d (hd : M.mem d b ∨ d = b) (hl : M.IsLimitOrdinal d) : M.MemberSubset d ω := by
    rcases ol_ord_cases_l K hl.1 ow with e | lt | gt
    · exact fun x hx => e ▸ hx
    · exact ow.transitive d lt
    · have bd := ZF.oa_finite_bound_l hZF I hω hl gt hn sum
      exact (hd.elim (fun db => KP.mem_irrefl_d K b (ob.transitive d db b bd))
        (fun e => KP.mem_irrefl_d K b (e ▸ bd))).elim
  exact ⟨ob, le, fun d hd => limit d (Or.inl hd), limit b (Or.inr rfl)⟩

private theorem ol_stage_last_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ω b α X : M.Domain} (hω : M.IsOmega ω) (stage : Ol_stage_d ω b)
    (suc : M.SuccessorOf α b) (rank : V_d I α X) : M.mem ω X ∧ Ol_last_d X ω := by
  let K := ZF.modelsKP hZF
  have ob := stage.1
  have wa := (suc ω).mpr (by
    rcases ol_ord_cases_l K (hω.isOrdinal K) ob with e | lt | gt
    · exact Or.inr (e ▸ fun _ => Iff.rfl)
    · exact Or.inl lt
    · exact (KP.mem_irrefl_d K b (stage.2.1 b gt)).elim)
  refine ⟨ZF.v_ordinal_mem_l I hZF rank wa, hω.isLimitOrdinal K, fun d hd lim => ?_⟩
  rcases (suc d).mp (ZF.v_ordinal_height_l hZF rank lim.1 hd) with db | eq
  · exact stage.2.2.1 d db lim
  · have e := hZF.1.eq_of_same_members d b eq
    subst d
    exact stage.2.2.2 lim

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (K : M.Models KP)

set_predicate Ol_threshold_d / ol_threshold_m[𝒞] (ω b a) in M using I, K :=
  ⟪Ol_stage_d(ω, b) ∧ ∀ c α, Ol_stage_d(ω, c) → b ⊆ c → KP.succ0_sat_l(α, c) → Ol_sentence_d(ω, α, a)⟫

set_predicate Ol_event_d / ol_event_m[𝒞] (ω a) in M using I, K :=
  ⟪∃ b, Ol_threshold_d(ω, b, a)⟫

private set_predicate Ol_fragment_d / ol_fragment_m[𝒞] (ω T S) in M using I, K :=
  ⟪S ⊆ T → ∃ b, Ol_stage_d(ω, b) ∧ ∀ a ∈ S, Ol_threshold_d(ω, b, a)⟫

end

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem ol_omega_tail_l (hZF : M.Models ZF) {ω δ X : M.Domain} (hω : M.IsOmega ω)
    (sum : M.IsOrdinalAddition I δ ω ω) (rank : V_d I δ X) :
    M.mem ω X ∧ Ol_last_d X ω ∧ ∀ b, Ol_stage_d ω b → M.mem b X := by
  let K := ZF.modelsKP hZF
  have ow := hω.isOrdinal K
  have lim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I ow).limit_value (hω.isLimitOrdinal K) sum
  obtain_dep ⟨z, hz, zw⟩ := hω.1.1
  have wd := (ZF.ordinalAddition_mem_iff hZF I ow sum).mpr
    (Or.inr ⟨z, zw, (ZF.ordinalAddition_zero_iff hZF I hz).mpr rfl⟩)
  have wX := ZF.v_ordinal_mem_l I hZF rank wd
  refine ⟨wX, ⟨hω.isLimitOrdinal K, fun a ha al => ?_⟩, fun b hb => ?_⟩
  · rcases ol_ord_cases_l K al.1 ow with eq | lt | gt
    · exact fun x hx => eq ▸ hx
    · exact ow.transitive a lt
    · have ad := ZF.v_ordinal_height_l hZF rank al.1 ha
      rcases (ZF.ordinalAddition_mem_iff hZF I ow sum).mp ad with aw | ⟨n, hn, add⟩
      · exact (KP.mem_irrefl_d K a (al.1.transitive ω gt a aw)).elim
      · exact (KP.mem_irrefl_d K a (ZF.oa_finite_bound_l hZF I hω al gt hn add)).elim
  · have bd : M.mem b δ := by
      rcases ol_ord_cases_l K hb.1 lim.1 with eq | lt | gt
      · exact (KP.mem_irrefl_d K ω (hb.2.2.2 (eq.symm ▸ lim) ω (eq.symm ▸ wd))).elim
      · exact lt
      · exact (KP.mem_irrefl_d K ω (hb.2.2.1 δ gt lim ω wd)).elim
    exact ZF.v_ordinal_mem_l I hZF rank bd

theorem ol_event_theory_l (hZF : M.Models ZF) {ω δ : M.Domain} (hω : M.IsOmega ω)
    (sum : M.IsOrdinalAddition I δ ω ω) : ∃ C T, Scode_d I ω C ∧ Ol_rank_d I ω δ T ∧
      ∀ a, M.mem a T ↔ M.mem a C ∧ Ol_event_d I ω a ∧ Ol_sentence_d I ω δ a := by
  obtain_dep ⟨C, hC⟩ := scode_exists_l I hZF hω
  let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => ω), fun _ => ω⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .conj (ol_event_m 𝒞 (.bound 2) .newest) (ol_sentence_m 𝒞 (.bound 2) (.bound 1) .newest) }
  obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d hZF φ ρ C
  have each a : M.mem a T ↔ M.mem a C ∧ Ol_event_d I ω a ∧ Ol_sentence_d I ω δ a := by
    refine (hT a).trans (and_congr_right fun _ => ?_)
    simp only [φ, schema_eval, Formula.satisfies_conj_iff,
      ol_event_sat_l I (ZF.modelsKP hZF) (hE := hZF.1), ol_sentence_sat_l I hZF.1]
    rfl
  have ow := hω.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨X, hV⟩ := ZF.v_exists_l I hZF (ZF.ordinalAddition_isOrdinal hZF I ow ow sum)
  have ne : ∃ x, M.mem x X := ⟨ω, (ol_omega_tail_l I hZF hω sum hV).1⟩
  obtain_dep ⟨c, R, hX, rel⟩ := smdl_membership_l I hZF ne
  obtain_dep ⟨E, hE, _⟩ := senv_space_l I hZF ω ne
  exact ⟨C, T, hC, (ol_rank_codes_l I hZF hω hV ⟨hX, rel⟩ hE).mpr (fun a ha =>
    (ol_sentence_codes_l I hZF hω hV ⟨hX, rel⟩ hE).mp ((each a).mp ha).2.2), each⟩

theorem ol_event_fragment_rank_l (hZF : M.Models ZF) {ω T S : M.Domain} (hω : M.IsOmega ω)
    (hT : ∀ a, M.mem a T → (∃ m F r, Sformula_d I ω a m F r) ∧ Ol_event_d I ω a)
    (hS : Finite_d I ω S) (sub : M.MemberSubset S T) :
    ∃ b α, Ol_stage_d ω b ∧ M.IsOrdinal α ∧ M.SuccessorOf α b ∧ Ol_rank_d I ω α S := by
  let K := ZF.modelsKP hZF
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => ω), fun _ => ω⟩
  let φ : UnarySchema 2 := { code := closedₛ ol_fragment_m 𝒞 (.bound 2) (.bound 1) .newest }
  have read A : φ.denote ρ A ↔ Ol_fragment_d I ω T A := readₛ ol_fragment_sat_l I K (hE := hZF.1) ..
  have raise {a b c} (h : Ol_threshold_d I ω b a) (stage : Ol_stage_d ω c) (le : M.MemberSubset b c) :
      Ol_threshold_d I ω c a := ⟨stage, fun d α hd inc suc => h.2 d α hd (fun x hx => inc x (le x hx)) suc⟩
  have all := ZF.finite_ind_l I hZF hω φ ρ
    (fun E empty => (read E).mpr (fun _ => ⟨ω, ol_stage_omega_l K hω, fun a ha => (empty a ha).elim⟩))
    (fun A a B _ ih hB => (read B).mpr (fun sub => by
      obtain_dep ⟨b, hb, hA⟩ := (read A).mp ih (fun x hx => sub x ((hB x).mpr (Or.inl hx)))
      obtain_dep ⟨c, hc⟩ := (hT a (sub a ((hB a).mpr (Or.inr rfl)))).2
      obtain_dep ⟨d, hd, bc, cc⟩ : ∃ d, Ol_stage_d ω d ∧ M.MemberSubset b d ∧ M.MemberSubset c d := by
        rcases ol_ord_cases_l K hb.1 hc.1.1 with e | lt | gt
        · exact ⟨c, hc.1, fun x hx => e ▸ hx, fun _ h => h⟩
        · exact ⟨c, hc.1, hc.1.1.transitive b lt, fun _ h => h⟩
        · exact ⟨b, hb, fun _ h => h, hb.1.transitive c gt⟩
      exact ⟨d, hd, fun x hx => ((hB x).mp hx).elim (fun ha => raise (hA x ha) hd bc)
        (fun e => e.symm ▸ raise hc hd cc)⟩)) S hS
  obtain_dep ⟨b, hb, each⟩ := (read S).mp all sub
  obtain_dep ⟨α, ord, suc⟩ := KP.ordinal_successor_l K hb.1
  obtain_dep ⟨X, hV⟩ := ZF.v_exists_l I hZF ord
  have ne : ∃ x, M.mem x X := ⟨b, ZF.v_ordinal_mem_l I hZF hV suc.predecessor_mem⟩
  obtain_dep ⟨c, R, hX, hr⟩ := smdl_membership_l I hZF ne
  obtain_dep ⟨E, hE, _⟩ := senv_space_l I hZF ω ne
  refine_pack ⟨b, α, hb, ord, suc, (ol_rank_codes_l I hZF hω hV ⟨hX, hr⟩ hE).mpr (fun a ha => ?_)⟩
  exact (ol_sentence_codes_l I hZF hω hV ⟨hX, hr⟩ hE).mp ((each a ha).2 b α hb (fun _ h => h) suc)

/-- 每个拥有全部内部有限后继句子的非空秩层都有极限层高。 -/
theorem ol_tail_limit_l (hZF : M.Models ZF) {ω α X : M.Domain} (hω : M.IsOmega ω) (hV : V_d I α X)
    (all : ∀ n, M.mem n ω → ∃ x y, M.mem x X ∧ Ol_last_d X x ∧ M.mem y X ∧ M.IsOrdinalAddition I y x n) :
    M.IsLimitOrdinal α := by
  let K := ZF.modelsKP hZF
  obtain_dep ⟨z, hz, zw⟩ := hω.1.1
  obtain_dep ⟨x, y, xX, last, _, _⟩ := all z zw
  have xa := ZF.v_ordinal_height_l hZF hV last.1.1 xX
  have oa := v_ordinal_l I hV
  rcases oa.classify hZF.1 with empty | ⟨b, ob, suc⟩ | lim
  · exact (empty x xa).elim
  · exfalso
    obtain_dep ⟨n, hn, d, od, base, sum⟩ := ZF.ot_tail_exists_l I hZF hω oa
    have on := hω.members_areOrdinals K n hn
    have da : M.mem d α := (ZF.ordinalAddition_left_eq_or_mem hZF I on sum).elim (fun e => by
      subst d
      rcases base with empty | lim
      · exact (empty x xa).elim
      · obtain_dep ⟨c, hc, bc⟩ := lim.2.2 b suc.predecessor_mem
        exact (((suc c).mp hc).elim (fun cb => KP.mem_irrefl_d K b (ob.transitive c cb b bc))
          (fun eq => KP.mem_irrefl_d K b ((hZF.1.eq_of_same_members c b eq) ▸ bc))).elim) id
    have dx : d = x := by
      rcases ol_ord_cases_l K od last.1.1 with eq | lt | gt
      · exact eq
      · exact (KP.mem_irrefl_d K α (oa.transitive x xa α (ZF.oa_finite_bound_l hZF I hω last.1 lt hn sum))).elim
      · exact (base.elim (fun h => h x gt) (fun h =>
          KP.mem_irrefl_d K x (last.2 d (ZF.v_ordinal_mem_l I hZF hV da) h x gt))).elim
    obtain_dep ⟨s, t, sx, hl, tx, add⟩ := all n hn
    have e : s = x := hZF.1.eq_of_same_members s x (fun q =>
      ⟨last.2 s sx hl.1 q, hl.2 x xX last.1 q⟩)
    subst s
    subst d
    obtain_dep ⟨p, _, unique⟩ := ZF.ordinalAddition_existsUnique hZF I x on
    have eq := (unique t add).trans ((unique α sum).symm)
    exact KP.mem_irrefl_d K α (ZF.v_ordinal_height_l hZF hV oa (eq ▸ tx))
  · exact lim

/-! ## 力迫扩张读回有限后继句子 -/

/-- 目标中的有限后继句子回拉到旧公式全集，并由旧后继层的最终真值进入同一理论。 -/
theorem ol_event_tail_l {N : Structure.{v}} (hZF : M.Models ZF) (hN : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ords : ∀ b, N.IsOrdinal b → ∃ d, M.IsOrdinal d ∧ e d = b)
    {ω δ C T : M.Domain} (hω : M.IsOmega ω) (hw : N.IsOmega (e ω))
    (limSum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) δ ω ω)
    (hC : Scode_d (kp_pair_l (ZF.modelsKP hZF)) ω C)
    (hT : ∀ a, M.mem a T ↔ M.mem a C ∧ Ol_event_d (kp_pair_l (ZF.modelsKP hZF)) ω a ∧
      Ol_sentence_d (kp_pair_l (ZF.modelsKP hZF)) ω δ a)
    {n : N.Domain} (hn : N.mem n (e ω)) :
    let J := kp_pair_l (ZF.modelsKP hN)
    ∃ a, N.mem a (e T) ∧ ∀ X c R E f, Smem_d J c X R → N.TransitiveSet X →
      N.IsFunctionSpace J E (e ω) X → N.mem f E →
      (Satisfies_d J (e ω) c a f ↔ ∃ x y, N.mem x X ∧ Ol_last_d X x ∧
        N.mem y X ∧ N.IsOrdinalAddition J y x n) := by
  let K := ZF.modelsKP hZF
  let L := ZF.modelsKP hN
  let Q := kp_pair_l K
  let J := kp_pair_l L
  have mem := @image_member_l M N e inj full
  obtain_dep ⟨A, m', F', r', form, read⟩ := ol_tail_sentence_l J hN hw hn
  have hC' := image_scode_l e inj full hZF hN hω hw hC
  obtain_dep ⟨a, aC, ha⟩ := (full C A).mp ((hC' A).mpr ⟨m', F', r', form⟩)
  subst A
  have on := hw.members_areOrdinals L n hn
  have ow := hw.isOrdinal L
  obtain_dep ⟨b, sum, _⟩ := ZF.ordinalAddition_existsUnique hN J (e ω) on
  obtain_dep ⟨d, od, eq⟩ := ords b (ZF.ordinalAddition_isOrdinal hN J ow on sum)
  subst b
  have stage := (ol_stage_image_l K L e inj full ω d).mpr (ol_stage_add_l J hN hw hn sum)
  obtain_dep ⟨m, F, r, code⟩ := (hC a).mp aC
  have code' : Sformula_d J (e ω) (e a) (e m) (e F) (e r) :=
    ⟨image_kpair_l e full code.1, (image_sfm_l e inj full hZF hN hω hw).mp code.2.1, mem.mpr code.2.2⟩
  have sat {α X} (hV : V_d Q α X) (wX : M.mem ω X) (last : Ol_last_d X ω) (dX : M.mem d X) :
      Ol_sentence_d Q ω α a := by
    have ne : ∃ x, M.mem x X := ⟨d, dX⟩
    obtain_dep ⟨c, R, co, rel⟩ := smdl_membership_l Q hZF ne
    obtain_dep ⟨E, hE, _⟩ := senv_space_l Q hZF ω ne
    have sm : Smem_d Q c X R := ⟨co, rel⟩
    have sm' := image_smem_l e inj full K L sm
    have tr' := image_transitive_l e full (v_transitive_l Q hV)
    obtain_dep ⟨D, hD, _⟩ := senv_space_l J hN (e ω) sm'.1.2.1
    have last' : Ol_last_d (e X) (e ω) := ⟨hw.isLimitOrdinal L, fun b hb lim y hy => by
      obtain ⟨x, hx, rfl⟩ := (full X b).mp hb
      let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
      have lim₀ := (KP.limit0_sat_l K ρ .newest).mp
        ((delta0_image_l e inj full (KP.limit0_delta_l _) ρ).mpr
          ((KP.limit0_sat_l L (image_env_l e ρ) .newest).mpr lim))
      obtain ⟨z, hz', rfl⟩ := (full x y).mp hy
      exact mem.mpr (last.2 x hx lim₀ z hz')⟩
    refine (ol_sentence_codes_l Q hZF hω hV sm hE).mpr ⟨⟨m, F, r, code⟩, fun f hf => ?_⟩
    have ff := image_function_l (hEN := L.1) (hPN := KP.exists_pair L) e inj full ((hE f).mp hf)
    have truth := (read (e X) (e c) (e R) D (e f) sm' tr' hD ((hD (e f)).mpr ff)).mpr
      ⟨e ω, e d, mem.mpr wX, last', mem.mpr dX, sum⟩
    exact (satisfies_decode_l Q K.1 co code hE).mpr
      ((image_ssat_l e inj full hZF hN hω hw code.2.1 code.2.2 hE hD hf).mpr
        ((satisfies_decode_l J L.1 sm'.1 code' hD).mp truth))
  refine ⟨e a, (mem (a := a) (b := T)).mpr ((hT a).mpr ⟨aC, ?_, ?_⟩), read⟩
  · refine ⟨d, stage, fun β α hb le suc => ?_⟩
    have oa := KP.successor_isOrdinal K hb.1 suc
    obtain_dep ⟨X, hV⟩ := ZF.v_exists_l Q hZF oa
    have hz := ol_stage_last_l Q hZF hω hb suc hV
    exact sat hV hz.1 hz.2 (ZF.v_ordinal_mem_l Q hZF hV (ordinal_down_l K od oa le suc.predecessor_mem))
  · have ow₀ := hω.isOrdinal K
    obtain_dep ⟨X, hV⟩ := ZF.v_exists_l Q hZF (ZF.ordinalAddition_isOrdinal hZF Q ow₀ ow₀ limSum)
    obtain_dep ⟨wx, last, tail⟩ := ol_omega_tail_l Q hZF hω limSum hV
    exact sat hV wx last (tail d stage)

end YesMetaZFC.SetTheory.OmegaLogic
end _merged_1_Eventual
