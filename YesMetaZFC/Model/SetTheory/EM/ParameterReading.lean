import YesMetaZFC.Model.SetTheory.EM.FiniteSupport
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource

/-! # 规范有限参数在实际完整赋值中的读取

先拼接序数值列与基集值列，再用指定点补全。模型内的加法与标准有限数码
精确对应，因此编译器的前 n+m 槽读取原参数，最后一槽读取默认点。
满足关系的对应来自这些实际图条目，不把赋值匹配作为输入合同。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 规范参数：序数在前，基集参数居中，默认点在最后。 -/
noncomputable def Pr_values_l {n m : Nat} (a : Fin n → M.Domain) (b : Fin m → M.Domain) (u : M.Domain) :
    Fin (n + m + 1) → M.Domain := Fin.lastCases u (Fin.addCases a b)

/-- 内部序数加法在标准有限数码上与宿主自然数加法一致。 -/
theorem pr_num_add_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω)
    {n m : Nat} {N P K : M.Domain} (hN : Num_d n N) (hP : Num_d m P)
    (h : M.IsOrdinalAddition I K N P) : Num_d (n + m) K := by
  induction m generalizing P K with
  | zero =>
    have eq := (ZF.ordinalAddition_zero_iff hZF I hP).mp h
    exact eq.symm ▸ hN
  | succ m ih =>
    obtain_dep ⟨P', hP', succ⟩ := hP
    have ho := hω.members_areOrdinals (ZF.modelsKP hZF) P' (num_mem_l hZF.1 hω hP')
    obtain_dep ⟨K', add, step⟩ := (ZF.ordinalAddition_successor_iff hZF I ho succ).mp h
    exact ⟨K', ih hP' add, step⟩

/-- 真实拼接与补全一次给出全部规范坐标条目，并同时读取所有内部公式码。 -/
theorem wt_parameters_env_l (hZF : M.Models ZF) {ω c X B u N p s : M.Domain}
    (hω : M.IsOmega ω) {n m : Nat} (a : Fin n → M.Domain) (b : Fin m → M.Domain)
    (hN : Num_d n N) (hs : Wt_seq_d I a s) (hp : Wt_seq_d I b p)
    (ha : ∀ i, M.mem (a i) X) (hb : ∀ i, M.mem (b i) B)
    (hBX : M.MemberSubset B X) (hu : M.mem u X) :
    ∃ f, M.IsSetFunctionFromTo I f ω X ∧
      (∀ q, Mc_truth_d I ω c X B u N q p s ↔ Satisfies_d I ω c q f) ∧
      ∀ (i : Fin (n + m + 1)) k, Num_d i.val k → M.PairMember I k (Pr_values_l a b u i) f := by
  have hKP := ZF.modelsKP hZF
  obtain ⟨P, hP⟩ := num_exists_l hKP m
  have hn := num_mem_l hZF.1 hω hN
  have hm := num_mem_l hZF.1 hω hP
  have fs := hs.function_l I hKP hN ha
  have fp := hp.function_l I hKP hP hb
  have fpX := hp.function_l I hKP hP (fun i => hBX (b i) (hb i))
  obtain_dep ⟨K, q, hk, add, fq, head, tail⟩ := ZF.fseq_join_l I hZF hω hn hm fs fpX
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I hZF fq hu
  have hK := pr_num_add_l I hZF hω hN hP add
  have lift k x (edge : M.PairMember I k x q) : M.PairMember I k x f :=
    (fill.2 k x).mpr ⟨hω.transitive hKP K hk k (fq.input_mem_of_pairMember edge),
      Or.inl ⟨fq.input_mem_of_pairMember edge, edge⟩⟩
  refine ⟨f, ff, fun _ => mc_truth_decode_l I hZF hω hm fp hk add fq head tail fill, ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro k code
    have eq := num_unique_l hZF.1 code hK
    subst k
    simpa only [Pr_values_l, Fin.lastCases_last] using
      (fill.2 K u).mpr ⟨hk, Or.inr ⟨KP.mem_irrefl_d hKP K, rfl⟩⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro k code
      simpa only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left] using
        lift k (a j) ((head.2 k (a j)).mp ((hs.entries k (a j)).mpr ⟨j, code, rfl⟩)).2
    · intro k code
      obtain ⟨j', hj⟩ := num_exists_l hKP j.val
      obtain_dep ⟨_, l, hl, edge⟩ := (tail.2 j' (b j)).mp ((hp.entries j' (b j)).mpr ⟨j, hj, rfl⟩)
      have eq := num_unique_l hZF.1 (pr_num_add_l I hZF hω hN hj hl) code
      simpa only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_right] using eq ▸ lift l (b j) edge

/-- 指定参数直接组成原关系结构上的有限赋值，列外也固定为默认点。 -/
noncomputable def pr_env_l {X R : M.Domain} (hX : ∃ x, M.mem x X) {n m : Nat}
    (a : Fin n → M.Domain) (b : Fin m → M.Domain) (u : M.Domain)
    (ha : ∀ i, M.mem (a i) X) (hb : ∀ i, M.mem (b i) X) (hu : M.mem u X) :
    Env (smdl_structure_l I (R := R) hX) (n + m + 1) where
  bound i := ⟨Pr_values_l a b u i, by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Pr_values_l, Fin.lastCases_last] using hu
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left] using ha j
      · simpa only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_right] using hb j⟩
  free _ := ⟨u, hu⟩

/-- 对编译器实际产生的码，拼接真值精确等于源公式的参数真值。 -/
theorem pr_compile_read_l (hZF : M.Models ZF) {ω c X R B u N p s q l F k : M.Domain}
    (hω : M.IsOmega ω) (hM : Smdl_d I c X R) {n m d : Nat}
    (φ : Formula d (n + m + 1)) (v : Fin (n + m + 1) → M.Domain)
    (hq : Sformula_d I ω q l F k) (hv : ∀ i, Num_d i.val (v i))
    (compile : Scompile_d I ω l F k v φ)
    (a : Fin n → M.Domain) (b : Fin m → M.Domain)
    (hN : Num_d n N) (hs : Wt_seq_d I a s) (hp : Wt_seq_d I b p)
    (ha : ∀ i, M.mem (a i) X) (hb : ∀ i, M.mem (b i) B)
    (hBX : M.MemberSubset B X) (hu : M.mem u X) :
    Mc_truth_d I ω c X B u N q p s ↔ Definitional.Semantics.satisfies Semantics.interpretation
      (pr_env_l I (R := R) hM.2.1 a b u ha (fun i => hBX (b i) (hb i)) hu) φ := by
  obtain_dep ⟨f, ff, truth, entries⟩ := wt_parameters_env_l I hZF hω a b hN hs hp ha hb hBX hu
  obtain ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  exact (truth q).trans ((satisfies_decode_l I hZF.1 hM hq hE).trans
    (compile X R hM.2.1 E hE f ((hE f).mpr ff)
      (pr_env_l I (R := R) hM.2.1 a b u ha (fun i => hBX (b i) (hb i)) hu)
      (fun i => entries i (v i) (hv i))))

/-- 源公式只编译一次，同一码统一读取任意两段标准有限参数及末槽默认点。 -/
theorem pr_source_compile_l (hZF : M.Models ZF) {ω c X R B u : M.Domain}
    (hω : M.IsOmega ω) (hM : Smdl_d I c X R) {n m d : Nat}
    (φ : Formula d (n + m + 1)) (hφ : φ.FreeClosed)
    (hBX : M.MemberSubset B X) (hu : M.mem u X) :
    ∃ q l F k, Sformula_d I ω q l F k ∧
      ∀ (a : Fin n → M.Domain) (b : Fin m → M.Domain) N p s,
        Num_d n N → Wt_seq_d I a s → Wt_seq_d I b p →
        ∀ (ha : ∀ i, M.mem (a i) X) (hb : ∀ i, M.mem (b i) B),
          Mc_truth_d I ω c X B u N q p s ↔ Definitional.Semantics.satisfies Semantics.interpretation
            (pr_env_l I (R := R) hM.2.1 a b u ha (fun i => hBX (b i) (hb i)) hu) φ := by
  obtain_dep ⟨q, l, F, k, v, hq, hv, compile⟩ := source_compile_l I hZF hω φ hφ
  exact_pack ⟨q, l, F, k, hq, fun a b N p s hN hs hp ha hb =>
    pr_compile_read_l I hZF hω hM φ v hq hv compile a b hN hs hp ha hb hBX hu⟩

end YesMetaZFC.SetTheory.Internal
