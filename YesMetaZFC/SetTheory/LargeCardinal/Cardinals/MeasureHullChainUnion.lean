import YesMetaZFC.SetTheory.FinitaryDirected
import YesMetaZFC.Model.SetTheory.Embedding.Elementary

/-! # 内部初等壳有向并的完整初等性

只把每个公式实际需要的内部有限参数放入一个阶段，再在那里回拉见证。
最后复用有限支撑的 Tarski–Vaught 转换，不要求整个 ω 长赋值落入单个阶段。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 完整见证回拉在指定基点下给出全部内部有限参数的 Skolem 闭性。 -/
theorem mh_skolem_closed_l (hZF : M.Models ZF) {ω c H u C N : M.Domain}
    (hNH : M.MemberSubset N H) (hu : M.mem u N) (tv : Stv_d I ω c H C N) :
    Ssk_closed_d I ω c H u C N := by
  intro a i n s ha hi hn hs existsWitness
  obtain_dep ⟨f, fill, hf⟩ := senv_fill_exists_l I hZF hs hu
  have hsH := hs.mono_target_l I hNH
  obtain_dep ⟨x, hx, witness⟩ := existsWitness
  obtain_dep ⟨g, update, _⟩ := senv_update_exists_l I hZF (hf.mono_target_l I hNH) hi hx
  have truth := (ssk_wit_decode_l I hZF.1 hn hsH fill update).mp witness
  obtain_dep ⟨y, q, hy, hyq, truth⟩ := tv a i f ha hi hf ⟨x, g, hx, update, truth⟩
  exact_pack ⟨y, hy, n, f, q, hn, hsH, fill, hyq, truth⟩

/-- 实际有向初等子结构族的并仍是完整内部初等子结构。 -/
theorem mh_elementary_union_l (hZF : M.Models ZF) {ω c H R D N : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d I c H R) (hne : ∃ A, M.mem A D)
    (union : M.IsUnionOf N D)
    (directed : ∀ A B, M.mem A D → M.mem B D →
      ∃ E, M.mem E D ∧ M.MemberSubset A E ∧ M.MemberSubset B E)
    (stages : ∀ A, M.mem A D → ∃ d S, Ssub_d I c d H R A S ∧ Selem_d I ω c d) :
    ∃ d S, Ssub_d I c d H R N S ∧ Selem_d I ω c d := by
  obtain ⟨C, codes⟩ := scode_exists_l I hZF hω
  obtain ⟨A₀, ha₀⟩ := hne
  obtain_dep ⟨d₀, S₀, sub₀, _⟩ := stages A₀ ha₀
  obtain ⟨u, hu₀⟩ := sub₀.target.2.1
  have huN := (union u).mpr ⟨A₀, ha₀, hu₀⟩
  have hNH : M.MemberSubset N H := by
    intro x hx
    obtain_dep ⟨A, ha, hxA⟩ := (union x).mp hx
    obtain_dep ⟨d, S, sub, _⟩ := stages A ha
    exact sub.subset x hxA
  apply selem_of_skolem_l I hZF hω model codes hNH huN
  intro a i n s ha hi hn hs witness
  obtain_dep ⟨A, hAD, hsA⟩ := ZF.fc_directed_fseq_l I hZF hω ⟨A₀, ha₀⟩ union directed n hn s hs
  obtain_dep ⟨B, hBD, hAB, hA₀B⟩ := directed A A₀ hAD ha₀
  obtain_dep ⟨d, S, sub, elem⟩ := stages B hBD
  have tv := stv_of_selem_l I hZF hω sub codes elem
  have closed := mh_skolem_closed_l I hZF sub.subset (hA₀B u hu₀) tv
  obtain_dep ⟨x, hxB, hx⟩ := closed a i n s ha hi hn (hsA.mono_target_l I hAB) witness
  exact ⟨x, (union x).mpr ⟨B, hBD, hxB⟩, hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
