import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 内部初等映射对不可分辨元公式的作用

先拼接元组和基集参数，再补全为整张赋值图。
映射逐项作用于元组并固定参数和默认点，故两张完整赋值图相容。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  (Z : M.Models ZF) {ω c X B u n m p s t j d Y a l F r : M.Domain}

include Z

theoremₛ Smap_d.mc_truth_l (hw : M.IsOmega ω) (map : Smap_d I ω c d X Y j)
    (fix : ∀ x, M.mem x B → M.PairMember I x x j) (uu : M.PairMember I u u j)
    (hn : M.mem n ω) (hm : M.mem m ω) (hp : M.IsSetFunctionFromTo I p m B)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t n Y)
    (st : Smap_assign_d I n j s t) (ha : Sformula_d I ω a l F r) :
    Mc_truth_d I ω c X B u n a p s ↔ Mc_truth_d I ω d Y B u n a p t := by
  have emb := map.1.1
  have px := hp.mono_target_l I (fun x hx => emb.input_mem_of_pairMember (fix x hx))
  have py := hp.mono_target_l I (fun x hx => emb.output_mem_of_pairMember (fix x hx))
  obtain_dep ⟨k, q, hk, add, fq, head, tail⟩ := ZF.fseq_join_l I Z hw hn hm hs px
  obtain_dep ⟨k', q', hk', add', fq', head', tail'⟩ := ZF.fseq_join_l I Z hw hn hm ht py
  have om := hw.members_areOrdinals (ZF.modelsKP Z) m hm
  obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique Z I n om
  have eq := (unique k' add').trans (unique k add).symm
  subst k'
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I Z (ω := ω) fq (emb.input_mem_of_pairMember uu)
  obtain_dep ⟨g, fill', fg⟩ := senv_fill_exists_l I Z (ω := ω) fq' (emb.output_mem_of_pairMember uu)
  obtain_dep ⟨C, codes, read⟩ := map.2
  apply (mc_truth_decode_l I Z hw hm hp hk add fq head tail fill).trans
  apply Iff.trans _ (mc_truth_decode_l I Z hw hm hp hk add fq' head' tail' fill').symm
  apply read a f g ((codes a).mpr ⟨l, F, r, ha⟩) ff fg
  intro i iw x y ix xy
  apply (fill'.2 i y).mpr
  refine ⟨iw, ?_⟩
  rcases ((fill.2 i x).mp ix).2 with ⟨ik, iq⟩ | ⟨ik, xu⟩
  · refine .inl ⟨ik, ?_⟩
    rcases (ZF.ordinalAddition_mem_iff Z I om add).mp ik with h | ⟨b, bm, plus⟩
    · exact ((head'.2 i y).mp (st i h x y ((head.2 i x).mpr ⟨h, iq⟩) xy)).2
    · have bx := (tail.2 b x).mpr ⟨bm, i, plus, iq⟩
      have yx := emb.1.2 x y x xy (fix x (hp.output_mem_of_pairMember bx))
      subst y
      obtain_dep ⟨_, e, ed, ex⟩ := (tail'.2 b x).mp bx
      obtain_dep ⟨_, _, unique'⟩ := ZF.ordinalAddition_existsUnique Z I n (om.mem bm)
      exact (unique' e ed).trans (unique' i plus).symm ▸ ex
  · subst x
    exact .inr ⟨ik, emb.1.2 u y u xy uu⟩

end YesMetaZFC.SetTheory.Internal
