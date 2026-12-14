import YesMetaZFC.Model.SetTheory.Nonstandard.Arithmetic.Order
import YesMetaZFC.Model.SetTheory.Nonstandard.Trace

/-! # Henkin 证明码在 PA 约化中的位置 -/
namespace YesMetaZFC.Model.SetTheory.OmegaArithmetic
open Logic FirstOrder FirstOrder.FormalSystem.ProofT FirstOrder.FormalSystem.ProofT.ZFC
open PureFinalTransfer (E)
open PureFinalArithmetic (z suc)
open PureSourceArithmetic (Iteration)
open PureProvability (consistency_m ns_proof_trace_m)
open ReducedProofCodeSemantics (CodeProof)
open Arithmetic (num_l lt_l)
set_option autoImplicit false
attribute [local implicit_reducible] Automation.RelationalTranslation.Expansion.model
attribute [local irreducible] IntrinsicQuotation.quote PureSentenceTransfer.embed_m CodeProof

/-- 原检查器接受的同一个非标准证明码也是 PA 数点，并高于每一个标准数码。 -/
theoremₛ proof_code_in_pa_m :
    ∃ (M : Structure.{0,0,0,0} ℒ) (h : Theory.Models M PureModel.theory),
      (.neg consistency_m : Sentence ℒ).TrueIn M ∧
      let N := (E h).model
      let A := reduct_m (PureZFCModels.models h)
      Theory.Models A Logic.Arithmetic.PA.theory_m ∧
      ∃ (p : num_l A) (f : N.Carrier .set),
        CodeProof N p.val ((IntrinsicQuotation.quote (PureSentenceTransfer.embed_m .falsum)).eval
          (Env.empty : Env N [] [])) ∧
        Iteration N p.val (z N) (suc N) f p.val ∧
        ∀ k, lt_l (Arithmetic.Numeral.value_l k) p := by
  obtain_dep ⟨M, h, hc, p, f, hp, ck, ht, hr⟩ := ns_proof_trace_m
  refine_pack ⟨M, h, hc, pure_models_pa_m h, ⟨p, hp⟩, f, ck, ht, ?_⟩
  intro k
  apply (pure_lt_m h _ _).mpr
  exact (congrArg (fun x => PureModel.membership M x p) (numeral_val_m (PureZFCModels.models h) k)).mpr
    ((PureFinalArithmetic.mem_final h _ _).mp (hr k).1)

end YesMetaZFC.Model.SetTheory.OmegaArithmetic
