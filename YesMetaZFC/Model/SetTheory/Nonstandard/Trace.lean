import YesMetaZFC.Model.SetTheory.Nonstandard.NaturalJump
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Pure
import YesMetaZFC.Model.ZFC.ConsistencyModels
import YesMetaZFC.Model.ZFC.Pure.PureArithmeticOrder
import YesMetaZFC.Model.ZFC.Pure.PureSourceArithmeticRecurrence

/-! # 非标准步长的后继轨迹

沿用加法的集合函数图。轨迹定义在步长 d 的后继上，因而包含终点 d。
对标准位置 k 可以在外部逐项读取，即使整个图的长度在外部是非标准的。
-/
namespace YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureProvability

open PureModel PureFinalArithmetic PureFinalTransfer PureSourceCoding
open PureSourceArithmetic PureSourceMappings ReducedProofCodeSemantics
open _root_.YesMetaZFC.SetTheory.Definitional
open _root_.YesMetaZFC.SetTheory.Internal (Std_d Ns_steps_d ns_above_l ns_steps_iff_l)
open _root_.YesMetaZFC.Automation.RelationalTranslation
open _root_.YesMetaZFC.Model.SmallGraph (zfc_consistent)

set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local implicit_reducible] _root_.YesMetaZFC.SetTheory.signature Expansion.model
attribute [local irreducible] ReducedProofPresentation.presentation PureRosser.translate
universe u
variable {M : Structure.{0, 0, 0, u} ℒ}

/-- 非标准长度的后继轨迹在每个标准位置读出相应的有限次后继，终点位于这些读数之外。 -/
theorem ns_trace_m (hM : Theory.Models M theory) {a d : Carrier M} :
    let N := (E hM).model
    mem N a (w N) → mem N d (w N) → (∀ k, d ≠ numeral N k) →
      ∃ f, Iteration N d a (suc N) f (sum N d a) ∧
        ∀ k, mem N (numeral N k) d ∧ value N f (numeral N k) = Nat.repeat (suc N) k a ∧
          Nat.repeat (suc N) k a ≠ sum N d a := by
  intro N ha hd hn
  let R := Project.FirstOrderSemantics.reduct M
  have Z := project_modelsZF hM
  have K := _root_.YesMetaZFC.SetTheory.ZF.modelsKP Z
  have hω : R.IsOmega (w N) := by
    rw [omega_final hM]
    exact PureNaturalInduction.omega_project hM
  have hsucc (x : Carrier M) : R.SuccessorOf (suc N x) x := by
    rw [succ_final hM]
    exact PureNaturalInduction.succ_project hM x
  have hnonstandard : ¬ Std_d (M := R) d :=
    fun ⟨k, h⟩ => hn k ((PureStandardCut.std_num_iff_m hM k).mp h)
  have hbefore (k : Nat) : mem N (numeral N k) d :=
    ns_above_l K hω hd hnonstandard ⟨k, (PureStandardCut.std_num_iff_m hM k).mpr rfl⟩
  obtain_dep ⟨_, f, t⟩ := specification (PureZFCModels.models hM) .addition hd ha
  have ht : Iteration N d a (suc N) f (sum N d a) := t
  have hvalue (k : Nat) : value N f (numeral N k) = Nat.repeat (suc N) k a := by
    induction k with
    | zero => exact ht.2.1
    | succ k ih => exact (ht.2.2.1 _ (hbefore k)).trans (congrArg (suc N) ih)
  have ha' := (mem_final hM a (w N)).mp ha
  have hd' := (mem_final hM d (w N)).mp hd
  rw [omega_final hM] at ha' hd'
  -- 原加法图的第一个参数是长度，序数加法把长度写在右侧。
  have hadd : R.IsOrdinalAddition (PureKuratowskiProject.interpretation hM) (sum N d a) a d := by
    rw [add_final hM, PureArithmeticOrder.add_comm hM hd' ha']
    exact PureArithmeticStage.arithmetic_correct hM .addition ha' hd'
  -- 有限次外部后继抵达终点时，步长必为相应的标准数码。
  have hsteps (k : Nat) : Ns_steps_d (M := R) a k (Nat.repeat (suc N) k a) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ⟨_, ih, hsucc _⟩
  refine ⟨f, ht, fun k => ⟨hbefore k, hvalue k, ?_⟩⟩
  intro he
  exact hnonstandard ⟨k, (ns_steps_iff_l Z _ (hω.members_areOrdinals K a ha) hadd k).mp (he ▸ hsteps k)⟩

/-- 在相信 ZFC 有矛盾证明的模型中，原检查器接受的证明码可作为实际轨迹的终点。 -/
theorem ns_proof_trace_m :
    ∃ (M : Structure.{0, 0, 0, 0} ℒ) (hM : Theory.Models M theory),
      (.neg consistency_m : Sentence ℒ).TrueIn M ∧
        let N := (E hM).model
        ∃ p f, mem N p (w N) ∧
          CodeProof N p ((IntrinsicQuotation.quote (PureSentenceTransfer.embed_m .falsum)).eval
            (Env.empty : Env N [] [])) ∧
          Iteration N p (z N) (suc N) f p ∧
          ∀ k, mem N (numeral N k) p ∧ value N f (numeral N k) = numeral N k := by
  obtain ⟨M, h⟩ := exists_model_not_con_m
  obtain ⟨hc, hM⟩ := Theory.models_insert.mp h
  have hn : ¬ ¬ (provable_m (.falsum : Sentence ℒ)).TrueIn M := hc
  obtain_dep ⟨p, hpω, hpCode, hpNonstandard⟩ :=
    nonstandard_proof_m hM (φ := .falsum) zfc_consistent (Classical.byContradiction hn)
  let N := (E hM).model
  have hN := PureZFCModels.models hM
  have hz : mem N (z N) (w N) := (PureSourceInfinity.omega_closed hN).1
  obtain_dep ⟨f, ht, hread⟩ := ns_trace_m hM (a := z N) (d := p) hz hpω hpNonstandard
  have hsum : sum N p (z N) = p := at_zero hN .addition (left := p) hpω
  change Iteration N p (z N) (suc N) f (sum N p (z N)) at ht
  rw [hsum] at ht
  have hnum (k : Nat) : Nat.repeat (suc N) k (z N) = numeral N k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (suc N) ih
  refine_pack ⟨M, hM, hc, p, f, hpω, hpCode, ht, ?_⟩
  intro k
  exact ⟨(hread k).1, (hread k).2.1.trans (hnum k)⟩

end YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureProvability
