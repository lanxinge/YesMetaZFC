import YesMetaZFC.SetTheory.Pmax.Condition.PreparationCaptureTrace
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPartitionBranch
import YesMetaZFC.SetTheory.Pmax.Prep.SemiproperStationary

/-! # 从初段半适当族恢复整个坍缩中的分割分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 在实际中间模型一次捕获可数列。进入大扩张后，反链使用原捕获行，
    与起始正集不交的补集条目自动排除。后段只使用平稳性保持。 -/
theorem co_reflected_partition_branch_l (CM : M.Models ZFC) (ZE : E.Models ZF)
    {ω κ X ℓ W c R A_seq : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) κ ω)
    (hX : Oc_stationary_d κ X)
    (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ℓ κ ω)
    (core : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ℓ W)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c W R)
    (rows : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) A_seq ω W)
    (sp : ∀ n A, Rd_entry_d n A A_seq → (∀ B, M.mem B A → M.MemberSubset B κ) ∧
      Sp_semiproper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ A)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (keep : ∀ D, Oc_stationary_d κ D → Oc_stationary_d (e κ) (e D))
    {J F : E.Domain} (ns : Ns_ideal_d (e κ) J) (seq : Id_part_seq_d (e ω) (e κ) J (e X) F)
    (exactRow : ∀ n A B, Rd_entry_d n A A_seq → M.mem B A →
      (∃ P, Rd_entry_d (e n) P F ∧ E.mem (e B) P) ∨ (∀ x, E.mem x (e B) → ¬ E.mem x (e X))) :
    ∃ B, Id_part_branch_d (e ω) F B := by
  let Z := ZFC.models_zf_l CM
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨o,empty⟩ := KP.exists_empty K
  have small : M.CardinalLessOrEqual I o ω := ZF.exists_inclusionInjection Z I (fun x hx => (empty x hx).elim)
  obtain ⟨χ,H,cH,RH,T₀,T₁,T₂,T₃,Y,d,S,b,pack,sub,elem,_,_,closed,bX,bκ,trace,capture⟩ :=
    sp_countable_families_l CM hw hκ add core source rows sp hX small
  obtain ⟨_,_,_,_,_,κY,_⟩ := pack.closed_props_l CM sub.subset closed
  have tr := ZF.h_transitive_l I Z pack.hset
  have em {x y} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have subimage {A B : M.Domain} (sub : M.MemberSubset A B) : E.MemberSubset (e A) (e B) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (ef A x).mp hx
    exact em.mpr (sub y hy)
  apply co_partition_captured_branch_l ZE seq (Y := e Y) (b := e b)
  · intro n P hn nP
    obtain ⟨m,hm,rfl⟩ := (ef ω n).mp hn
    obtain ⟨A,_,mA⟩ := rows.2.2 m hm
    obtain ⟨B,a,bA,bY,atr,aB⟩ := capture m A mA
    have eq := Z.1.eq_of_same_members a b (fun x => (atr x).trans (trace x).symm)
    have bB : M.mem b B := eq ▸ aB
    rcases exactRow m A B mA bA with ⟨P',mP',bP'⟩ | dis
    · exact ⟨e B,(seq.2.2.2.1 (e m) P' P mP' nP) ▸ bP',em.mpr bY,em.mpr bB⟩
    · exact (dis (e b) (em.mpr bB) (em.mpr bX)).elim
  · intro A B aY bY ba bb
    obtain ⟨A₀,aY₀,rfl⟩ := (ef Y A).mp aY
    obtain ⟨B₀,bY₀,rfl⟩ := (ef Y B).mp bY
    obtain ⟨D,d,da,db⟩ := co_trace_stationary_meet_l Z hw tr pack.hmem sub elem κY bκ trace
      (fun C hC => ZF.h_subsets_l I Z pack.reg.isLimitOrdinal pack.hset (sub.subset κ κY) C hC.1.1)
      aY₀ bY₀ (em.mp ba) (em.mp bb)
    exact ⟨e D,(ns_pos_iff_stationary_l ns _).mpr (keep D d),subimage da,subimage db⟩

end YesMetaZFC.SetTheory.Pmax
