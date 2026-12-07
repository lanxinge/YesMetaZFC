import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargePower
import YesMetaZFC.SetTheory.Pmax.Hull.BranchClosure

/-! # 实际大壳中固定旧高度的完整类树分支模式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private noncomputable def co_large_branch_m {n} (T : UnarySchema n) (R H : BinarySchema n) : Formula 1 1 :=
  co_close_params_m n (mb_class_branch_m T R H (fun i => .bound i.castSucc) (.bound (Fin.last n)))

private theorem co_large_branch_closed_l {n} (T : UnarySchema n) (R H : BinarySchema n) :
    (co_large_branch_m T R H).FreeClosed := co_close_params_closed_l _
      (mb_class_branch_closed_l T R H (fun i => .bound i.castSucc) (.bound (Fin.last n)) (fun _ => rfl) rfl)

private theorem co_large_branch_valid_l {n} (T : UnarySchema n) (R H : BinarySchema n) :
    Co_large_formula_d.{u} (co_large_branch_m T R H) := by
  intro E CE w σ θ Y hw wθ lim cf _ layer ny ρ small
  let Z := ZFC.models_zf_l CE
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := rt_model_l Y ny
  let a (i : Fin n) : Term (n+1) := .bound i.castSucc
  let t : Term (n+1) := .bound (Fin.last n)
  apply (co_close_params_sat_l (mb_class_branch_m T R H a t) ρ).mpr
  intro η _ h
  let κ : L.Domain := η.bound (Fin.last n)
  have kσ : E.mem κ.val σ := by
    change E.mem (η.bound (Fin.last n)).val σ
    rw [h]
    exact small 0
  have kθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ kσ)
    (fun lt => lim.1.transitive σ lt κ.val kσ)
  obtain_dep ⟨c,S,src⟩ := smdl_membership_l I Z ⟨κ.val,κ.property⟩
  let P := smdl_structure_l I (R := S) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  have b : Mb_branch_schema_d P ⟨κ.val,κ.property⟩ :=
    mb_h_branch_l CE hw cf wθ layer src (⟨κ.val,κ.property⟩ : P.Domain) kθ kσ
  have sat := (mb_class_branch_sat_l ext (⟨η.bound,η.free⟩ : Env P (n+1)) T R H a t).mpr
    (b T R H ⟨fun i => η.bound i.castSucc,η.free⟩)
  exact (smem_formula_l I src ny _ η).mpr sat

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一个大壳泛型中的高度是原序数的检查值，树参数遍历全部迫后元素。 -/
theorem co_large_slice_branch_collapse_l {ω μ σ θ H c S N d T j : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ) (layer : H_d I θ H)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H j)
    {Q R z b κ : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    {Q' R' z' b' κ' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (qj : Rd_entry_d Q.val Q'.val j) (rj : Rd_entry_d R.val R'.val j)
    (zj : Rd_entry_d z.val z'.val j) (bj : Rd_entry_d b.val b'.val j) (kj : Rd_entry_d κ.val κ'.val j)
    (O' : Cond_order_d M Q'.val R'.val z'.val) (bQ : M.mem b'.val Q'.val) (bz : b'.val ≠ z'.val)
    (size : M.CardinalLessOrEqual I Q'.val μ) (kσ : M.mem κ'.val σ)
    (kp : (smdl_structure_l I (R := T) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := T) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := T) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := T) src.1.2.1) Q R z)
    {G : (smdl_structure_l I (R := T) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := T) src.1.2.1) Q R z G) (bg : G b) :
    let L := smdl_structure_l I (R := T) src.1.2.1
    let E := ext_structure_l (il_weak_names_l kp wf Q) G
    ∀ e : L.Domain → E.Domain, (∀ a, (e a).val = ground_map_l L wf a) → Mb_branch_schema_d E (e κ) := by
  intro L E e ev n A B C ρ
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
    (fun lt => lim.1.transitive σ lt ω wσ)
  have kV := mh_h_kp_l CM hw lim wθ layer dst
  let ψ := co_large_branch_m A B C
  have close : ψ.FreeClosed := co_large_branch_closed_l A B C
  have forced := co_large_slice_formula_force_l CM hw wσ μσ strong cf layer dst O' bQ bz size
    (fun _ : Fin 1 => κ') (fun _ => kσ) ψ close (co_large_branch_valid_l A B C)
  have read := co_checked_force_collapse_l Z hw src dst map kp.1 kV.1 qj rj zj bj ψ close
    (fun _ : Fin 1 => κ) (fun _ : Fin 1 => κ') (fun _ => kj) forced
  have sat := co_checked_force_eval_l kp sep wf O g bg ψ close (fun _ : Fin 1 => κ) read b e ev
  let η : Env E (n+1) := ⟨Fin.lastCases (e κ) ρ.bound,fun _ => e b⟩
  let a (i : Fin n) : Term (n+1) := .bound i.castSucc
  let t : Term (n+1) := .bound (Fin.last n)
  let φ := mb_class_branch_m A B C a t
  have ht : η.bound (Fin.last n) = e κ := by simp only [η,Fin.lastCases_last]
  have yes := (co_close_params_sat_l φ (⟨fun _ => e κ,fun _ => e b⟩ : Env E 1)).mp sat η rfl ht
  let ζ : Env E (n+1) := ⟨η.bound,ρ.free⟩
  have move := (Formula.closed_env_l φ (mb_class_branch_closed_l A B C a t (fun _ => rfl) rfl)
    (show η.bound = ζ.bound from rfl)).mp yes
  have ext := ext_extensional_l (il_weak_names_l kp wf Q) G
  simpa only [a,t,ζ,η,Term.eval_bound,Fin.lastCases_castSucc,Fin.lastCases_last] using
    (mb_class_branch_sat_l ext ζ A B C a t).mp move

end YesMetaZFC.SetTheory.Pmax
