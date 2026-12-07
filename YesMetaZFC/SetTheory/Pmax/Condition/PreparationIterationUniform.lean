import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargePower
import YesMetaZFC.SetTheory.Pmax.Hull.UniformClosure
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep

/-! # 同一准备泛型中的大壳临界长度统一化 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 迫后任意参数的二元公式都可统一化，定义域按保留的共尾度有界。 -/
theorem co_large_uniform_valid_l {n} (φ : BinarySchema n) : Co_large_formula_d.{u} (co_large_uniform_m φ) := by
  intro F CF ω σ θ H hw wθ lim cf _ layer nH ρ small
  let Z := ZFC.models_zf_l CF
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := rt_model_l H nH
  let e (i : Fin n) : Term (n+1) := .bound i.castSucc
  let t : Term (n+1) := .bound (Fin.last n)
  apply (co_close_params_sat_l (co_uniform_m φ e t) ρ).mpr
  intro η _ h
  let κ : L.Domain := η.bound (Fin.last n)
  have kσ : F.mem κ.val σ := by
    change F.mem (η.bound (Fin.last n)).val σ
    rw [h]
    exact small 0
  have kθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ kσ)
    (fun lt => lim.1.transitive σ lt κ.val kσ)
  obtain_dep ⟨c,R,src⟩ := smdl_membership_l I Z ⟨κ.val,κ.property⟩
  let X := smdl_structure_l I (R := R) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have un : Sc_uniform_schema_d X ⟨κ.val,κ.property⟩ := mh_h_uniform_schema_l CF hw cf wθ kθ kσ layer src
  apply (smem_formula_l I src nH _ η).mpr
  exact (co_uniform_sat_l (smem_ext_l I src.1 src.2 tr Z.1) φ e t (⟨η.bound,η.free⟩ : Env X (n+1))).mpr
    (un φ ⟨fun i => η.bound i.castSucc,η.free⟩)

/-- 每个正则遗传截面在自身的全部序数上满足原语言统一化模式。 -/
theorem co_ordinal_uniform_h_l (CM : M.Models ZFC) {ω χ H c S : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) χ)
    (wχ : M.mem ω χ) (hered : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) χ H)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c H S) {n} (φ : BinarySchema n) :
    (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (R := S) src.1.2.1).SatisfiesSentence
      (co_ordinal_uniform_s φ) := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := smdl_structure_l I (R := S) src.1.2.1
  let kp := mh_h_kp_l CM hw reg.isLimitOrdinal wχ hered src
  have tr := ZF.h_transitive_l I Z hered
  refine (Structure.satisfiesSentence_iff L (co_ordinal_uniform_s φ)).mpr fun f => ?_
  let ρ : Env L 0 := ⟨Fin.elim0,f⟩
  refine (Formula.satisfies_forall_iff ρ _).mpr fun κ => (Formula.satisfies_imp_iff (ρ.push κ) ..).mpr fun ord => ?_
  have oκ := (Formula.satisfies_isOrdinal_iff (ρ.push κ) .newest).mp ord
  let ζ := image_env_l (M := L) (N := M) Subtype.val (ρ.push κ)
  have oκ₀ : M.IsOrdinal κ.val := (KP.ord0_sat_l (ZF.modelsKP Z) ζ .newest).mp
    ((smem_delta_image_l I src tr (KP.ord0_delta_l .newest) (ρ.push κ)).mp
      ((KP.ord0_sat_l kp (ρ.push κ) .newest).mpr oκ))
  have kχ := Prep.h_ordinal_lt_of_mem_l CM reg.isCardinal hered oκ₀ κ.property
  have un : Sc_uniform_schema_d L κ := mh_h_uniform_schema_l CM hw reg wχ kχ kχ hered src
  let e (i : Fin n) : Term (n+1) := .bound i.castSucc
  let t : Term (n+1) := .bound (Fin.last n)
  apply (co_close_params_sat_l (co_uniform_m φ e t) (ρ.push κ)).mpr
  intro η _ same
  apply (co_uniform_sat_l kp.1 φ e t η).mpr
  change ∀ A, L.MemberSubset A (η.bound (Fin.last n)) → _
  change η.bound (Fin.last n) = κ at same
  rw [same]
  exact un φ ⟨fun i => η.bound i.castSucc,η.free⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 把同一临界长度的全模式沿原大壳回嵌和实际准备滤子求值。 -/
theorem co_large_uniform_collapse_l {ω μ σ θ H c S N d T j : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ) (layer : H_d I θ H)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H j)
    {Q R z b κ : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    {Q' R' z' b' κ' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (qj : Rd_entry_d Q.val Q'.val j) (rj : Rd_entry_d R.val R'.val j) (zj : Rd_entry_d z.val z'.val j)
    (bj : Rd_entry_d b.val b'.val j) (kj : Rd_entry_d κ.val κ'.val j)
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
    ∀ (e : L.Domain → E.Domain), (∀ a, (e a).val = ground_map_l L wf a) →
      ∀ {n} (φ : BinarySchema n), Formula.satisfies (⟨fun _ => e κ,fun _ => e b⟩ : Env E 1) (co_large_uniform_m φ) := by
  intro L E e ev n φ
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
    (fun lt => lim.1.transitive σ lt ω wσ)
  have kV := mh_h_kp_l CM hw lim wθ layer dst
  have close := co_large_uniform_closed_l φ
  have forced := co_large_slice_formula_force_l CM hw wσ μσ strong cf layer dst O' bQ bz size
    (fun _ : Fin 1 => κ') (fun _ => kσ) (co_large_uniform_m φ) close (co_large_uniform_valid_l φ)
  have read := co_checked_force_collapse_l Z hw src dst map kp.1 kV.1 qj rj zj bj (co_large_uniform_m φ) close
    (fun _ : Fin 1 => κ) (fun _ : Fin 1 => κ') (fun _ => kj) forced
  exact co_checked_force_eval_l kp sep wf O g bg (co_large_uniform_m φ) close (fun _ : Fin 1 => κ) read b e ev

end YesMetaZFC.SetTheory.Pmax
