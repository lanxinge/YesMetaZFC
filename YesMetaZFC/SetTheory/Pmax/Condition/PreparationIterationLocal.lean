import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargePower
import YesMetaZFC.SetTheory.Pmax.Iteration.LocalTheory
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 迫后大壳的局部下降秩与任意坏窗口覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 大遗传片段中的覆盖同时适用于任意临界点、窗口序数和理想参数。 -/
theorem il_window_covers_large_l (CM : M.Models ZFC) {ω θ H c S : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) θ)
    (layer : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) θ H)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c H S) :
    Il_window_covers_d (mh_h_kp_l CM hw lim wθ layer src) := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := smdl_structure_l I (R := S) src.1.2.1
  let kp := mh_h_kp_l CM hw lim wθ layer src
  have tr := ZF.h_transitive_l I Z layer
  have wH := ZF.h_ordinal_l I Z lim layer wθ
  let nH : Nonempty {x // M.mem x H} := ⟨⟨ω,wH⟩⟩
  intro w κ η J ow oκ oη
  have ord (a : L.Domain) (oa : L.IsOrdinal a) : M.IsOrdinal a.val := by
    let ρ : Env (rt_model_l H nH) 1 := ⟨fun _ => a,fun _ => a⟩
    let σ : Env L 1 := ⟨ρ.bound,ρ.free⟩
    exact (rt_ordinal_iff_l tr nH (ZF.modelsKP Z) a).mp
      ((Formula.satisfies_isOrdinal_iff ρ .newest).mp
        ((smem_formula_l I src nH _ ρ).mpr ((Formula.satisfies_isOrdinal_iff σ .newest).mpr oa)))
  let ρ : Env (rt_model_l H nH) 1 := ⟨fun _ => w,fun _ => w⟩
  let σ : Env L 1 := ⟨ρ.bound,ρ.free⟩
  have ow' := (Formula.satisfies_isOmega_iff ρ .newest).mp
    ((smem_formula_l I src nH _ ρ).mpr ((Formula.satisfies_isOmega_iff σ .newest).mpr ow))
  have o' := (Formula.satisfies_isOrdinal_iff ρ .newest).mp
    ((smem_formula_l I src nH _ ρ).mpr ((Formula.satisfies_isOrdinal_iff σ .newest).mpr (ow.isOrdinal kp)))
  have eq : w = (⟨ω,wH⟩ : L.Domain) := Subtype.ext (rt_omega_eq_l tr nH (ZF.modelsKP Z) hw w o' ow')
  obtain_dep ⟨χ,D,P,cov⟩ := il_window_cover_large_l CM hw lim wθ strong layer src κ.property η.property J.property
    (ord κ oκ) (ord η oη) kp
  exact ⟨χ,D,P,eq.symm ▸ cov⟩

private theorem co_iteration_local_valid_l : Co_large_sentence_d.{u} il_local_s := by
  intro F CF ω θ H hw wθ lim strong layer nH
  let Z := ZFC.models_zf_l CF
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨c,S,model,rel⟩ := smdl_membership_l I Z (nH.elim fun a => ⟨a.val,a.property⟩)
  let src : Smem_d I c H S := ⟨model,rel⟩
  let kp := mh_h_kp_l CF hw lim wθ layer src
  have rank := il_h_local_rank_l Z hw lim strong.1 wθ layer src kp
  have covers := il_window_covers_large_l CF hw lim wθ strong layer src
  refine (Structure.satisfiesSentence_iff _ il_local_s).mpr fun f => ?_
  let ρ : Env (rt_model_l H nH) 0 := ⟨Fin.elim0,f⟩
  let σ : Env (smdl_structure_l I (R := S) model.2.1) 0 := ⟨ρ.bound,ρ.free⟩
  exact (smem_formula_l I src nH il_local_s.formula ρ).mpr
    ((Formula.satisfies_conj_iff σ ..).mpr ⟨(il_local_rank_sat_l kp σ).mpr rank,(Formula.satisfies_conj_iff σ ..).mpr
      ⟨(il_window_covers_sat_l kp σ).mpr covers,mh_h_enum_l CF hw lim wθ layer src σ⟩⟩)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意实际准备泛型下的大根直接具有局部下降秩及全称遗传覆盖，
    两者均沿原地面图取得同一条力迫句。 -/
theorem co_preparation_iteration_local_l {ω μ σ θ H c S N d T j : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ) (layer : H_d I θ H)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H j)
    {Q R z b : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    {Q' R' z' b' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (qj : Rd_entry_d Q.val Q'.val j) (rj : Rd_entry_d R.val R'.val j)
    (zj : Rd_entry_d z.val z'.val j) (bj : Rd_entry_d b.val b'.val j)
    (O' : Cond_order_d M Q'.val R'.val z'.val) (bQ : M.mem b'.val Q'.val) (bz : b'.val ≠ z'.val)
    (size : M.CardinalLessOrEqual I Q'.val μ)
    (kp : (smdl_structure_l I (R := T) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := T) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := T) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := T) src.1.2.1) Q R z)
    {G : (smdl_structure_l I (R := T) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := T) src.1.2.1) Q R z G) (bg : G b) :
    (ext_structure_l (il_weak_names_l kp wf Q) G).SatisfiesSentence il_local_s :=
  co_large_slice_sentence_collapse_l CM hw wσ μσ strong cf layer src dst map qj rj zj bj O' bQ bz size
    kp sep wf O g bg il_local_s co_iteration_local_valid_l

end YesMetaZFC.SetTheory.Pmax
