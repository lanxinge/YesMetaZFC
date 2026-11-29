import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMAForce
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationCheckedCollapse

/-! # 同一个弱地面泛型扩张中的 MA -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 将原 Hχ 对具体准备的 MA 力迫沿原回嵌反射，在恢复档案的那个滤子下解释。 -/
theorem co_preparation_ma_collapse_l {ω η χ K H c d S R f : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (src : Smem_d I c K R) (dst : Smem_d I d H S) (map : Smap_d I ω c d K H f)
    {Q T p : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    {Q' T' p' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (v : Fin 2 → (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (w : Fin 2 → (smdl_structure_l I (R := S) dst.1.2.1).Domain)
    (qw : Rd_entry_d Q.val Q'.val f) (tw : Rd_entry_d T.val T'.val f) (pw : Rd_entry_d p.val p'.val f)
    (args : ∀ i, Rd_entry_d (v i).val (w i).val f) (ww : (w 0).val = ω)
    (O' : Cond_order_d M Q'.val T'.val Q'.val) (data : Co_levy_ma_order_d I ω (w 1).val η Q'.val T'.val)
    (pQ : M.mem p'.val Q'.val) (pz : p'.val ≠ Q'.val)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := R) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) Q T Q)
    {U : (smdl_structure_l I (R := R) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := R) src.1.2.1) Q T Q U) (pg : U p) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    let E := ext_structure_l (il_weak_names_l kp wf Q) U
    ∀ e : L.Domain → E.Domain, (∀ x, (e x).val = ground_map_l L wf x) →
      Formula.satisfies (⟨e ∘ v,fun _ => e (v 0)⟩ : Env E 2) co_prepared_ma_m := by
  have kV := mh_h_kp_l CM hw reg.isLimitOrdinal wχ hH dst
  have force := co_preparation_ma_force_l CM reg hH dst (Q := Q') (R := T') (b := p')
    w (ww.symm ▸ hw) (ww.symm ▸ wχ) O' (ww.symm ▸ data) pQ pz
  have read := co_checked_force_collapse_l Z hw src dst map kp.1 kV.1 qw tw qw pw
    co_prepared_ma_m co_prepared_ma_closed_l v w args force
  exact co_checked_force_eval_l kp sep wf O g pg co_prepared_ma_m co_prepared_ma_closed_l v read (v 0)

end YesMetaZFC.SetTheory.Pmax
