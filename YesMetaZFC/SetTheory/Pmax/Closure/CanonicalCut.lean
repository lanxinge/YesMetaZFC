import YesMetaZFC.SetTheory.Pmax.Closure.CriticalInitial
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionOrder

/-! # Hartogs 高度以内的规范函数值域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 小序数的实际部分函数像经塌缩仍小，两个计数图都由同一个弱模型给出。 -/
theorem cl_slice_hartogs_l (K : M.Models KP) {ω κ i β p A R θ F : M.Domain}
    (ow : M.IsOrdinal ω) (ob : M.IsOrdinal β) (hk : M.IsHartogsNumber (kp_pair_l K) κ ω)
    (ik : M.mem i κ) (single : ∀ x y z, Rd_entry_d x y p → Rd_entry_d x z p → y = z)
    (s : Cl_slice0_d i β p A R θ F) : M.mem θ κ := by
  have ismall := (hk.2 i (hk.1.mem ik)).mp ik
  have small : M.CardinalLessOrEqual (kp_pair_l K) A ω := co_relation_image_bound_l K (R := p) ow ismall
    (fun y hy => (s.carrier_l.mp hy).2) (fun x y z _ _ _ xy xz => single x y z xy xz)
  have iso := s.2.2.2
  have tsmall := co_relation_image_bound_l K (R := F) ow small iso.onto
    (fun x y z _ _ _ xy xz => (fn0_function_l K iso.function).1.2 x y z xy xz)
  exact (hk.2 θ (cl_slice_ordinal_l K ob s)).mpr tsmall

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原满射所在的传递工作行计算 κ 值的规范函数，并给共同商提供完整截面。 -/
theorem cl_canonical_cut_row_l {c D R β p : M.Domain} (src : Smem_d I c D R) (tr : M.TransitiveSet D)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    {w k : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (ow : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal w)
    (hk : (smdl_structure_l I (R := R) src.1.2.1).IsHartogsNumber (kp_pair_l K) k w)
    (bD : M.mem β D) (pD : M.mem p D) (ob : M.IsOrdinal β) (fp : Fn0_d k.val β p)
    (onto : M.IsSetSurjectiveOnto I p k.val β) : ∃ g, Cl_canonical_cut_d Z D k.val β p g := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let b : L.Domain := ⟨β,bD⟩
  let p₀ : L.Domain := ⟨p,pD⟩
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) Z.1
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have o := (cl_inside_ordinal_l Z src tr K b).mpr ob
  obtain_dep ⟨g,gD,gf,read⟩ := cl_canonical_inside_l Z src tr K sep k.property bD pD ob
  have bound i θ (it : Rd_entry_d i θ g) : M.mem θ k.val := by
    obtain_dep ⟨ik,A,S,F,s⟩ := (read i θ).mp it
    let a : L.Domain := ⟨i,tr k.val k.property i ik⟩
    obtain_dep ⟨A',S',θ',F',s'⟩ := cl_slice_exists_l K sep (i := a) (p := p₀) o
    have u := cl_slice_hartogs_l K ow o hk ((mem a k).mpr ik)
      (fun x y z xy xz => ei ((fn0_function_l (ZF.modelsKP Z) fp).1.2 x.val y.val z.val
        ((entry x y p₀).mp xy) ((entry x z p₀).mp xz))) s'
    have eq := cl_slice_unique_l (ZF.modelsKP Z) (ZF.separates_l Z) s ((cl_slice_image_l Z src tr K).mp s')
    exact eq.symm ▸ (mem θ' k).mp u
  exact_pack ⟨g,ob,bD,pD,fp,onto,gD,gf.retarget_l bound,fun i θ h => ((read i θ).mp h).2⟩

/-- 实际 Pmax 条件中的满射直接产生用于共同超幂的 κ 值规范函数。 -/
theorem co_canonical_cut_l {ω Ω z q β p : M.Domain}
    (Q : Co_pmax_condition_d Z ω Ω z q) (bD : M.mem β Q.D) (pD : M.mem p Q.D)
    (ob : M.IsOrdinal β) (fp : Fn0_d Q.k.val β p) (onto : M.IsSetSurjectiveOnto I p Q.k.val β) :
    ∃ g, Cl_canonical_cut_d Z Q.D Q.k.val β p g :=
  cl_canonical_cut_row_l Z Q.src Q.transitive Q.kpD (Co_zf_core_d.separates_l Q.circle.core)
    (Q.omega.isOrdinal Q.kpD) Q.height bD pD ob fp onto

end YesMetaZFC.SetTheory.Pmax
