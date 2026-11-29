import YesMetaZFC.SetTheory.Pmax.Parameter.HCElementarity
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # 同一个迭代行的大小模型拥有相同的 HC -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 小行的实际迹和完整 HC 初等性使用同一个大迭代图及同一个小模型像。 -/
theorem kc_hc_small_stage_l {ω ν X a R Y e U l j D₀ D₁ A A₁ B C C' L J : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (dc : Dc_d I ω)
    (hν : M.IsHartogsNumber I ν ω) (wν : M.mem ω ν)
    (ba : Baire_d I ω B) (subA : M.MemberSubset A B)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y) (trD₁ : M.TransitiveSet D₁)
    (src : Smem_d I a X R) (dst : Smem_d I e Y U) (iterate : Smap_d I ω a e X Y j)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d)
    (rank : (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (closed : Kh_cover_closed_d X ω D₀) (dj : Rd_entry_d D₀ D₁ j)
    (cc : Rd_entry_d C C' j)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i k n, Kq_pair_d L J i k n ↔ M.mem i ω ∧ M.mem k ω ∧ Oc_pair_d I i k n)
    (realsX : ∀ x, M.mem x X → (M.mem x C ↔ Fn0_d ω ω x))
    (trace : ∀ x, M.mem x D₁ → (M.mem x A₁ ↔ M.mem x A))
    (charts : ∀ n (φ : Rt_form_m n), Nonempty (Kq_stage_template_d I ω A B Y l j φ))
    {n : Nat} (φ : Kh_form_m n) (v : Fin n → M.Domain) (hv : ∀ i, Kh_counted_in_d D₁ ω (v i)) :
    Kh_truth_d A₁ (Kh_counted_in_d D₁ ω) φ v ↔ Kh_truth_d A (Hmem_d I ν) φ v := by
  have counted x := kh_small_counted_l Z (x := x) hw trX trY src dst iterate wX dj closed
  have small : Kh_truth_d A₁ (Kh_counted_in_d D₁ ω) φ v ↔ Kh_truth_d A (Kh_counted_in_d Y ω) φ v :=
    kh_truth_restrict_l (fun x => (counted x).mp) (fun x hx => trace x (hx.mem_l trD₁))
      (fun _ _ _ ⟨x,hx,h⟩ => ⟨x,(counted x).mpr hx,h⟩) φ v hv
  have big := kc_hc_stage_l Z hw wf dc ba subA trX trY src dst iterate theory rank wX lX jX cc
    prod fn table realsX (fun _ _ => Iff.rfl) charts φ v (fun i => (counted (v i)).mp (hv i))
  have ambient : Kh_counted_d ω = Hmem_d I ν := funext fun x => propext (kc_cover_hmem_l Z (x := x) hν wν)
  exact small.trans (big.trans (Iff.of_eq (congrArg (fun P => Kh_truth_d A P φ v) ambient)))

end YesMetaZFC.SetTheory.Pmax
