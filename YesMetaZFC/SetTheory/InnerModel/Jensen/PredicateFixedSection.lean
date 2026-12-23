import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedIndexed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformSection

/-! # 固定参数语言内的编号截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S f y A V n t h D q p v w α B Q σ κ : M.Domain}
variable {θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) (px : M.mem p X)
include Z hw oa lx hs cl px
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 以固定参数读出低级截面的整张答表。κ 须容纳自然数，
因此固定列的程序和它携带的有限自然数实参都能复用。 -/
theoremₛ Rk_prev_d.fixed_slice_l (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D σ) {Φ : M.Domain → M.Domain → Prop}
    (test : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1))) :
    Rz_gate_d hs ω p D σ (n := 5) (fun v =>
      M.MemberSubset ω (v 4) ∧ Rk_slice_d σ Φ (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have tr := ja_value_trans_l K lx
  have nat := tr _ wx
  have rules := rz_closed_l Z hw oa lx hs p
  haveₛ⟨t,tx,name,read⟩ := prior.fixed_indexed_l Z hw oa lx hs cl px (Φ := Φ) test
  have mat : Rz_form_d hs ω p (l := 12) (fun v =>
      M.MemberSubset (v 0) (v 11) ∧ Rk_copy_d (v 2) (v 1)
        (v 6) (v 3) (v 4) (v 5) (v 7) (v 8) (v 9) (v 10) (v 11)) :=
    rz_delta_l Z hw hs tr nat (set! (ω t p Q q h w S V y f κ)
      ⟪ω ⊆ κ ∧ ⌜rk_copy_m⌝ₚ(p,t,w,Q,q,h,S,V,y,f,κ)⟫)
      (.conj (.atom ..) (rk_copy_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_subset_iff ..)
        (rk_copy_sat_l k ..)))
  have col := rules.fix_l tx name (rules.fix_l wx (rz_omega_l Z hw hs tr nat p) mat)
  have copy := rules.fix_l px (rz_self_l Z hw hs tr nat p) col
  exact ⟨_,copy.exists_l.exists_l.exists_l,fun v inside => read.slice_l Z tr cl.1 lev px v inside⟩

end YesMetaZFC.SetTheory.InnerModel
