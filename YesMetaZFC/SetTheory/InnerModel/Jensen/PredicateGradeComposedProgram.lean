import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeConjunction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSpan

/-! # 以低名和支撑组合求值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i x y a r A n z t D F u v w α B s σ : M.Domain}
variable {θ K : M.Domain}

section
variable {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)

/-- 给定程序 a、槽 i、赋值 s，在实参 t 上核验图中的值 y。 -/
def Rg_program_d (D σ t y a i s : M.Domain) : Prop :=
  ∃ z, M.mem z X ∧ KPair_d M z t y ∧ ∃ v, Rg_input_d X D σ v ∧ Rs_run_d hs z v a i s

/-- 码 w 含一个常参数的低名、一个程序、一个槽号和一个支撑值。
先恢复赋值，再运行图的判定程序。 -/
def Rg_apply_d (D σ : M.Domain) (Φ : M.Domain → M.Domain → Prop) (w y : M.Domain) : Prop :=
  ∃ u, M.mem u X ∧ ∃ a, M.mem a X ∧ ∃ i, M.mem i X ∧ ∃ t, M.mem t X ∧ ∃ s, M.mem s X ∧
    Se_quad_d w u a i t ∧ Φ u s ∧ Rg_program_d hs D σ t y a i s
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

omit hw oa lx cl in
theoremₛ rg_program_l (tr : M.TransitiveSet X) :
    Rg_def_d hs D σ (n := 5) (fun v => Rg_program_d hs D σ (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have pair : Rs_def_d hs (n := 6) (fun v => KPair_d M (v 0) (v 1) (v 2)) :=
    rs_delta_l Z hs tr envₛ[x] (by rowₛ) (set! (z t y _ _ _ _) ⟪⌜kpair0_m⌝ₚ(z,t,y)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  let arg : Fin 5 → Fin 7 := fun i => [1,0,4,5,6].get i
  have run := (rs_sat_def_l hs pr_swt_sigma1_l pr_swt_closed_l).reindex_l arg
  have ask : Rg_def_d hs D σ (n := 6) (fun v => ∃ w, Rg_input_d X D σ w ∧
      Rs_run_d hs (v 0) w (v 3) (v 4) (v 5)) := by
    refine ⟨_,run,fun v _ => exists_congr fun w => and_congr_right fun _ => ?_⟩
    unfold Rs_run_d
    apply iff_of_eq
    apply congrArg (Rs_sat_d hs pr_swt_m)
    rowₛ
  exact (pair.guard_l ask).exists_l

/-- 代表图有一个实际的程序，图的附加参数集中在 s 中。 -/
theoremₛ Rg_set_d.program_l (sx : M.MemberSubset σ X) (graph : Rg_set_d k ω c X D σ f) :
    ∃ a n F r i s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem s X ∧
      ∀ t y, M.mem t X → M.mem y X → (Rg_program_d hs D σ t y a i s ↔ Rd_entry_d t y f) := by
  haveₛ⟨a,n,F,r,i,iw,s,sX,code,read⟩ := graph
  refine ⟨a,n,F,r,i,s,code,iw,sX,fun t y tx yx => ?_⟩
  have run {z v} (zx : M.mem z X) (input : Rg_input_d X D σ v) :=
    rs_run_iff_l Z hs hw oa lx cl zx (input.mem_l Z cl.1 sx) code iw sX
  constructor
  · rintro ⟨z,zx,tag,v,input,ok⟩
    exact ⟨z,tag,(read _).mpr ⟨zx,v,input,(run zx input).mp ok⟩⟩
  rintro ⟨z,tag,zf⟩
  haveₛ⟨zx,v,input,yes⟩ := (read _).mp zf
  exact ⟨z,zx,tag,v,input,(run zx input).mpr yes⟩

theoremₛ rg_apply_l (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    {Φ : M.Domain → M.Domain → Prop} (name : Rg_def_d hs D σ (n := 2) (fun v => Φ (v 0) (v 1))) :
    Rg_def_d hs D σ (n := 2) (fun v => Rg_apply_d hs D σ Φ (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have tag : Rs_def_d hs (n := 7) (fun v => Se_quad_d (v 5) (v 4) (v 3) (v 2) (v 1)) :=
    rs_delta_l Z hs tr envₛ[x] (by rowₛ) (set! (_ t i a u w _ _) ⟪⌜se_quad_m⌝ₚ(w,u,a,i,t)⟫)
      (se_quad_delta_l ..) (by closedₛ) (fun _ => se_quad_sat_l Z.1 ..)
  let arg : Fin 5 → Fin 7 := fun i => [1,6,3,2,0].get i
  have gen := name.reindex_l (Fin.cases (4 : Fin 7) fun _ => 0)
  have run := (rg_program_l Z (D := D) (σ := σ) hs tr).reindex_l arg
  have full := tag.guard_l (gen.and_l Z hw oa lx ht hs cl layer run)
  exact full.exists_l.exists_l.exists_l.exists_l.exists_l

end YesMetaZFC.SetTheory.InnerModel
