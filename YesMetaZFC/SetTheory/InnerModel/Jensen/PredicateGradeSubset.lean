import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeQuery

/-! # 高次可定义子集的内部码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j f i a b r A n z t D F v w α E B s σ : M.Domain}
variable {K : M.Domain}

variable (l : M.Models KP) in
/-- 允许任意一份合法低理论作证的内部可定义子集。 -/
set_predicate Rg_set_d / rg_set_m (ω c X D σ E) in M using (kp_pair_l l),l.1 :=
  ⟪∃ a n F r, ∃ j ∈ ω, ∃ s ∈ X, Ss1_formula_d(ω,a,n,F,r) ∧
    ∀ z, z ∈ E ↔ z ∈ X ∧ ∃ w, Rg_input_d(X,D,σ,w) ∧ Ssk_wit_d(ω,c,X,w,a,j,s,z)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (sub : M.MemberSubset σ X)
include sub

omit oa lx cl in
theoremₛ Rg_def_d.set_l (tr : M.TransitiveSet X) (cx : Rd_closed_d X)
    {Φ : M.Domain → Prop} (test : Rg_def_d hs D σ (n := 1) (fun v => Φ (v 0))) :
    ∃ E, Rg_set_d k ω c X D σ E ∧ ∀ z, M.mem z E ↔ M.mem z X ∧ Φ z := by
  haveₛ⟨a,n,F,r,j,s,code,jw,sx,read⟩ := test.program_l Z hw hs tr cx sub (Φ := Φ)
  obtainₛ E,law := ⟪z ∈ X | ∃ w, Rg_input_d(X,D,σ,w) ∧ Ssk_wit_d(ω,c,X,w,a,j,s,z)⟫ using I
  exact ⟨E,⟨a,n,F,r,j,jw,s,sx,code,law⟩,fun z =>
    (law z).trans (and_congr_right fun zx => (read z zx).symm)⟩

omit oa lx cl in
theoremₛ Rg_def_d.code_l (tr : M.TransitiveSet X) (cx : Rd_closed_d X)
    (test : Rg_def_d hs D σ (n := 1) (fun v => M.mem (v 0) E))
    (ex : M.MemberSubset E X) : Rg_set_d k ω c X D σ E := by
  haveₛ⟨a,n,F,r,j,s,code,jw,sx,read⟩ := test.program_l Z hw hs tr cx sub (Φ := fun z => M.mem z E)
  exact ⟨a,n,F,r,j,jw,s,sx,code,fun z =>
    (and_iff_right_of_imp (ex z)).symm.trans (and_congr_right (read z))⟩

/-- 反向把内部程序还原成同一批低输入上的外部关系。程序本身可以有
结构内部的任意有限长度。 -/
theoremₛ Rg_set_d.form_l (def' : Rg_set_d k ω c X D σ E) :
    Rg_def_d hs D σ (n := 1) (fun v => M.mem (v 0) E) := by
  obtain ⟨a,n,F,r,j,jw,s,sx,code,read⟩ := def'
  have tr := ja_value_trans_l K lx
  have ax := ja_sformula_mem_l Z hw oa lx sx code.1
  have jx := ja_nat_subset_l Z hw lx sx _ jw
  have fixed : Rs_def_d hs (n := 5) (fun v => v 0 = a ∧ v 1 = j ∧ v 2 = s) := by
    refine rs_delta_l Z hs (n := 5) tr envₛ[a,j,s] (by rowₛ)
      (set! (b i t _ _ a j s) ⟪b = a ∧ i = j ∧ t = s⟫)
      (.conj (.atom ..) (.conj (.atom ..) (.atom ..))) (by closedₛ) ?_
    intro v
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  let f : Fin 5 → Fin 5 := fun i => [4,3,0,1,2].get i
  have run := (rs_sat_def_l hs pr_swt_sigma1_l pr_swt_closed_l).reindex_l f
  refine ⟨_,(fixed.and_l run).exists_l.exists_l.exists_l,fun v inside =>
    ((read _).trans (and_iff_right (inside 0))).trans (exists_congr fun w => and_congr_right fun ok => ?_)⟩
  have wx := ok.mem_l Z cl.1 sub
  have eval := rs_run_iff_l Z hs hw oa lx cl (inside 0) wx code jw sx
  have eq : (fun i => (Fin.cases a (Fin.cases j (Fin.cases s (Fin.cases w v))) :
      Fin 5 → M.Domain) (f i)) = (fun i : Fin 5 => [v 0,w,a,j,s].get i) := by rowₛ
  constructor
  · intro hit
    refine ⟨s,sx,j,jx,a,ax,⟨rfl,rfl,rfl⟩,?_⟩
    rw [eq]
    exact eval.mpr hit
  rintro ⟨t,_,i,_,b,_,⟨ha,hj,hs'⟩,hit⟩
  change b = a at ha
  change i = j at hj
  change t = s at hs'
  subst b i t
  rw [eq] at hit
  exact eval.mp hit

end YesMetaZFC.SetTheory.InnerModel
