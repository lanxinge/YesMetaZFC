import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSupport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFullness

/-! # 由高位见证恢复标准参数的最小性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x b A n h D p α E B Q T U W ξ ρ θ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D ρ)
include Z hw oa lx ht hs wx lev

omit hs in
/-- 固定有限参数，只降低末界。 -/
theoremₛ Rp_data_d.restrict_l (data : Rp_data_d D ξ P h)
    (ob : M.IsOrdinal b) (low : M.MemberSubset b ξ) : Rp_data_d D b P h := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  haveₛ⟨p,U,key,hit⟩ := data
  have xt := ((lev.entry_l Z hw ot).mp hit).1
  have bt := KP.ordinal_mem_transitive_of_subset_l k ob (ot.mem xt) low ot.transitive xt
  haveₛ⟨E,_,line⟩ := lev.restrict_l Z hw oa lx ot wx ((ht _).mp bt).1 bt low hit
  exact ⟨p,E,key,line⟩

/-- 较小候选的整表从最大不同位的坚实性见证恢复。
先在该位的完整理论中插入低坐标，最后才限制查询范围。 -/
theoremₛ Rp_solid_d.earlier_l (fp : Finite_d I ω P) (sp : M.MemberSubset P θ)
    (solid : Rp_solid_d D P h) (fq : Finite_d I ω Q) (sq : M.MemberSubset Q θ) (ob : M.IsOrdinal b)
    (lt : ∃ i, M.mem i P ∧ ¬ M.mem i Q ∧ M.MemberSubset b i ∧ ∀ x, M.mem x Q → ¬ M.mem x P → M.mem x i) :
    Rp_data_d D b Q h := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  haveₛ⟨ξ,W,xp,bx,fin,sub,split⟩ := rp_split_l Z hw ot fp sp fq sq lt
  haveₛ⟨T,tail,data⟩ := solid ξ xp
  exact (data.finite_l Z hw oa lx ht hs wx lev fin sub (split T tail)).restrict_l Z hw oa lx ht wx lev ob bx

/-- 坚实且在投射处缺表的高参数就是标准参数。 -/
theoremₛ Rp_solid_d.standard_l (hp : Rp_param_d k ω θ ρ P) (solid : Rp_solid_d D P h)
    (rt : M.mem ρ θ) (miss : ¬ Rp_data_d D ρ P h) : Rp_std_d k ω θ D ρ P h :=
  ⟨hp,.inr ⟨rt,miss⟩,fun _ hq ⟨i,ip,iq,small⟩ =>
    solid.earlier_l Z hw oa lx ht hs wx lev hp.1 hp.2.1 hq.1 hq.2.1
      ((ht.nonempty_limit_l Z oa lx wx).1.mem rt) ⟨i,ip,iq,hp.2.2 _ ip,small⟩⟩

omit oa lx ht hs wx lev in
theoremₛ rp_full_height_l (empty : Num_d 0 P) :
    Rp_std_d k ω θ D θ P h := by
  exact ⟨⟨ZF.finite_empty_l I Z hw empty,fun i h => (empty i h).elim,fun i h => (empty i h).elim⟩,
    .inl ⟨rfl,empty⟩,fun _ _ ⟨i,h,_⟩ => (empty i h).elim⟩

end YesMetaZFC.SetTheory.InnerModel
