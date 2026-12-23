import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PureLos
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformFiniteSupport

/-! # 低级支持的有限性与界内性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x a b r V h H F q v B J : M.Domain}
variable {L Q U W G ρ τ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M} (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq

/-- 逐点的有限支持在目标里也有限。对界内性逐个检验成员，
因此此论证也适用于界是整个序数高度的情形。 -/
theoremₛ Eu_quot_d.finite_support_l (img : Eu_image_d ω X Y d L F J j ρ τ)
    (qw : Rd_entry_d q W J)
    (good : Ew_big_d ω d L F (fun e => ∀ V, Ew_value_d d L q e V →
      Finite_d I ω V ∧ M.MemberSubset V ρ)) : Finite_d I ω W ∧ M.MemberSubset W τ := by
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨φ,pr,cl,read⟩ := rk_finite_formula_l Z hw
  have wy := (uq.collapse.function.bound_l qw).2
  have node := (uq.raw.node _).mp (uq.collapse.function.bound_l qw).1
  constructor
  · refine (read uq.target uq.collapse.transitive (uq.level_l Z).2.1 W wy).mp
      ((uq.sat_l Z pr cl (ps := fun _ => q) (v := fun _ => W) (fun _ => qw)).mpr ?_)
    refine good.mono_l fun e fe hit v eval => ?_
    haveₛ⟨x,xx,_,eq⟩ := node.value_l k fe
    have vx : M.mem (v 0) X := eq _ (eval 0) ▸ xx
    have same : (fun _ : Fin 1 => v 0) = v := by rowₛ
    exact same ▸ (read uq.source.model (ja_value_trans_l K lx) uq.source.amenable.1 _
      vx).mpr (hit _ (eval 0)).1
  intro a aw
  haveₛ⟨r,_,ra⟩ := uq.collapse.onto _ (uq.collapse.transitive _ wy _ aw)
  have sep := uq.source.separates_l Z uq.measures oa lx old
  have mem := ((uq.raw.member_l Z hw uq.measures sep uq.collapse ra qw).trans (ew_cmp_iff_l false)).mp aw
  refine (img.read _ _ ra).mpr ((mem.and_l Z uq.measures hw good).mono_l fun e fe h i ri => ?_)
  haveₛ⟨V,_,qv,_⟩ := node.value_l k fe
  exact (h.2 V qv).2 i (h.1 _ _ ri qv)

end YesMetaZFC.SetTheory.LargeCardinal
