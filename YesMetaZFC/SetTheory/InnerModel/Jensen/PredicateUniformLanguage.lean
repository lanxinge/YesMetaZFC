import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection

/-! # 检验名字所需的两种语言
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d i A n z p v α η m B K : M.Domain}

/-- 关系类在换元、存在、合取下封闭，并包含不带集合常量的一级公式。
编号、重值和逐位核验只用到这些运算。 -/
structure Rdf_pure_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop) : Prop extends Rdf_closed_d X L where
  lift : ∀ {n} {Φ : (Fin n → M.Domain) → Prop}, Rp_form_d hs Φ → L Φ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    {g : Ru_kind M} (ready : Ru_ready_d k ω c X d g)
include Z hw oa lx hs cl ready

theoremₛ Ru_ready_d.pure_rules_l : Rdf_pure_d hs (fun {_} => Ru_def_d hs g) := by
  refine ⟨ready.rules_l Z hw oa lx hs cl,?_⟩
  rintro m Φ ⟨φ,pr,hc,read⟩
  refine ready.first_l Z hw oa lx hs ((rs_sat_def_l hs pr hc).congr_l fun v inside => ?_)
  haveₛ⟨z,zx⟩ := hs.1.2.1
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) m :=
    ⟨fun i => ⟨v i,inside i⟩,fun _ => ⟨z,zx⟩⟩
  exact (rs_sat_iff_l hs hc η).trans (read η)

theoremₛ Ru_ready_d.fixed_pure_l (p : M.Domain) :
    Rdf_pure_d hs (fun {_} => Rz_def_d hs ω p g) := by
  haveₛ⟨z,zx⟩ := hs.1.2.1
  exact ⟨ready.fixed_rules_l Z hw oa lx hs cl p,
    fun form => ready.fixed_first_l Z hw oa lx hs (form.fixed_l Z hw (ja_nat_subset_l Z hw lx zx))⟩

end YesMetaZFC.SetTheory.InnerModel
