import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSpan
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeQuery

/-! # 高次生成关系的对角论证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i y A n z D p v α E B Q U G σ κ θ K : M.Domain}


variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 若单值生成全层的低域可在本层内单射到 κ，
相应次数在 κ 上必缺表。每个名字只需对它实际指定的那个值单值。 -/
theoremₛ Ru_span_d.missing_l (sx : M.MemberSubset σ X) (next : Rth_next_d k ω c X θ D σ G)
    (ok : M.IsOrdinal κ) (kx : M.MemberSubset κ X) (ux : M.mem U X)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f U κ)
    (span : Ru_span_d hs (.step θ n D σ) U) : ¬ Rth_full_d X G κ := by
  intro full
  have tr := ja_value_trans_l K lx
  obtain ⟨Φ,test,all⟩ := span
  let rel := fun i => ∃ y, M.mem y X ∧ ∃ p, M.mem p X ∧
    (Rd_entry_d p i f ∧ ¬ M.mem p y) ∧ Φ p y
  have tag : Rs_def_d hs (n := 3) (fun v => Rd_entry_d (v 0) (v 2) f ∧ ¬ M.mem (v 0) (v 1)) :=
    rs_delta_l Z hs tr envₛ[f] (by rowₛ)
      (set! (p y i f) ⟪⌜rd_entry0_m⌝ₚ(p,i,f) ∧ p ∉ y⟫)
      (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (rd_entry0_sat_l Z.1 ..) Iff.rfl))
  have ask : Rg_def_d hs D σ (n := 1) (fun v => rel (v 0)) :=
    (tag.guard_l (Rg_def_d.reindex_l test Fin.castSucc)).exists_l.exists_l
  haveₛ⟨E,ex,read⟩ := ask.section_l Z hw oa lx hs cl sx next ok kx full (Φ := rel)
  obtainₛ Q,cut := ⟪p ∈ U | ∃ i ∈ E, rd_entry0_sat_l(p,i,f)⟫
  have qx := ja_preimage_mem_l Z oa lx fx ex fun p => (cut p).trans
    (and_iff_right_of_imp fun ⟨_,_,pi⟩ => inj.1.input_mem_of_pairMember pi)
  haveₛ⟨p,pu,one⟩ := all _ qx
  have no : ¬ M.mem p Q := by
    intro pq
    haveₛ⟨_,i,ie,pi⟩ := (cut p).mp pq
    haveₛ⟨_,y,yx,z,_,⟨zi,out⟩,hit⟩ := (read i).mp ie
    obtain rfl := inj.2 p z i pi zi
    exact out (((one _ yx).mp hit).symm ▸ pq)
  haveₛ⟨i,ik,pi⟩ := inj.1.2.2 _ pu
  exact no ((cut p).mpr ⟨pu,i,(read i).mpr ⟨ik,Q,qx,p,tr _ ux _ pu,⟨pi,no⟩,(one _ qx).mpr rfl⟩,pi⟩)

end YesMetaZFC.SetTheory.InnerModel
