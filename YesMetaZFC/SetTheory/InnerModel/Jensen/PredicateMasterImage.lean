import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureRecoding
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 主码条目沿带谓词 Σ₁ 初等图的双向搬运

同一个层内存在式判定任一条目。若在目标中已有准确整表，
只需对原像中的各条目逐一反射，便得到原层的准确整表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {z' T' : M.Domain}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (sx : Spred_d I c X C R) (sy : Spred_d I e Y E S) (cx : Ra_closed_d C X) (cy : Ra_closed_d E Y)
    (emb : Spred_s1map_d I c R e S j sx.1 sy.1)
include hw oa lx ob ly sx sy cx cy emb

theoremₛ Spred_s1map_d.mc_row_l (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (zz : Rd_entry_d z z' j) :
    Ra_mc_row_d k ω c X a p z ↔ Ra_mc_row_d k ω e Y a' p' z' := by
  obtain ⟨φ,pr,hc,read⟩ := ra_mc_formula_l Z hw
  let η := envₛ[(smdl_structure_l I (R := R) sx.1.2.1) | z, a, p]
  let ξ := envₛ[(smdl_structure_l I (R := S) sy.1.2.1) | z', a', p']
  have pair : ∀ i, Rd_entry_d (η.bound i).val (ξ.bound i).val j := by rowₛ
  exact (read oa lx sx cx η).symm.trans ((emb.source φ hc pr η ξ pair).trans (read ob ly sy cy ξ))

theoremₛ Spred_s1map_d.mc_preimage_l (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (tt : Rd_entry_d T T' j) (tab : Ra_mc_d k ω e Y a' p' T') : Ra_mc_d k ω c X a p T := by
  have tr := ja_value_trans_l K lx
  have ax := emb.inject.1.input_mem_of_pairMember aa
  have tx := emb.inject.1.input_mem_of_pairMember tt
  have read z (zx : M.mem z X) : M.mem z T ↔ Ra_mc_row_d k ω c X a p z := by
    obtain_dep ⟨v,_,zv⟩ := emb.inject.1.2.2 z zx
    exact ((emb.s0_l I).mem_l k sx sy zv tt).trans ((tab v).trans
      (emb.mc_row_l Z hw oa lx ob ly sx sy cx cy aa pp zv).symm)
  obtain_dep ⟨Q,mc⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := p) hw
  obtain_dep ⟨i,zero,_⟩ := hw.1.1
  have base : Rth_table_d k ω c X a i a p Q := .inl ⟨zero,mc⟩
  have sub := base.bounded_l Z hw cx.1 (ja_nat_subset_l Z hw lx ax) (tr a ax)
  intro z
  exact ⟨fun h => (read z (tr T tx z h)).mp h,fun h => (read z (sub z ((mc z).mpr h))).mpr h⟩

end YesMetaZFC.SetTheory.InnerModel
