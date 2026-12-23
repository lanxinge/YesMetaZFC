import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeGraph
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeConjunction

/-! # 单表查询在可编号低域上的回拉
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f i A n z h H D v α β E B Q T G σ θ : M.Domain}
variable {K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 把给定低域的元素编号到 d 上。判断这些编号时只需一次单表查询，
因此只要求下一行在 d 上有全部参数的理论表。 -/
theoremₛ Rg_def_d.pullback_l (sx : M.MemberSubset σ X)
    (next : Rth_next_d k ω c X θ D σ G) (full : Rth_full_d X G d)
    (od : M.IsOrdinal d) (ob : M.IsOrdinal β) (lh : Ja_value_d C β H)
    (dh : M.mem d H) (hx : M.MemberSubset H X)
    (old : ∀ E, M.mem E X → M.MemberSubset E d → M.mem E H)
    (th : M.mem T H) (fh : M.mem f H) (inj : M.IsSetInjectionFromTo I f T d)
    {Φ : M.Domain → Prop} (test : Rg_def_d hs D σ (n := 1) (fun v => Φ (v 0))) :
    ∃ Q, M.mem Q H ∧ ∀ z, M.mem z Q ↔ M.mem z T ∧ Φ z := by
  have tr := ja_value_trans_l K lx
  have rel : Rs_def_d hs (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f) :=
    rs_delta_l Z hs (n := 2) tr envₛ[f] (by rowₛ [hx _ fh])
      (set! (z i f) ⟪⌜rd_entry0_m⌝ₚ(z,i,f)⟫) (rd_entry0_delta_l ..) (by closedₛ)
      (fun _ => rd_entry0_sat_l Z.1 ..)
  let Ψ := fun i => ∃ z, M.mem z X ∧ Rd_entry_d z i f ∧ Φ z
  have ask : Rg_def_d hs D σ (n := 1) (fun v => Ψ (v 0)) :=
    (rel.guard_l (test.reindex_l fun _ => (0 : Fin 2))).exists_l
  haveₛ⟨E,ex,read⟩ := ask.section_l Z hw oa lx hs cl sx next od (tr _ (hx _ dh)) full (Φ := Ψ)
  have eh := old _ ex (fun _ h => ((read _).mp h).1)
  obtainₛ Q,eq := ⟪z ∈ T | ∃ i ∈ E, rd_entry0_sat_l(z,i,f)⟫
  have qh := ja_preimage_mem_l Z ob lh fh eh (D := Q) (fun z =>
    (eq _).trans (and_iff_right_of_imp fun ⟨_,_,zi⟩ => inj.1.input_mem_of_pairMember zi))
  refine ⟨Q,qh,fun z => (eq z).trans (and_congr_right fun zt => ?_)⟩
  constructor
  · rintro ⟨i,ie,zi⟩
    haveₛ⟨_,v,_,vi,h⟩ := (read i).mp ie
    exact inj.2 _ _ _ vi zi ▸ h
  intro h
  haveₛ⟨i,id',zi⟩ := inj.1.2.2 _ zt
  exact ⟨i,(read i).mpr ⟨id',z,tr _ (hx _ th) _ zt,zi,h⟩,zi⟩

end YesMetaZFC.SetTheory.InnerModel
