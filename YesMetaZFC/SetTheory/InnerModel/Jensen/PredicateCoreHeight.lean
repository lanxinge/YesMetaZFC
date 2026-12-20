import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 有界关系谓词下第一核的高度

把谓词支撑与缺失子集的域一同放进传递种子。逆坍塌固定整张关系，
故较矮的核会在原层中重建缺失子集。域可以恰好等于核的序数高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 谓词中的每个有序对都由两个固定的点组成。 -/
theoremₛ Ra_c1_d.mark_l {ω A α c C R T p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d I c C A R) (tr : M.TransitiveSet T) (rel : M.IsSetRelationOn I A T)
    (h : Ra_c1_d k ω A α C T p H B D j b) : D = A := by
  obtain_dep ⟨U,cl,inc,fix⟩ := h.fixed_rud_l Z hw oa hC hs tr
  have point x (hx : M.mem x A) : Rd_entry_d x x j := by
    obtain_dep ⟨y,z,pair⟩ := rel.1 x hx
    have ⟨yt,zt⟩ := rel.2 y z ⟨x,pair,hx⟩
    exact fix x (cl .opair y z y (inc y yt) (inc z zt) (inc y yt) x (rd_opair_value_l Z.1 pair))
  obtain_dep ⟨F,_,inv,read⟩ := h.collapse
  apply Z.1.eq_of_same_members
  intro y
  refine (read y).trans ⟨?_,fun hy => ⟨y,hy,(inv y y).mp (point y hy)⟩⟩
  rintro ⟨x,hx,xy⟩
  exact (h.range.1.2 y x x ((inv x y).mpr xy) (point x hx)).symm ▸ hx

/-- 缺失的单个 Σ₁ 截面就足以阻止坍塌到真初段。不要求它先被认作最小投影。 -/
theoremₛ Ra_c1_d.height_of_missing_l {ω A α c C R T p H B D j b ρ W a n F r i e s}
    (hw oa hC hs tr rel) (nat : M.MemberSubset ω T) (oρ : M.IsOrdinal ρ)
    (low : M.MemberSubset ρ T) (h : Ra_c1_d k ω A α C T p H B D j b)
    (no : ¬ M.mem W C) (ha : Ss1_formula_d I ω a n F r) (iw : M.mem i ω)
    (ew : M.mem e ω) (fn : M.IsSetFunctionFromTo I s e ρ)
    (spec : ∀ x, M.mem x W ↔ M.mem x ρ ∧ Ssk_wit_d I ω c C p a i s x) :
    b = α ∧ B = C ∧ D = A := by
  have de := h.mark_l Z hw oa hC hs tr rel
  subst D
  have ⟨ob,lev,ba⟩ := h.level
  rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | lt
  · exact ⟨eq,ja_value_unique_l K (eq ▸ lev) hC,rfl⟩
  · exfalso
    have bc := ja_value_mem_l K lt lev hC
    have rb : M.MemberSubset ρ B := fun x hx =>
      h.range.1.1.input_mem_of_pairMember (h.fixed x (low x hx))
    have rc : M.mem ρ C := by
      by_cases rin : M.mem ρ B
      · exact ja_value_trans_l K hC B bc ρ rin
      obtain_dep ⟨δ,dc,read⟩ := ja_ordinal_part_l Z oa hC bc
      have eq : δ = ρ := Z.1.eq_of_same_members δ ρ fun x =>
        (read x).trans ⟨fun ⟨xb,ox⟩ => by
          rcases KP.ordinal_trichotomy_l k ox oρ with e | lt | gt
          · exact (rin (e ▸ xb)).elim
          · exact lt
          · exact (rin (ja_value_trans_l K lev x xb ρ gt)).elim,
          fun xr => ⟨rb x xr,oρ.mem xr⟩⟩
      exact eq ▸ dc
    obtain_dep ⟨u,d,S,pred,up,back⟩ := h.truth_l Z hw oa hC hs tr nat
    have ac := (ja_value_closed_l K oa hC).2 B bc A
      ⟨fun x hx => ⟨pred.2.1 x hx,hx⟩,fun _ _ hx => hx⟩
    have sc := ja_rel_mem_l Z oa hC bc ac pred
    have defW : Ra_def_subset_d I ω d B ρ W :=
      ⟨a,n,F,r,e,s,u,i,ha.1,ew,fn.mono_target_l I rb,
        h.range.1.1.input_mem_of_pairMember up,iw,fun x =>
          (spec x).trans (and_congr_right fun xr =>
            (back (low x xr) ha iw ew (fn.mono_target_l I low)).symm)⟩
    exact no (defW.mem_l Z hw oa hC bc sc rc rb pred.1)
  · exact (KP.mem_irrefl_d k α (ba α lt)).elim

theoremₛ Ra_c1_d.p1_height_l {ω A α c C R T p H B D j b ρ}
    (hw oa hC hs tr rel low) (hp : Ra_p1_d k ω c C ρ p)
    (h : Ra_c1_d k ω A α C T p H B D j b) :
    b = α ∧ B = C ∧ D = A := by
  have nat : M.MemberSubset ω T := fun x hx => low x (ja_pr1_omega_l Z hw oa hC hp.1 x hx)
  obtain_dep ⟨_,_,W,no,_,a,n,F,r,i,iw,e,ew,he,ha,spec⟩ := hp.2.1
  have emp := Structure.IsSequenceOfLength.empty I he
  have fn : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1,emp.2.2,fun x hx => (he x hx).elim⟩
  exact h.height_of_missing_l Z hw oa hC hs tr rel nat hp.1.1 low no ha iw ew fn spec

end YesMetaZFC.SetTheory.InnerModel
