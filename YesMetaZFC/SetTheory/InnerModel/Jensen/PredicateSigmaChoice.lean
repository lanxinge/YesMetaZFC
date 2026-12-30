import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSelection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaValues

/-! # 一级关系的部分单值选择
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x y a b r A n z t h F v α β B L s : M.Domain}
variable {K : M.Domain}

/-- 在有解的各个实参上给出唯一的成功值。 -/
def Rdf_select_d {n : Nat} (X : M.Domain) (Φ Ψ : (Fin (n+1) → M.Domain) → Prop) : Prop :=
  ∀ v, (∀ i, M.mem (v i) X) → (∃ y, M.mem y X ∧ Φ (Fin.cases y v)) →
    ∃ y, M.mem y X ∧ Φ (Fin.cases y v) ∧
      ∀ z, M.mem z X → (Ψ (Fin.cases z v) ↔ z = y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
include old

/-- 先对任意一个实参选极小见证包。不预先要求可解实参构成源内集合。 -/
theoremₛ Rs_def_d.single_l {Φ : M.Domain → M.Domain → Prop}
    (test : Rs_def_d hs (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ Ψ : M.Domain → M.Domain → Prop, Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)) ∧
      ∀ x, M.mem x X → (∃ y, M.mem y X ∧ Φ y x) → ∃ y, M.mem y X ∧ Φ y x ∧
        ∀ z, M.mem z X → (Ψ z x ↔ z = y) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨a,n,F,r,i,s,ha,iw,sx,eval⟩ := Rs_def_d.binary_program_l Z hs hw tr cl.1 test
  have ax := ja_sformula_mem_l Z hw oa lx sx ha.1
  have ix := ja_nat_subset_l Z hw lx sx i iw
  haveₛ⟨β,L,ob,order⟩ := ja_order_rep_l Z oa lx
  have wo := (ra_order_coherence_l K ob order).2.1
  refine ⟨fun z x => Ra_sw_val_d k B X L x a i s z,?_,?_⟩
  · have select := ((rs_rules_l hs).skolem_l Z hs oa lx ob order cl old).reindex_l
      (fun j => ([3,4,0,1,2] : List (Fin 5)).get j)
    have guard' : Rs_def_d hs (n := 5) (fun v => v 0 = a ∧ v 1 = i ∧ v 2 = s) := by
      refine rs_delta_l Z hs (n := 5) tr envₛ[a,i,s] (by rowₛ)
        (set! (b j t _ _ a i s) ⟪b = a ∧ j = i ∧ t = s⟫)
        (.conj (.atom ..) (.conj (.atom ..) (.atom ..))) (by closedₛ) ?_
      intro v
      simp only [Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    refine (guard'.and_l select).exists_l.exists_l.exists_l.congr_l fun v _ => ?_
    change (∃ t, M.mem t X ∧ ∃ j, M.mem j X ∧ ∃ b, M.mem b X ∧
      (b = a ∧ j = i ∧ t = s) ∧ Ra_sw_val_d k B X L (v 1) b j t (v 0)) ↔ _
    exact ⟨fun ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl⟩,ok⟩ => ok,
      fun ok => ⟨s,sx,i,ix,a,ax,⟨rfl,rfl,rfl⟩,ok⟩⟩
  rintro x xx ⟨v,vx,yes⟩
  have pick := Ra_sw_val_d.realizes_l Z hw oa lx hs cl wo ha ax xx iw (s := s)
  haveₛ⟨y,hit⟩ := pick.2 ⟨⟨v,vx⟩,(eval _ _ xx vx).mpr yes⟩
  exact ⟨y.val,y.property,(eval _ _ xx y.property).mp (pick.1 y hit),
    fun z _ => ⟨fun h => h.unique_l hit wo,fun eq => eq.symm ▸ hit⟩⟩

end YesMetaZFC.SetTheory.InnerModel
