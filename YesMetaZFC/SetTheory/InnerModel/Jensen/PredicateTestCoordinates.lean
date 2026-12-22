import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestPointwise

/-! # 同级项在二元输入上的坐标代入 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X B L c R n G H p q : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d B α X)
  (amen : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I L X) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)
include hw oa lev amen well hs g

/-- 对两个方向使用同一个投影公式，只交换其两个坐标。 -/
theoremₛ Ra_grade_d.axis_l (left : Bool) :
    ∃ p, M.mem p X ∧ ∀ ⦃w x y⦄, M.mem w X → KPair_d M w x y →
      Ra_tm_d k X G p w (if left then x else y) := by
  let φ := kpair0_m (.bound 2 : Term 3) (if left then .bound 1 else .newest)
    (if left then .newest else .bound 1)
  have cl : φ.FreeClosed := by cases left <;> simp -implicitDefEqProofs [φ]
  have hd : φ.IsDelta0 := kpair0_delta_l ..
  have tr := ja_value_trans_l K lev
  let D (w z : M.Domain) := ∃ u, M.mem u X ∧ KPair_d M w (if left then z else u) (if left then u else z)
  have read (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
      Formula.satisfies ρ (.existsE (pr_base_m φ)) ↔ D (ρ.bound 1).val (ρ.bound 0).val := by
    have val (u : {x // M.mem x X}) : Formula.satisfies (ρ.push u) (pr_base_m φ) ↔
        KPair_d M (ρ.bound 1).val (if left then (ρ.bound 0).val else u.val)
          (if left then u.val else (ρ.bound 0).val) := by
      refine (pr_base_sat_l I k hs tr _ φ hd).trans ?_
      cases left <;> exact kpair0_sat_l Z.1 _ _ _ _
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,(val u).mp h⟩,fun ⟨u,ux,h⟩ => ⟨⟨u,ux⟩,(val ⟨u,ux⟩).mpr h⟩⟩
  obtain_dep ⟨p,px,run⟩ := g.partial_l Z hw oa lev amen well hs (D := D)
    (.existsE (.bounded (.pure hd))) (pr_base_closed_l φ cl) read (by
      rintro _ _ _ _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩
      have eq := kpair_injective_l M a b
      cases left
      · exact eq.2
      · exact eq.1)
  refine ⟨p,px,?_⟩
  intro w x y wx pair
  obtain ⟨xx,yx⟩ := pair.mem_l M tr wx
  cases left
  · exact run wx yx ⟨x,xx,pair⟩
  · exact run wx xx ⟨y,yx,pair⟩

/-- 两个独立输入上的项可同级代入一个二元有界公式。 -/
theoremₛ Ra_grade_d.binary_l (px : M.mem p X) (qx : M.mem q X) {φ : Formula 1 2}
    (hd : φ.IsDelta0) (cl : φ.FreeClosed) :
    ∃ r, M.mem r X ∧ ∀ ⦃i j w x y⦄, KPair_d M w i j → Ra_tm_d k X G p i x → Ra_tm_d k X G q j y →
      (Ra_pos_d X H r w ↔ Formula.satisfies (⟨Fin.cases x (fun _ => y),fun _ => w⟩ : Env M 2) φ) := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨l,lx,left⟩ := g.axis_l Z hw oa lev amen well hs true
  obtain_dep ⟨d,dx,right⟩ := g.axis_l Z hw oa lev amen well hs false
  obtain_dep ⟨a,ax,ap⟩ := t.comp_l k lx px
  obtain_dep ⟨b,bx,bq⟩ := t.comp_l k dx qx
  let h : Fin 2 → M.Domain := Fin.cases a (fun _ => b)
  obtain_dep ⟨r,rx,read⟩ := g.truth_l Z hw oa lev amen well hs h (Fin.cases ax (fun _ => bx)) hd cl
  refine ⟨r,rx,?_⟩
  intro i j w x y pair ix jy
  have inX := (ix.mem_l t.trans).2.1
  have jnX := (jy.mem_l t.trans).2.1
  have wx := t.closed .opair i j i inX jnX inX w (rd_opair_value_l Z.1 pair)
  exact read w wx _ (Fin.cases (ap (left wx pair) ix) (fun _ => bq (right wx pair) jy))

end YesMetaZFC.SetTheory.InnerModel
