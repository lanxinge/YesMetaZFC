import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportValue
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamePair

/-! # 第一主码对两份原生名字的查询

合并后的支持给出两个独立的名字。用纯隶属有界式核验其解码，随后在
相同的原层读取两份规范值的相等、隶属或谓词关系。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def pr_nv_check_m : Formula 1 31 :=
  pr_base_m (.conj (ra_np_m (.bound 26) (.bound 27) (.bound 28) (.bound 29))
    (.conj (ra_ns_m (.bound 24) (.bound 27) (.bound 20) (.bound 19) (.bound 18))
      (ra_ns_m (.bound 25) (.bound 28) (.bound 23) (.bound 22) (.bound 21))))

private theorem pr_nv_check_delta_l : Pr_delta_d pr_nv_check_m :=
  .pure (.conj (ra_np_delta_l ..) (.conj (ra_ns_delta_l ..) (ra_ns_delta_l ..)))

private theorem pr_nv_check_closed_l : pr_nv_check_m.FreeClosed :=
  pr_base_closed_l _ ⟨ra_np_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    ra_ns_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,ra_ns_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩

private def pr_nv_payload_t (j : Fin 25) : Term 31 :=
  .bound ⟨if j.val = 24 then 30 else j.val, by split <;> omega⟩

noncomputable def pr_nv_body_m (o : Pr_name_atom) : Formula 1 31 :=
  .conj pr_nv_check_m (pr_name_pair_body_m o pr_nv_payload_t)

theorem pr_nv_body_delta_l (o : Pr_name_atom) : Pr_delta_d (pr_nv_body_m o) :=
  .conj pr_nv_check_delta_l (pr_name_pair_body_delta_l ..)

theorem pr_nv_body_closed_l (o : Pr_name_atom) : (pr_nv_body_m o).FreeClosed :=
  ⟨pr_nv_check_closed_l,pr_name_pair_body_closed_l o _ (fun _ => rfl)⟩

private def pr_nv_env_l {S : Structure.{u}} (ρ : Env S 2) (a : Fin 11 → S.Domain) : Env S 7 :=
  ⟨Fin.lastCases (ρ.bound 1) (fun i => a ⟨i.val,by omega⟩),ρ.free⟩

private theorem pr_nv_payload_eval_l {S : Structure.{u}} (ρ : Env S 2)
    (a : Fin 11 → S.Domain) (b : Fin 18 → S.Domain) (j : Fin 25) :
    (pr_nv_payload_t j).eval (rt_push_d (rt_push_d ρ 11 a) 18 b) =
      (Term.bound j).eval (rt_push_d (pr_nv_env_l ρ a) 18 b) := by
  by_cases h : j.val < 18
  · let i : Fin 18 := ⟨j.val,h⟩
    have ne : j.val ≠ 24 := by omega
    simp only [pr_nv_payload_t,ite_eq_right ne]
    exact (rt_push_new_l (rt_push_d ρ 11 a) b i).trans (rt_push_new_l (pr_nv_env_l ρ a) b i).symm
  · let i : Fin 7 := ⟨j.val-18,by omega⟩
    have eq : j.val = 18+i.val := by dsimp [i]; omega
    have old : (Term.bound j).eval (rt_push_d (pr_nv_env_l ρ a) 18 b) = (pr_nv_env_l ρ a).bound i := by
      change (rt_push_d (pr_nv_env_l ρ a) 18 b).bound j = _
      rw [show j = ⟨18+i.val,by omega⟩ from Fin.ext eq]
      exact rt_push_old_l (pr_nv_env_l ρ a) b i
    by_cases last : j.val = 24
    · have hi : i = Fin.last 6 := Fin.ext (by dsimp [i]; omega)
      rw [old,hi]
      simp only [pr_nv_payload_t,ite_eq_left last,pr_nv_env_l,Fin.lastCases_last]
      rfl
    · let l : Fin 6 := ⟨i.val,by have hi := i.isLt; omega⟩
      have hi : i = l.castSucc := Fin.ext rfl
      rw [old,hi]
      simp only [pr_nv_payload_t,ite_eq_right last,pr_nv_env_l,Fin.lastCases_castSucc]
      change (rt_push_d (rt_push_d ρ 11 a) 18 b).bound ⟨j.val,by omega⟩ = a ⟨l.val,by omega⟩
      rw [show (⟨j.val,by omega⟩ : Fin 31) = ⟨18+l.val,by omega⟩ from Fin.ext eq]
      exact (rt_push_old_l (rt_push_d ρ 11 a) b (⟨l.val,by omega⟩ : Fin 13)).trans
        (rt_push_new_l ρ a ⟨l.val,by omega⟩)

/-- 实际配对支持读回两个独立的 Skolem 名字及其原子关系。 -/
theorem pr_nv_body_read_l (Z : M.Models ZF) {ω A α c C R L γ P Q S U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 2) (param : (ρ.bound 0).val = S)
    (pC : M.mem P C) (qC : M.mem Q C) (uC : M.mem U C) (pair : Ra_np_d U P Q S) (o : Pr_name_atom) :
    Formula.satisfies ρ (rt_exists_m 29 (pr_nv_body_m o)) ↔
      ∃ x y, Ra_nv_val_d (ZF.modelsKP Z) A C L (ρ.bound 1).val P x ∧
        Ra_nv_val_d (ZF.modelsKP Z) A C L (ρ.bound 1).val Q y ∧ o.read_d A x y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let η (v : Fin 11 → {t // M.mem t C}) := pr_nv_env_l ρ v
  let ξ (v : Fin 11 → {t // M.mem t C}) (w : Fin 18 → {t // M.mem t C}) := rt_push_d (rt_push_d ρ 11 v) 18 w
  have check (v : Fin 11 → {t // M.mem t C}) (w : Fin 18 → {t // M.mem t C}) :
      Formula.satisfies (ξ v w) pr_nv_check_m ↔ Ra_np_d (v 8).val (v 9).val (v 10).val S ∧
        Ra_ns_d k (v 6).val (v 9).val (v 2).val (v 1).val (v 0).val ∧
        Ra_ns_d k (v 7).val (v 10).val (v 5).val (v 4).val (v 3).val := by
    rw [pr_nv_check_m,pr_base_sat_l I k hs tr _ _ (.conj (ra_np_delta_l ..) (.conj (ra_ns_delta_l ..) (ra_ns_delta_l ..)))]
    simp only [Formula.satisfies_conj_iff,ra_np_sat_l k,ra_ns_sat_l k,pr_eval_l]
    change (Ra_np_d _ _ _ (ρ.bound 0).val ∧ _ ∧ _) ↔ _
    rw [param]
    rfl
  have read (v : Fin 11 → {t // M.mem t C}) (w : Fin 18 → {t // M.mem t C}) :=
    pr_name_pair_body_congr_l k hs tr (ξ v w) (rt_push_d (η v) 18 w) o (pr_nv_payload_eval_l ρ v w)
  have eval (v : Fin 11 → {t // M.mem t C}) := by
    have h := pr_name_pair_read_l Z oa hC og hL hs (fun _ _ => Iff.rfl) (η v) o
    change Formula.satisfies (η v) (rt_exists_m 18 (pr_name_pair_body_m o .bound)) ↔ _ at h
    rw [rt_exists_sat_l] at h
    exact h
  change Formula.satisfies ρ (rt_exists_m 11 (rt_exists_m 18 (pr_nv_body_m o))) ↔ _
  simp only [rt_exists_sat_l,pr_nv_body_m,Formula.satisfies_conj_iff]
  constructor
  · rintro ⟨v,w,ck,cert⟩
    obtain_dep ⟨pair',f,g⟩ := (check v w).mp ck
    obtain ⟨ep,eq⟩ := pair'.unique_l Z hw pair
    obtain_dep ⟨x,y,_,_,hx,hy,rel⟩ := (eval v).mp ⟨w,(read v w).mp cert⟩
    exact ⟨x,y,⟨_,(v 6).property,_,_,_,ep ▸ f,hx⟩,⟨_,(v 7).property,_,_,_,eq ▸ g,hy⟩,rel⟩
  · rintro ⟨x,y,h,g,rel⟩
    have xC := h.mem_l tr
    have yC := g.mem_l tr
    obtain_dep ⟨W,wC,a,i,s,f,hx⟩ := h
    obtain_dep ⟨V,vC,b,j,t,g,hy⟩ := g
    let v : Fin 11 → {t // M.mem t C} := fun l =>
      [⟨s,tr W wC s f.2.2.1⟩,⟨i,tr W wC i f.2.1⟩,⟨a,tr W wC a f.1⟩,
        ⟨t,tr V vC t g.2.2.1⟩,⟨j,tr V vC j g.2.1⟩,⟨b,tr V vC b g.1⟩,
        ⟨W,wC⟩,⟨V,vC⟩,⟨U,uC⟩,⟨P,pC⟩,⟨Q,qC⟩].get l
    obtain_dep ⟨w,cert⟩ := (eval v).mpr ⟨x,y,xC,yC,hx,hy,rel⟩
    exact ⟨v,w,(check v w).mpr ⟨pair,f,g⟩,(read v w).mpr cert⟩

end YesMetaZFC.SetTheory.InnerModel
