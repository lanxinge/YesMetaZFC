import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportQuery

/-! # 第一归约中的名字原子关系

低层构造合并支持的配对证书和主码查询行。程序在查询行中固定，两份名字
各自携带所需的公式编号与实参。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

def Ra_nr_d (k : M.Models KP) (o : Bool) (B Q P N : M.Domain) (v : Fin 7 → M.Domain) : Prop :=
  ∃ U, M.mem U B ∧ ∃ S, M.mem S B ∧ Ra_np_d U P N S ∧ Ra_fq_rel_d k o B Q S v

noncomputable def ra_nr_m {d} (o : Bool) (B Q P N : Term d) (v : Fin 7 → Term d) : Formula 1 d :=
  rt_bexists_m 2 B (.conj (ra_np_m (.bound 0) (rt_lift_m 2 P) (rt_lift_m 2 N) (.bound 1))
    (ra_fq_rel_m o (rt_lift_m 2 B) (rt_lift_m 2 Q) (.bound 1) (fun j => rt_lift_m 2 (v j))))

theorem ra_nr_delta_l {d} (o : Bool) (B Q P N : Term d) (v : Fin 7 → Term d) : (ra_nr_m o B Q P N v).IsDelta0 :=
  rt_bexists_delta_l _ (.conj (ra_np_delta_l ..) (ra_fq_rel_delta_l ..))

@[simp] theorem ra_nr_m_freeClosed {d} (o : Bool) (B Q P N : Term d) (v : Fin 7 → Term d)
    (hB : B.freeSupport = []) (hQ : Q.freeSupport = []) (hP : P.freeSupport = []) (hN : N.freeSupport = [])
    (hv : ∀ j, (v j).freeSupport = []) : (ra_nr_m o B Q P N v).FreeClosed := by
  apply rt_bexists_closed_l _ _ hB
  have lift (t : Term d) (h : t.freeSupport = []) : (rt_lift_m 2 t).freeSupport = [] := by
    simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using h
  exact ⟨ra_np_m_freeClosed _ _ _ _ rfl (lift P hP) (lift N hN) rfl,
    ra_fq_rel_m_freeClosed o _ _ _ _ (lift B hB) (lift Q hQ) rfl (fun j => lift _ (hv j))⟩

theorem ra_nr_sat_l (k : M.Models KP) (o : Bool) {d} (η : Env M d) (B Q P N : Term d) (v : Fin 7 → Term d) :
    Formula.satisfies η (ra_nr_m o B Q P N v) ↔
      Ra_nr_d k o (B.eval η) (Q.eval η) (P.eval η) (N.eval η) (fun j => (v j).eval η) := by
  rw [ra_nr_m,rt_bexists_sat_l]
  simp only [Formula.satisfies_conj_iff,ra_np_sat_l k,ra_fq_rel_sat_l k o,rt_lift_eval_l]
  change (∃ w : Fin 2 → M.Domain, (∀ j, M.mem (w j) (B.eval η)) ∧
    Ra_np_d (w 0) (P.eval η) (N.eval η) (w 1) ∧ Ra_fq_rel_d k o (B.eval η) (Q.eval η) (w 1) (fun j => (v j).eval η)) ↔ _
  constructor
  · rintro ⟨w,h,pair,cert⟩
    exact ⟨w 0,h 0,w 1,h 1,pair,cert⟩
  · rintro ⟨U,uB,S,sB,pair,cert⟩
    exact ⟨fun j => [U,S].get j,Fin.cases uB (Fin.cases sB fun j => j.elim0),pair,cert⟩

set_predicate_rule Ra_nr_d := ra_nr_sat_l

attribute [local irreducible] pr_fq_m pr_nv_body_m Ra_fq_sign_d

/-- 三种固定查询读取原生名字在规范壳上的原子关系。 -/
theorem Ra_r1_d.support_queries_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S T γ L H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p) (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) (o : Pr_name_atom) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ v : Fin 7 → M.Domain, (∀ j, M.mem (v j) B) ∧ Ra_fq_params_d k ω v ∧
      ∀ {P N}, M.mem P B → M.mem N B → Finite_d I ω P → Finite_d I ω N → M.MemberSubset P ρ → M.MemberSubset N ρ → ∀ sign : Bool,
        (Ra_nr_d k sign B Q P N v ↔
          Ra_fq_sign_d sign (∃ x y, Ra_nv_val_d k A C L p P x ∧ Ra_nv_val_d k A C L p N y ∧ o.read_d A x y)) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have ph := hull.1 p ((seed p).mpr (.inr rfl))
  have pc := hull.2.1.1 p ph
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) h.level
  have low : M.MemberSubset ρ B := fun x hx => ((h.height x).mp hx).1
  have nat : M.MemberSubset ω B := fun x hx => low x (ja_pr1_omega_l Z hw oa hC hρ x hx)
  have lim := ja_pr1_limit_l Z hw oa hC (fun x hx => h.initial x (low x hx)) hρ
  obtain_dep ⟨v,params,read⟩ := h.fixed_formula_l Z hw oa hC hρ hs pc (l := 29) (pr_nv_body_delta_l o) (pr_nv_body_closed_l o)
  refine ⟨fun j => (v j).val,fun j => (v j).property,params,fun {P N} pB nB pfin nfin pr nr sign => ?_⟩
  obtain_dep ⟨U,F,uB,fB,ffin,fr,pair⟩ := ja_np_exists_l Z hw h.index.1 h.level lim nat low pB nB pfin nfin pr nr
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 :=
    ⟨Fin.cases ⟨F,h.initial F fB⟩ (fun _ => ⟨p,pc⟩),fun _ => ⟨p,pc⟩⟩
  have truth := pr_nv_body_read_l Z hw oa hC og hL hs η rfl (h.initial P pB) (h.initial N nB) (h.initial U uB) pair o
  have test := (ra_fq_rel_read_l k h.model tr fB v sign).trans ((read fB ffin fr sign).trans (ra_fq_sign_congr_l sign truth))
  constructor
  · rintro ⟨U',_,F',_,pair',cert⟩
    exact test.mp (pair'.code_unique_l Z hw pair ▸ cert)
  · intro rel
    exact ⟨U,uB,F,fB,pair,test.mpr rel⟩

/-- 低层构造合并支持，主码谓词决定查询的正反方向。 -/
theorem ja_nr_decide_l (Z : M.Models ZF) {ω A β B ρ Q P N : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hB : Ja_value_d A β B)
    (lim : M.IsLimitOrdinal ρ) (nat : M.MemberSubset ω B) (low : M.MemberSubset ρ B)
    {v : Fin 7 → M.Domain} (params : Ra_fq_params_d (ZF.modelsKP Z) ω v)
    (pB : M.mem P B) (nB : M.mem N B) (fp : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P)
    (fn : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω N) (pr : M.MemberSubset P ρ) (nr : M.MemberSubset N ρ) :
    ∃ o : Bool, Ra_nr_d (ZF.modelsKP Z) o B Q P N v := by
  classical
  obtain_dep ⟨U,S,uB,sB,fs,sr,pair⟩ := ja_np_exists_l Z hw ob hB lim nat low pB nB fp fn pr nr
  obtain_dep ⟨T,roots,rt⟩ := params.root
  obtain_dep ⟨w,row⟩ := ja_fq_matrix_l Z hw ob hB lim nat low params.next params.length params.input params.defaultSlot
    params.program roots rt fs sr
  by_cases h : M.mem (w 0).val Q
  · exact ⟨true,U,uB,S,sB,pair,fun l => (w l).val,fun l => (w l).property,h,row⟩
  · exact ⟨false,U,uB,S,sB,pair,fun l => (w l).val,fun l => (w l).property,h,row⟩

end YesMetaZFC.SetTheory.InnerModel
