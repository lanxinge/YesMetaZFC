import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageSuccess

/-! # 下一行条目的统一参数矩阵
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d i a A n z t h D q p v w α η χ B s T : M.Domain}
variable {N σ K l : M.Domain}

variable (l : M.Models KP) in
/-- 给定低表输入 w，读出上一层纯理论的条目 z。 -/
set_predicate Rst_ask_d / rst_ask_m (ω c X a p w z) in M using l,l.1 :=
  ⟪∃ v ∈ X, kpair0_sat_l(v,p,w) ∧ Ra_mc_row_d(ω,c,X,a,v,z)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rth_positive_d.ask_l (cx : Rd_closed_d X) (low : M.MemberSubset σ X)
    (px : M.mem p X) (tab : Rth_positive_d k ω c X D σ a p T) :
    M.mem z T ↔ ∃ w, Rg_input_d X D σ w ∧ Rst_ask_d k ω c X a p w z := by
  rw [tab z]
  constructor
  · rintro ⟨i,is',q,qx,t,tx,hit,v,key,yes⟩
    have vx := key.closed_l k cx px (low _ is') qx tx
    haveₛ⟨s,qt,w,iw,pw⟩ := key
    exact ⟨w,⟨i,is',q,qx,t,tx,hit,s,qt,iw⟩,v,vx,pw,yes⟩
  rintro ⟨w,⟨i,is',q,qx,t,tx,hit,s,qt,iw⟩,v,_,pw,yes⟩
  exact ⟨i,is',q,qx,t,tx,hit,v,⟨s,qt,w,iw,pw⟩,yes⟩

/-- 单一公式在两边同时解释。高位 a、p 只是参数，不是低表的查询界。 -/
theoremₛ rst_ask_formula_l (hw : M.IsOmega ω) :
    ∃ φ : Formula 1 4, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {A B α c X R}, M.IsOrdinal α → Ja_value_d A α X →
      ∀ hs : Spred_d I c X B R, Ra_closed_d B X →
        ∀ η : Env (smdl_structure_l I (R := R) hs.1.2.1) 4,
          Formula.satisfies η φ ↔ Rst_ask_d k ω c X
            (η.bound 2).val (η.bound 3).val (η.bound 0).val (η.bound 1).val := by
  haveₛ⟨χ,pr,hc,read⟩ := ra_mc_formula_l Z hw
  let tag : Formula 1 5 := set! (v w _ _ p) ⟪⌜kpair0_m⌝ₚ(v,p,w)⟫
  have d : tag.IsDelta0 := kpair0_delta_l ..
  have cl : tag.FreeClosed := by closedₛ
  let arg : Fin 3 → Fin 5 := fun i => [2,3,0].get i
  haveₛ⟨ψ,s1,h,law⟩ := pr_s1_guard_l (.pure d) (pr_base_closed_l _ cl)
    (pr.bind_l fun i => .bound (arg i)) ((Definitional.Formula.freeClosed_rename arg χ).mpr hc)
  refine ⟨.existsE ψ,.existsE s1,h,?_⟩
  intro A B α c X R oa lx hs cx η
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have test (v : N.Domain) : Formula.satisfies (η.push v) ψ ↔
      KPair_d M v.val (η.bound 3).val (η.bound 0).val ∧
      Ra_mc_row_d k ω c X (η.bound 2).val v.val (η.bound 1).val := by
    refine (law _).trans (and_congr ((pr_base_sat_l I k hs (ja_value_trans_l K lx) _ _ d).trans
      (kpair0_sat_l Z.1 ..)) ?_)
    change Formula.satisfies _ (χ.rename arg) ↔ _
    rw [Formula.satisfies_rename]
    exact read oa lx hs cx _
  rw [Formula.satisfies_exists_iff]
  exact ⟨fun ⟨v,yes⟩ => ⟨v.val,v.property,(test _).mp yes⟩,
    fun ⟨v,vx,yes⟩ => ⟨⟨v,vx⟩,(test _).mpr yes⟩⟩

theoremₛ rst_ask_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) (ax : M.mem a X) (px : M.mem p X) :
    Rs_def_d hs (n := 2) (fun v => Rst_ask_d k ω c X a p (v 0) (v 1)) := by
  haveₛ⟨φ,s1,hc,read⟩ := rst_ask_formula_l Z hw
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 := envₛ[⟨a,ax⟩,⟨p,px⟩]
  exact ⟨2,η,φ,s1,hc,fun v => read oa lx hs cl (rt_push_d η 2 v)⟩

end YesMetaZFC.SetTheory.InnerModel
