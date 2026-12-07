import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullFactor
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

/-! # 由首段力迫反例在地面取得坏壳投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def co_bad_proj_m : Formula 1 5 :=
  co_bad_projection_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

@[simp] theorem co_bad_proj_closed_l : co_bad_proj_m.FreeClosed :=
  co_bad_projection_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

noncomputable def co_bad_proj_env_l {N : Structure.{u}} (c H D f T : N.Domain) : Env N 5 :=
  ⟨Fin.cases c (Fin.cases H (Fin.cases D (Fin.cases f (fun _ => T)))),fun _ => c⟩

private theorem co_force_below_l {B R p : M.Domain} (O : Cond_order_d M B R B)
    {G : M.Domain → Prop} (g : Generic_d M B R B G) (pg : G p) {n}
    (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env M n)
    (ξ : Env (extension_l M Z B R B G) n)
    (val : ∀ i, Qval_d M B R B G (ρ.bound i) (ξ.bound i))
    (names : ∀ t : Term n, Name_d M B (t.eval ρ))
    (sat : Formula.satisfies ξ φ) :
    ∃ r, G r ∧ Below_d M B R B r p ∧ Forces_d M B R B φ ρ r := by
  obtain_dep ⟨q,qg,qf⟩ := (forcing_closed_truth_l Z O g φ closed ρ ξ val).mpr sat
  obtain_dep ⟨r,rg,rq,rp⟩ := g.directed q p qg pg
  have hr := g.proper r rg
  exact ⟨r,rg,⟨hr.1,hr.2,rp⟩,(forces_regular_l O Z φ ρ names).1
    q r (g.proper q qg).1 ⟨hr.1,hr.2,rq⟩ qf⟩

/-- 从中段的实际求值给出同一加强条件上的投影力迫和平稳性力迫。 -/
private theorem co_bad_proj_force_l {B R p c μ s ν σ : M.Domain}
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (g : Generic_d M B R B G) (pg : G p)
    {k H D f T : (extension_l M Z B R B G).Domain}
    (ck : Qval_d M B R B G c k) (vH : Qval_d M B R B G μ H) (vD : Qval_d M B R B G s D)
    (vf : Qval_d M B R B G ν f) (vT : Qval_d M B R B G σ T)
    (proj : Co_bad_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) k H D f T) :
    ∃ r, G r ∧ Below_d M B R B r p ∧
      Forces_d M B R B co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r ∧
      Forces_d M B R B (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
        ⟨Fin.cases c (fun _ => σ),fun _ => B⟩ r := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z g
  let ρ := co_bad_proj_env_l c μ s ν σ
  let ξ := co_bad_proj_env_l k H D f T
  have closed := co_bad_proj_closed_l
  have names : ∀ t : Term 5, Name_d M B (t.eval ρ) := fun a => by
    cases a with
    | free _ => exact qval_name_l ck
    | bound i => exact Fin.cases (qval_name_l ck) (Fin.cases (qval_name_l vH)
        (Fin.cases (qval_name_l vD) (Fin.cases (qval_name_l vf) (fun _ => qval_name_l vT)))) i
  have sat : Formula.satisfies ξ co_bad_proj_m :=
    (co_bad_projection_sat_l (kp_pair_l (ZF.modelsKP ZE)) ZE.1 ξ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr proj
  have val : ∀ i, Qval_d M B R B G (ρ.bound i) (ξ.bound i) :=
    Fin.cases ck (Fin.cases vH (Fin.cases vD (Fin.cases vf (fun _ => vT))))
  obtain_dep ⟨q,qg,qp,pf⟩ := co_force_below_l CM O g pg co_bad_proj_m closed ρ ξ val names sat
  let φ : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  have closedS : φ.FreeClosed := oc_stationary_m_freeClosed _ _ rfl rfl
  let ρS : Env M 2 := ⟨Fin.cases c (fun _ => σ),fun _ => c⟩
  let ρB : Env M 2 := ⟨Fin.cases c (fun _ => σ),fun _ => B⟩
  let ξS : Env E 2 := ⟨Fin.cases k (fun _ => T),fun _ => k⟩
  have namesS : ∀ t : Term 2, Name_d M B (t.eval ρS) := fun a => by
    cases a with
    | free _ => exact qval_name_l ck
    | bound i => exact Fin.cases (qval_name_l ck) (fun _ => qval_name_l vT) i
  obtain_dep ⟨r,rg,rq,sf⟩ := co_force_below_l CM O g qg φ closedS ρS ξS (Fin.cases ck (fun _ => vT))
    namesS ((oc_stationary_sat_l ξS (.bound 0) (.bound 1)).mpr proj.2.1)
  refine ⟨r,rg,below_trans_l O (g.proper p pg).1 rq qp,
    (forces_regular_l O Z co_bad_proj_m ρ names).1 q r (g.proper q qg).1 rq pf,?_⟩
  exact (forces_env_l (B := B) (R := R) (z := B) Z.1 φ closedS ρS ρB (fun _ => rfl) r).mp sf

section
variable (J : kpair_convention_l.Interpretation M)

/-- 首段力迫反例记录原行的类型和非半适当性。 -/
set_predicate Co_bad_row_d / co_bad_row_m (ω κ X) in M using J, (Extensional M) :=
  ⟪(∀ Y ∈ X, Y ⊆ κ) ∧ ¬ sp_semiproper_shape_l(ω,κ,X)⟫

end

noncomputable def co_bad_row_body_m : Formula 1 3 :=
  co_bad_row_m (.bound 0) (.bound 1) (.bound 2)

@[simp] theorem co_bad_row_closed_l : co_bad_row_body_m.FreeClosed :=
  co_bad_row_m_freeClosed _ _ _ rfl rfl rfl

noncomputable def co_bad_row_env_l {N : Structure.{u}} (w k X : N.Domain) : Env N 3 :=
  ⟨Fin.cases w (Fin.cases k (fun _ => X)),fun _ => w⟩

section
variable (J : kpair_convention_l.Interpretation M)

/-- 中段投影反射使用的全部地面资料，包含首段的原力迫条件和原行名称。 -/
private set_predicate Co_bad_proj_input_d / co_bad_proj_input_m
    (ω κ δ θ γ V Vγ B R C S b w k A p) in M using J, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ,ω) ∧ κ ∈ δ ∧ δ ∈ θ ∧ θ ∈ γ ∧
    Formula.satisfies_isRegularCardinal_iff(θ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(θ) ∧
    Formula.satisfies_isRegularCardinal_iff(γ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(γ) ∧
    V_d(θ,V) ∧ V_d(γ,Vγ) ∧ lcoll_on_sat_l(ω,κ,δ,B,R) ∧ lcoll_on_sat_l(ω,κ,γ,C,S) ∧
    (∀ x, ¬ x ∈ b) ∧ Check_d(b,ω,w) ∧ Check_d(b,κ,k) ∧ name_sat_l(B,A) ∧ p ∈ B ∧
    force_closed_read_l[⟨co_bad_row_body_m,co_bad_row_closed_l⟩]
      (consₛ(w,consₛ(k,constₛ(1,A))),B,R,B,p,w)⟫

/-- 同一条件力迫由原行确定的投影和平稳性。目录名称已在首段顶条件确定。 -/
set_predicate Co_bad_proj_ground_d / co_bad_proj_ground_m (κ V Vγ B R C S b w k A p) in M
    using (Extensional M) :=
  ⟪∃ μ s ν σ r, ng_name_sat_l(B,V,μ) ∧ name_sat_l(B,s) ∧ μ ∈ Vγ ∧ s ∈ Vγ ∧
    Co_bad_recipe_d(B,R,B,w,k,μ,A,s) ∧ name_sat_l(C,ν) ∧ σ ∈ Vγ ∧
    lcoll_nice_sub_sat_l(b,κ,C,σ) ∧ below_sat_l(C,S,C,r,p) ∧
    force_closed_read_l[⟨co_bad_catalog_s.code.erase,co_bad_catalog_s.code.closed⟩]
      (consₛ(s,consₛ(w,consₛ(k,consₛ(μ,constₛ(1,A))))),B,R,B,b,μ) ∧
    force_closed_read_l[⟨co_bad_proj_m,co_bad_proj_closed_l⟩]
      (consₛ(k,consₛ(μ,consₛ(s,consₛ(ν,constₛ(1,σ))))),C,S,C,r,k) ∧
    force_closed_read_l[⟨(oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2),
      oc_stationary_m_freeClosed _ _ rfl rfl⟩] (consₛ(k,constₛ(1,σ)),C,S,C,r,C)⟫

end

/-- 在接受 p 的真实中段泛型中，从首段的力迫反例制造地面名称和条件。 -/
private theorem co_bad_proj_from_generic_l {ω κ δ θ γ V Vγ B R C S b w k A p : M.Domain}
    (data : Co_bad_proj_input_d I ω κ δ θ γ V Vγ B R C S b w k A p)
    {G : M.Domain → Prop} (g : Generic_d M C S C G) (pg : G p) :
    Co_bad_proj_ground_d κ V Vγ B R C S b w k A p := by
  obtain_dep ⟨hw,hκ,κδ,δθ,θγ,rθ,sθ,rγ,sγ,vθ,vγ,early,middle,empty,cw,ck,nA,pB,bad⟩ := data
  let O := (lcoll_on_order_l Z early).1
  let OC := (lcoll_on_order_l Z middle).1
  obtain_dep ⟨U,gu,bδ,pγ,a,d,j,bδU,emptyδ,pγG,agree,av,dv,_,_,_,_,_,_,values,hull⟩ :=
    co_lcoll_bad_hull_factor_l CM hw hκ κδ δθ θγ rγ sγ vγ rθ sθ vθ early middle g
  let E := extension_l M Z B R B U
  have top_eq {z} (hz : ∀ x, ¬ M.mem x z) : z = b :=
    Z.1.eq_of_same_members _ _ fun x => ⟨fun h => (hz x h).elim,fun h => (empty x h).elim⟩
  have bδeq := top_eq emptyδ
  have pu := (agree p pB).mpr pg
  have av' := bδeq ▸ av
  obtain_dep ⟨X,vX⟩ := name_value_l (R := R) (z := B) (U := U) nA
  let ξ := co_bad_row_env_l (N := E) (a ω) (a κ) X
  have read : ∀ i, Qval_d M B R B U ((co_bad_row_env_l w k A).bound i) (ξ.bound i) :=
    Fin.cases (av' ω w cw) (Fin.cases (av' κ k ck) (fun _ => vX))
  let ρ₀ : Env M 3 := ⟨Surface.sp_cons w (Surface.sp_cons k (fun _ => A)),fun _ => w⟩
  have bad₀ : Forces_d M B R B co_bad_row_body_m (co_bad_row_env_l w k A) p := by
    refine (forces_env_l (B := B) (R := R) (z := B) Z.1 co_bad_row_body_m co_bad_row_closed_l
      ρ₀ (co_bad_row_env_l w k A) (fun _ => rfl) p).mp bad
  have sat := (forcing_closed_truth_l Z O gu co_bad_row_body_m co_bad_row_closed_l
    (co_bad_row_env_l w k A) ξ read).mp ⟨p,pu,bad₀⟩
  let ZE := preserves_zf_l O Z gu
  let IE := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨sub,neg⟩ := (co_bad_row_sat_l IE ZE.1 ξ (.bound 0) (.bound 1) (.bound 2)).mp sat
  obtain_dep ⟨H,D,_,_,⟨w',k',μ,s,cw',ck',nμ,vH,vD,μV,sV,recipe,cert⟩,f,T,proj,nT⟩ :=
    hull X A vX sub neg
  have weq := check_unique_l M Z.1 (check_ind_l M Z) b ω w' w (bδeq ▸ cw') cw
  have keq := check_unique_l M Z.1 (check_ind_l M Z) b κ k' k (bδeq ▸ ck') ck
  obtain_dep ⟨bγ,σ,ebγ,_,bg,nice,σV,vσ⟩ := nT
  have bg' := top_eq ebγ ▸ bg
  have dc := check_map_change_l OC Z g pγG bg' d dv κ k ck
  have bsub := (lcoll_on_sub_l (ZF.modelsKP Z)
    (rγ.isCardinal.1.transitive.memberSubset (rγ.isCardinal.1.transitive θ θγ δ δθ)) early middle).2.2.2.2
  have eval t Y (v : Qval_d M B R B U t Y) : Qval_d M C S C G t (j Y) := by
    obtain_dep ⟨Y',v'⟩ := name_value_l (R := S) (z := C) (U := G) (bsub t (qval_name_l v))
    exact (values t Y Y' v v').symm ▸ v'
  obtain_dep ⟨ν,nν,vf⟩ := value_name_l f
  obtain_dep ⟨r,_,rp,pr,stat⟩ := co_bad_proj_force_l CM OC g pg dc (eval μ H vH) (eval s D vD) vf vσ proj
  refine_pack ⟨μ,s,ν,σ,r,nμ,qval_name_l vD,μV,sV,weq ▸ keq ▸ recipe,nν,σV,top_eq ebγ ▸ nice,rp,?_,?_,?_⟩
  · rw [bδeq,weq,keq] at cert
    let ρc : Env M 5 := ⟨Surface.sp_cons s (Surface.sp_cons w (Surface.sp_cons k
      (Surface.sp_cons μ (fun _ => A)))),fun _ => μ⟩
    exact (forces_env_l (B := B) (R := R) (z := B) Z.1 co_bad_catalog_s.code.erase co_bad_catalog_s.code.closed
      ((co_bad_catalog_env_l w k μ A).push s) ρc (fun i => Fin.cases rfl (fun _ => rfl) i) b).mp cert
  · let ρp : Env M 5 := ⟨Surface.sp_cons k (Surface.sp_cons μ (Surface.sp_cons s
      (Surface.sp_cons ν (fun _ => σ)))),fun _ => k⟩
    exact (forces_env_l (B := C) (R := S) (z := C) Z.1 co_bad_proj_m co_bad_proj_closed_l
      (co_bad_proj_env_l k μ s ν σ) ρp (fun _ => rfl) r).mp pr
  · let φ : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
    let ρs : Env M 2 := ⟨Fin.cases k (fun _ => σ),fun _ => C⟩
    let ρs' : Env M 2 := ⟨Surface.sp_cons k (fun _ => σ),fun _ => C⟩
    exact (forces_env_l (B := C) (R := S) (z := C) Z.1 φ (oc_stationary_m_freeClosed _ _ rfl rfl)
      ρs ρs' (fun _ => rfl) r).mp stat

/-- 有限参数反射消去中段泛型前提，从原首段力迫反例直接恢复地面投影。 -/
theorem co_lcoll_bad_proj_ground_l {ω κ δ θ γ V Vγ B R C S b w k A p : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (κδ : M.mem κ δ)
    (δθ : M.mem δ θ) (θγ : M.mem θ γ)
    (rθ : M.IsRegularCardinal I θ) (sθ : M.IsStrongLimitCardinal I θ)
    (rγ : M.IsRegularCardinal I γ) (sγ : M.IsStrongLimitCardinal I γ)
    (vθ : V_d I θ V) (vγ : V_d I γ Vγ)
    (early : Lcoll_d I ω κ δ B R) (middle : Lcoll_d I ω κ γ C S)
    (empty : ∀ x, ¬ M.mem x b) (cw : Check_d M b ω w) (ck : Check_d M b κ k)
    (nA : Name_d M B A) (pB : M.mem p B)
    (bad : Forces_d M B R B co_bad_row_body_m (co_bad_row_env_l w k A) p) :
    Co_bad_proj_ground_d κ V Vγ B R C S b w k A p := by
  let ρ : Env M 16 := ⟨fun i => [ω,κ,δ,θ,γ,V,Vγ,B,R,C,S,b,w,k,A,p].get i,fun _ => b⟩
  let α : Formula 1 16 := co_bad_proj_input_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)
  let β : Formula 1 16 := co_bad_proj_ground_m (.bound 1) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)
  have ac : α.FreeClosed :=
    co_bad_proj_input_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have bc : β.FreeClosed :=
    co_bad_proj_ground_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have input : Formula.satisfies ρ α := (co_bad_proj_input_sat_l I Z.1 ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
    (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)).mpr
    ⟨hw,hκ,κδ,δθ,θγ,rθ,sθ,rγ,sγ,vθ,vγ,early,middle,empty,cw,ck,nA,pB,
      (forces_env_l (B := B) (R := R) (z := B) Z.1 co_bad_row_body_m co_bad_row_closed_l
        (co_bad_row_env_l w k A) ⟨Surface.sp_cons w (Surface.sp_cons k (fun _ => A)),fun _ => w⟩
        (fun _ => rfl) p).mp bad⟩
  have δγ := rγ.isCardinal.1.transitive θ θγ δ δθ
  have pC := (lcoll_on_sub_l (ZF.modelsKP Z) (rγ.isCardinal.1.transitive.memberSubset δγ) early middle).1 p pB
  have pne : p ≠ C := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ pC)
  have out := source_of_generics_theory_l (Γ := ZFC) α β ac bc (.bound 9) (.bound 10) (.bound 9)
    (.bound 15) rfl rfl rfl rfl (fun N ZN CN η _ h G g pg => by
      have data := (co_bad_proj_input_sat_l (kp_pair_l (ZF.modelsKP ZN)) ZN.1 η
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
        (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)).mp h
      exact (co_bad_proj_ground_sat_l ZN.1 η (.bound 1) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)).mpr
        (co_bad_proj_from_generic_l CN data g pg))
    Z CM ρ (lcoll_on_order_l Z middle).1 pC pne input
  exact (co_bad_proj_ground_sat_l Z.1 ρ (.bound 1) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)).mp out

end YesMetaZFC.SetTheory.Pmax
