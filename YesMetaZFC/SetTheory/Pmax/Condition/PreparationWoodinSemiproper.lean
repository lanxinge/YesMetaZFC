import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinMaster
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinBudget

/-! # 同一首段上全部实际截断行的半适当性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def co_predense_body_m : Formula 1 2 := ns_predense_fam_m (.bound 0) (.bound 1)

@[simp] theorem co_predense_closed_l : co_predense_body_m.FreeClosed :=
  ns_predense_fam_m_freeClosed _ _ rfl rfl

variable (J : kpair_convention_l.Interpretation M) in
/-- 顶条件强迫原截断名称的值预稠密，任何条件都不能强迫该名称为坏行。 -/
set_predicate Co_safe_name_d / co_safe_name_m (ω κ b k δ E B R U t) in M using J, (Extensional M) :=
  ⟪∃ V, V ∈ E ∧ t ∈ E ∧ ns_nice_fam_name_sat_l(b,δ,V,t) ∧ name_sat_l(B,t) ∧
      (∀ β τ, Formula.satisfies_orderedPairMem_iff(β,τ,V) ↔ β ∈ δ ∧
        Formula.satisfies_orderedPairMem_iff(β,τ,U)) ∧
      (∀ β ∈ δ, ∀ τ, Formula.satisfies_orderedPairMem_iff(β,τ,U) →
        lcoll_nice_sub_sat_l(b,κ,B,τ)) ∧
      force_closed_read_l[⟨co_predense_body_m,co_predense_closed_l⟩]
        (consₛ(k,constₛ(1,t)),B,R,B,b,k) ∧
      (∀ w, Check_d(b,ω,w) → ∀ p ∈ B, ¬ force_closed_read_l[⟨co_bad_row_body_m,co_bad_row_closed_l⟩]
        (consₛ(w,consₛ(k,constₛ(1,t))),B,R,B,p,w))⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Co_safe_rows_d / co_safe_rows_m (ω κ b k δ E B R A) in M using J, (Extensional M) :=
  ⟪∀ n ∈ ω, ∀ U, Formula.satisfies_orderedPairMem_iff(n,U,A) → ∃ t, Co_safe_name_d(ω,κ,b,k,δ,E,B,R,U,t)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Co_safe_window_d / co_safe_window_m (ω κ η E b k A ν) in M using J, (Extensional M) :=
  ⟪∃ δ ∈ η, κ ∈ δ ∧ ν ∈ δ ∧ Formula.satisfies_isRegularCardinal_iff(δ) ∧
      Formula.satisfies_isStrongLimitCardinal_iff(δ) ∧
      ∃ B R, lcoll_on_sat_l(ω,κ,δ,B,R) ∧ Co_safe_rows_d(ω,κ,b,k,δ,E,B,R,A)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 可数反射模型内重做实际预算与主条件反证，故不用反射整个 Woodin 目标的选择过程。 -/
private theorem co_safe_window_countable_l {ω κ η E P Q b k A ν : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η)
    (rank : V_d I η E) (nη : M.mem ν η) (col : Lcoll_d I ω κ η P Q)
    (empty : ∀ x, ¬ M.mem x b) (ck : Check_d M b κ k)
    (array : Ns_nice_array_d I ω κ η E b P Q A) :
    Co_safe_window_d I ω κ η E b k A ν := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨_,rη,sη,_,wκ,_⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  let oη := rη.isCardinal.1
  obtain_dep ⟨δ,χ,ζ,W,δη,κδ,νδ,rδ,sδ,χζ,ζη,pred,budget,window⟩ :=
    co_lcoll_woodin_budget_l CM hw hκ wd rank nη col empty ck array
  have χη := oη.transitive ζ ζη χ χζ
  obtain_dep ⟨L,T,V,N,S,F,i,δ',_,_,χL,_,rL,_,rankL,strong,move⟩ := window χ χη
  obtain ⟨Vδ,rankδ⟩ := ZF.v_exists_l I Z rδ.isCardinal.1
  obtain_dep ⟨B,R,early⟩ := lcoll_on_exists_l Z ω κ δ
  obtain_dep ⟨O,b₀,em,b₀B,_⟩ := lcoll_on_order_l Z early
  have top_eq {x} (h : ∀ y, ¬ M.mem y x) : x = b :=
    Z.1.eq_of_same_members _ _ fun y => ⟨fun a => (h y a).elim,fun a => (empty y a).elim⟩
  have bB : M.mem b B := top_eq em ▸ b₀B
  have bn : b ≠ B := fun e => KP.mem_irrefl_d K B (e ▸ bB)
  refine_pack ⟨δ,δη,κδ,νδ,rδ,sδ,B,R,early,?_⟩
  intro n nω U nU
  obtain_dep ⟨α,U₀,αE,uE,cut,nice,nα,names,values⟩ := pred B R early n U nω nU
  refine_pack ⟨α,U₀,uE,αE,nice,nα,cut.2,fun β βδ τ entry => names β τ βδ entry,?_,?_⟩
  · let ρ : Env M 2 := ⟨Surface.sp_cons k (fun _ => α),fun _ => k⟩
    have nk := check_name_l M (check_range_l M Z) bB ck
    exact forces_countable_l O Z enum onto co_predense_body_m co_predense_closed_l ρ
      (Fin.cases nk (fun _ => nα)) bB bn (fun G g bg ξ vs => by
        obtain_dep ⟨e,hv,he,hi⟩ := check_map_l O Z g bg
        have eq : ξ.bound 0 = e κ := qval_unique_l (vs 0) (hv κ k ck)
        apply (ns_predense_fam_sat_l ξ (.bound 0) (.bound 1)).mpr
        change Ns_predense_fam_d (ξ.bound 0) (ξ.bound 1)
        rw [eq]
        exact values g bg e hi he hv _ (vs 1))
  · intro w cw p pB bad
    let ρ : Env M 3 := ⟨Surface.sp_cons w (Surface.sp_cons k (fun _ => α)),fun _ => w⟩
    have bad₀ : Forces_d M B R B co_bad_row_body_m (co_bad_row_env_l w k α) p :=
      (forces_env_l (B := B) (R := R) (z := B) Z.1 co_bad_row_body_m co_bad_row_closed_l
        ρ (co_bad_row_env_l w k α) (fun _ => rfl) p).mp bad
    obtain_dep ⟨θ,γ,y,t,H,Vγ,Vt,C,J,P₀,Q₀,δθ,θγ,γy,yt,tχ,rankθ,rankγ,rankt,rθ,sθ,_,_,mid,bound,hit⟩ :=
      budget
    obtain_dep ⟨μ,s,a,σ,r,q,β,τ,nμ,ns,μV,sV,_,na,_,nσ,rp,cat,proj,βy,βτ,τV,nτ,qr,int⟩ :=
      hit B R early n U α p w nω nU cw nα pB bad₀
    have oχ := oη.mem χη
    have yχ := oχ.transitive t tχ y yt
    have γχ := oχ.transitive y yχ γ γy
    have βχ := oχ.transitive y yχ β βy
    have γη := oη.transitive χ χη γ γχ
    have θη := oη.transitive γ γη θ θγ
    have tL := rL.isCardinal.1.transitive χ χL t tχ
    have τL := ZF.v_mono_l I Z rankt rankL (rL.isCardinal.1.transitive.memberSubset tL) τ τV
    have βL := rL.isCardinal.1.transitive χ χL β βχ
    obtain_dep ⟨_,α',_,eα,align⟩ := move n U U₀ α nω nU uE cut αE nice
    have row := (align β τ βL τL).2 βτ
    obtain_dep ⟨_,bP,emp,bP₀,_⟩ := lcoll_on_order_l Z bound
    have bP₀' : M.mem b P₀ := top_eq emp ▸ bP₀
    obtain_dep ⟨_,b₁,emp₁,b₁C,_⟩ := lcoll_on_order_l Z mid
    have bC : M.mem b C := top_eq emp₁ ▸ b₁C
    exact co_woodin_bad_master_false_l CM enum onto hw hκ wκ κδ δθ θγ γχ χL δη rδ sδ rθ sθ rη sη
      rL.isLimitOrdinal rankL rank rankδ rankθ strong early mid bound empty cw ck
      (ZF.v_mem_l I Z rankθ rank θη)
      (ZF.v_mono_l I Z rankγ rank (oη.transitive.memberSubset γη) μ μV)
      (ZF.v_mono_l I Z rankγ rank (oη.transitive.memberSubset γη) s sV)
      αE nμ ns nα na (lcoll_nice_sub_name_l Z bC nσ) (lcoll_nice_sub_name_l Z bP₀' nτ)
      rp.1 cat proj qr int τL eα row

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Co_safe_input_d / co_safe_input_m (ω κ η E P Q b k A ν) in M using J, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ,ω) ∧ woodin_sat_l(η) ∧
    V_d(η,E) ∧ ν ∈ η ∧ lcoll_on_sat_l(ω,κ,η,P,Q) ∧ (∀ x, ¬ x ∈ b) ∧
    Check_d(b,κ,k) ∧ Ns_nice_array_d(ω,κ,η,E,b,P,Q,A)⟫

/-- 任意背景 ZFC 模型中，从 Woodin 与实际 nice 阵列取得同一个安全首段。
    只反射原有限资料与结论，两个泛型和整个强超幂的选择均在可数反射模型内完成。 -/
theorem co_lcoll_woodin_semiproper_l {ω κ η E P Q b k A ν : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η)
    (rank : V_d I η E) (nη : M.mem ν η) (col : Lcoll_d I ω κ η P Q)
    (empty : ∀ x, ¬ M.mem x b) (ck : Check_d M b κ k)
    (array : Ns_nice_array_d I ω κ η E b P Q A) :
    Co_safe_window_d I ω κ η E b k A ν := by
  let ρ : Env M 10 := ⟨fun i => [ω,κ,η,E,P,Q,b,k,A,ν].get i,fun _ => b⟩
  let φ : Formula 1 10 := co_safe_input_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  let ψ : Formula 1 10 := co_safe_window_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have φc : φ.FreeClosed := co_safe_input_m_freeClosed _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have ψc : ψ.FreeClosed := co_safe_window_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have src : Formula.satisfies ρ φ := (co_safe_input_sat_l I Z.1 ρ (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).mpr
    ⟨hw,hκ,wd,rank,nη,col,empty,ck,array⟩
  obtain_dep ⟨N,ne,theory,σ,move,enum,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have CN := (theory ZFC).mpr CM
  let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))
  obtain_dep ⟨hw',hk',wd',rk',hν',col',empty',ck',array'⟩ := (co_safe_input_sat_l J ne σ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9)).mp ((move φ φc).mp src)
  have dst : Formula.satisfies σ ψ := (co_safe_window_sat_l J ne σ (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).mpr
    (co_safe_window_countable_l CN enum onto hw' hk' wd' rk' hν' col' empty' ck' array')
  exact (co_safe_window_sat_l I Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9)).mp ((move ψ ψc).mpr dst)

/-- 在实际首段泛型中，安全窗口的规范名称逐行给出预稠密的半适当族，
    且它的所有成员都来自原行在首段内的同一份名称。 -/
theorem co_safe_row_value_l {ω κ b k δ E B R U t : M.Domain}
    (safe : Co_safe_name_d I ω κ b k δ E B R U t)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (ck : Check_d M b κ k)
    (e : M.Domain → (extension_l M Z B R B G).Domain)
    (ev : ∀ x t, Check_d M b x t → Qval_d M B R B G t (e x)) :
    let F := extension_l M Z B R B G
    ∃ Y : F.Domain, Qval_d M B R B G t Y ∧ Ns_predense_fam_d (e κ) Y ∧
      Sp_semiproper_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e ω) (e κ) Y ∧
      ∀ x, F.mem x Y ↔ ∃ β τ, M.mem β δ ∧ Rd_entry_d β τ U ∧ Qval_d M B R B G τ x := by
  intro F
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨V,_,_,nice,nt,cut,_,pd,nb⟩ := safe
  obtain_dep ⟨Y,vY⟩ := name_value_l (R := R) (z := B) (U := G) nt
  have vk := ev κ k ck
  let ρ : Env M 2 := ⟨Surface.sp_cons k (fun _ => t),fun _ => k⟩
  let ξ : Env F 2 := ⟨Fin.cases (e κ) (fun _ => Y),fun _ => e κ⟩
  have good : Ns_predense_fam_d (e κ) Y := (ns_predense_fam_sat_l ξ (.bound 0) (.bound 1)).mp
    ((forcing_closed_truth_l Z O g co_predense_body_m co_predense_closed_l
      ρ ξ (Fin.cases vk (fun _ => vY))).mp ⟨b,bg,pd⟩)
  have semiproper : Sp_semiproper_d J (e ω) (e κ) Y := by
    apply Classical.byContradiction
    intro neg
    obtain_dep ⟨w,cw,_,_⟩ := zf_check_l M Z (g.proper b bg).1 ω
    let ρ : Env M 3 := ⟨Surface.sp_cons w (Surface.sp_cons k (fun _ => t)),fun _ => w⟩
    let ξ := co_bad_row_env_l (e ω) (e κ) Y
    have h : Formula.satisfies ξ co_bad_row_body_m :=
      (co_bad_row_sat_l J ZE.1 ξ (.bound 0) (.bound 1) (.bound 2)).mpr ⟨good.1,neg⟩
    obtain_dep ⟨p,pg,pf⟩ := (forcing_closed_truth_l Z O g co_bad_row_body_m co_bad_row_closed_l
      ρ ξ (Fin.cases (ev ω w cw) (Fin.cases vk (fun _ => vY)))).mpr h
    exact nb w cw p (g.proper p pg).1 pf
  refine ⟨Y,vY,good,semiproper,fun x => ?_⟩
  refine (ns_nice_fam_name_val_l O Z g bg nice vY x).trans
    (exists_congr fun β => exists_congr fun τ => ?_)
  constructor
  · rintro ⟨βδ,h,v⟩
    exact ⟨βδ,((cut β τ).mp h).2,v⟩
  · rintro ⟨βδ,h,v⟩
    exact ⟨βδ,(cut β τ).mpr ⟨βδ,h⟩,v⟩

end YesMetaZFC.SetTheory.Pmax
