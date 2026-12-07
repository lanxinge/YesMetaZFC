import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullForce
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetPredense
import YesMetaZFC.SetTheory.Pmax.Prep.LevyChainCond
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep

/-! # 坏壳投影的第三类地面预算 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (J : kpair_convention_l.Interpretation M)

/-- 壳层、投影层、原第二类条件界和第一类名称界依次落在同一不可达终点之下。 -/
set_predicate Co_bad_budget_d / co_bad_budget_m (F₀ F₂ δ ζ) in M using J, (Extensional M) :=
  ⟪Formula.satisfies_isRegularCardinal_iff(ζ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(ζ) ∧
    ∃ θ γ y t, δ ∈ θ ∧ θ ∈ γ ∧ γ ∈ y ∧ y ∈ t ∧ t ∈ ζ ∧
      Formula.satisfies_isRegularCardinal_iff(θ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(θ) ∧
      Formula.satisfies_isRegularCardinal_iff(γ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(γ) ∧
      Formula.satisfies_orderedPairMem_iff(γ,y,F₂) ∧ Formula.satisfies_orderedPairMem_iff(y,t,F₀)⟫

end

/-- 第三类统一秩界只选取三个不可达点并读取既有预算。各行和各条件共用同一个界。 -/
theorem co_bad_budget_select_l {η F₀ F₂ : M.Domain}
    (above : ∀ a, M.mem a η → ∃ b, M.mem a b ∧ M.mem b η ∧
      M.IsRegularCardinal I b ∧ M.IsStrongLimitCardinal I b)
    (f₀ : M.IsSetFunctionFromTo I F₀ η η) (f₂ : M.IsSetFunctionFromTo I F₂ η η)
    (inc₀ : ∀ a b, M.PairMember I a b F₀ → M.mem a b)
    (inc₂ : ∀ a b, M.PairMember I a b F₂ → M.mem a b) :
    ∃ F₃, M.IsSetFunctionFromTo I F₃ η η ∧
      ∀ δ ζ, M.PairMember I δ ζ F₃ → Co_bad_budget_d I F₀ F₂ δ ζ := by
  let ρ : Env M 2 := ⟨Fin.cases F₀ (fun _ => F₂),fun _ => F₀⟩
  let φ : BinarySchema 2 := {code := closedₛ co_bad_budget_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have read δ ζ : φ.denote ρ δ ζ ↔ Co_bad_budget_d I F₀ F₂ δ ζ :=
    readₛ co_bad_budget_sat_l I Z.1 ((ρ.push δ).push ζ) (.bound 2) (.bound 3) (.bound 1) .newest
  obtain_dep ⟨F₃,fn,spec⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := η) (Y := η) (fun δ hδ => by
    obtain_dep ⟨θ,δθ,θη,rθ,sθ⟩ := above δ hδ
    obtain_dep ⟨γ,θγ,γη,rγ,sγ⟩ := above θ θη
    obtain_dep ⟨y,yη,γy⟩ := f₂.2.2 γ γη
    obtain_dep ⟨t,tη,yt⟩ := f₀.2.2 y yη
    obtain_dep ⟨ζ,tζ,ζη,rζ,sζ⟩ := above t tη
    exact ⟨ζ,ζη,(read δ ζ).mpr ⟨rζ,sζ,θ,γ,y,t,δθ,θγ,inc₂ γ y γy,inc₀ y t yt,tζ,
      rθ,sθ,rγ,sγ,γy,yt⟩⟩)
  exact ⟨F₃,fn,fun δ ζ h => (read δ ζ).mp (spec δ ζ h)⟩

/-- 原首段的力迫反例在同一个地面预算内给出投影和原阵列对应行的平稳交。 -/
noncomputable def Co_bad_budget_hits_d (I₀ : kpair_convention_l.Interpretation M)
    (ω κ b k A y Vθ Vγ Vt B R C S L Q : M.Domain) : Prop :=
  ∀ n W α p w, M.mem n ω → M.PairMember I₀ n W A → Check_d M b ω w →
    Name_d M B α → M.mem p B →
    Forces_d M B R B co_bad_row_body_m (co_bad_row_env_l w k α) p →
    ∃ μ s ν σ r q β τ,
      Ng_name_d M B Vθ μ ∧ Name_d M B s ∧ M.mem μ Vγ ∧ M.mem s Vγ ∧
      Co_bad_recipe_d B R B w k μ α s ∧ Name_d M C ν ∧
      M.mem σ Vγ ∧ Lcoll_nice_sub_d M b κ C σ ∧ Below_d M C S C r p ∧
      Forces_d M B R B co_bad_catalog_s.code.erase ((co_bad_catalog_env_l w k μ α).push s) b ∧
      Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l k μ s ν σ) r ∧
      M.mem β y ∧ M.PairMember I₀ β τ W ∧ M.mem τ Vt ∧ Lcoll_nice_sub_d M b κ L τ ∧
      Below_d M L Q L q r ∧
      Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
        ⟨Fin.cases k (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q

/-- 同一第三类界内保留原投影的力迫断言，并取得实际有界偏序中的平稳交条件。
    两个预算参数是第一、第二类预算在选定坐标上的实例。 -/
private theorem co_lcoll_bad_budget_hit_l {ω κ δ θ γ y t ζ η Vθ Vγ Vt B R C S L Q P J b c A : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (κδ : M.mem κ δ)
    (δθ : M.mem δ θ) (θγ : M.mem θ γ) (γy : M.mem γ y) (yt : M.mem y t)
    (tζ : M.mem t ζ) (ζη : M.mem ζ η) (ordη : M.IsOrdinal η)
    (rθ : M.IsRegularCardinal I θ) (sθ : M.IsStrongLimitCardinal I θ) (vθ : V_d I θ Vθ)
    (rγ : M.IsRegularCardinal I γ) (sγ : M.IsStrongLimitCardinal I γ) (vγ : V_d I γ Vγ)
    (early : Lcoll_d I ω κ δ B R) (middle : Lcoll_d I ω κ γ C S)
    (bounded : Lcoll_d I ω κ ζ L Q) (whole : Lcoll_d I ω κ η P J)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (first : ∀ n W β τ Bₜ Rₜ, M.mem n ω → M.PairMember I n W A →
      M.mem β y → M.PairMember I β τ W → Lcoll_d I ω κ t Bₜ Rₜ →
      M.mem τ Vt ∧ Lcoll_nice_sub_d M b κ Bₜ τ)
    (second : ∀ n W r σ, M.mem n ω → M.PairMember I n W A →
      M.mem r C → M.mem σ Vγ → Lcoll_nice_sub_d M b κ C σ →
      Forces_d M P J P (oc_stationary_m (.bound 0) (.bound 1) : Formula 1 2)
        ⟨Fin.cases c (fun _ => σ),fun _ => P⟩ r →
      ∃ q β τ Bᵧ Rᵧ, M.mem β y ∧ M.PairMember I β τ W ∧ Lcoll_d I ω κ y Bᵧ Rᵧ ∧
        M.mem q Bᵧ ∧ Below_d M P J P q r ∧
        Forces_d M P J P (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
          ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => P⟩ q)
    : Co_bad_budget_hits_d I ω κ b c A y Vθ Vγ Vt B R C S L Q := by
  let O := (lcoll_on_order_l Z middle).1
  let OL := (lcoll_on_order_l Z bounded).1
  let OP := (lcoll_on_order_l Z whole).1
  let K := ZF.modelsKP Z
  have ordζ := ordη.mem ζη
  have yζ := ordζ.transitive t tζ y yt
  have γζ := ordζ.transitive y yζ γ γy
  have γη := ordη.transitive ζ ζη γ γζ
  have inL := lcoll_on_sub_l K (ordζ.transitive.memberSubset γζ) middle bounded
  have inP := lcoll_on_sub_l K (ordη.transitive.memberSubset ζη) bounded whole
  have top_eq {a} (ha : ∀ x, ¬ M.mem x a) : a = b := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (ha x h).elim,fun h => (empty x h).elim⟩
  obtain_dep ⟨_,bγ,ebγ,bγC,_⟩ := lcoll_on_order_l Z middle
  obtain_dep ⟨_,bP,ebP,_,tP⟩ := lcoll_on_order_l Z whole
  have bC : M.mem b C := top_eq ebγ ▸ bγC
  have topP : ∀ q, M.mem q P → Entry_d M q b J := top_eq ebP ▸ tP
  intro n W α p w nω nW cw nα pB neg
  obtain_dep ⟨μ,s,ν,σ,r,nμ,ns,μV,sV,recipe,nν,σV,nice,rp,forceD,exactProj,stat⟩ :=
    co_lcoll_bad_proj_ground_l CM hw hκ κδ δθ θγ rθ sθ rγ sγ vθ vγ early middle empty cw check nα pB neg
  let φ : Formula 1 2 := oc_stationary_m (.bound 0) (.bound 1)
  let ρs : Env M 2 := ⟨Surface.sp_cons c (fun _ => σ),fun _ => C⟩
  let ρs' : Env M 2 := ⟨Fin.cases c (fun _ => σ),fun _ => C⟩
  have stat' : Forces_d M C S C φ ρs' r :=
    (forces_env_l (B := C) (R := S) (z := C) Z.1 φ (oc_stationary_m_freeClosed _ _ rfl rfl)
      ρs ρs' (fun _ => rfl) r).mp stat
  have statη := lcoll_force_stat_up_l CM hw hκ (ordη.transitive.memberSubset γη) rγ.isCardinal.1 middle whole
    O OP empty bC topP check rp.1 rp.2.1 nice stat'
  obtain_dep ⟨q,β,τ,Bᵧ,Rᵧ,βy,βτ,coly,qy,qr,hit⟩ := second n W r σ nω nW rp.1 σV nice statη
  obtain_dep ⟨Bₜ,Rₜ,colt⟩ := lcoll_on_exists_l Z ω κ t
  obtain ⟨τV,nt⟩ := first n W β τ Bₜ Rₜ nω nW βy βτ colt
  have σL := lcoll_on_sub_nice_l K inL.1 nice
  have τL := lcoll_on_sub_nice_l K (lcoll_on_sub_l K (ordζ.transitive.memberSubset tζ) colt bounded).1 nt
  have qL := (lcoll_on_sub_l K (ordζ.transitive.memberSubset yζ) coly bounded).1 q qy
  have qn : q ≠ L := fun h => KP.mem_irrefl_d K L (h ▸ qL)
  have qrL := (inP.2.1 q r).mpr ⟨qL,inL.1 r rp.1,qr.2.2⟩
  have hitL := lcoll_force_inter_down_l CM hw hκ (ordη.transitive.memberSubset ζη) ordζ bounded whole OL OP
    empty (inL.1 b bC) topP check qL qn σL τL hit
  refine_pack ⟨μ,s,ν,σ,r,q,β,τ,nμ,ns,μV,sV,recipe,nν,σV,nice,rp,?_,?_,βy,βτ,τV,τL,⟨qL,qn,qrL⟩,hitL⟩
  · let ρd : Env M 5 := ⟨Surface.sp_cons s (Surface.sp_cons w (Surface.sp_cons c
      (Surface.sp_cons μ (fun _ => α)))),fun _ => μ⟩
    exact (forces_env_l (B := B) (R := R) (z := B) Z.1 co_bad_catalog_s.code.erase co_bad_catalog_s.code.closed
      ((co_bad_catalog_env_l w c μ α).push s) ρd (fun i => Fin.cases rfl (fun _ => rfl) i) b).mpr forceD
  · let ρp : Env M 5 := ⟨Surface.sp_cons c (Surface.sp_cons μ (Surface.sp_cons s
      (Surface.sp_cons ν (fun _ => σ)))),fun _ => c⟩
    exact (forces_env_l (B := C) (R := S) (z := C) Z.1 co_bad_proj_m co_bad_proj_closed_l
      (co_bad_proj_env_l c μ s ν σ) ρp (fun _ => rfl) r).mpr exactProj

/-- 给定首段与第三类预算值，固定一组对所有力迫反例通用的中段偏序。 -/
noncomputable def Co_lcoll_bad_budget_window_d (I₀ : kpair_convention_l.Interpretation M)
    (ω κ A b c δ ζ : M.Domain) : Prop :=
  ∃ θ γ y t Vθ Vγ Vt C S L Q,
    M.mem δ θ ∧ M.mem θ γ ∧ M.mem γ y ∧ M.mem y t ∧ M.mem t ζ ∧
    V_d I₀ θ Vθ ∧ V_d I₀ γ Vγ ∧ V_d I₀ t Vt ∧
    M.IsRegularCardinal I₀ θ ∧ M.IsStrongLimitCardinal I₀ θ ∧
    M.IsRegularCardinal I₀ ζ ∧ M.IsStrongLimitCardinal I₀ ζ ∧
    Lcoll_d I₀ ω κ γ C S ∧ Lcoll_d I₀ ω κ ζ L Q ∧
    ∀ B R, Lcoll_d I₀ ω κ δ B R →
      Co_bad_budget_hits_d I₀ ω κ b c A y Vθ Vγ Vt B R C S L Q

/-- 在封闭的首段中，每个原阵列行有自己的准确截断名称，且其值见证预稠密性。 -/
noncomputable def Co_lcoll_predense_window_d (ω κ A b δ V : M.Domain) : Prop :=
  ∀ B R, Lcoll_d I ω κ δ B R →
    ∀ n W, M.mem n ω → M.PairMember I n W A →
      ∃ α U, M.mem α V ∧ M.mem U V ∧ M.IsRestrictionOf I U W δ ∧
        Ns_nice_fam_name_d M b δ U α ∧ Name_d M B α ∧
        (∀ ξ τ, M.mem ξ δ → Entry_d M ξ τ W → Lcoll_nice_sub_d M b κ B τ) ∧
        ∀ {G : M.Domain → Prop}, Generic_d M B R B G → G b →
          let E := extension_l M Z B R B G
          ∀ (e : M.Domain → E.Domain), Function.Injective e →
            (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
            (∀ a s, Check_d M b a s → Qval_d M B R B G s (e a)) →
            ∀ X, Qval_d M B R B G α X → Ns_predense_fam_d (e κ) X

/-- 从同一实际阵列选择三类预算。前两类控制首段预稠密性，第三类给出地面反例见证。 -/
theorem co_lcoll_bad_budget_l {ω κ η V P J b c A : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η)
    (rank : V_d I η V) (whole : Lcoll_d I ω κ η P J) (empty : ∀ x, ¬ M.mem x b)
    (check : Check_d M b κ c) (array : Ns_nice_array_d I ω κ η V b P J A) :
    ∃ F₀ F₂ F₃, M.IsSetFunctionFromTo I F₀ η η ∧ M.IsSetFunctionFromTo I F₂ η η ∧
      M.IsSetFunctionFromTo I F₃ η η ∧
      (∀ δ, M.mem κ δ → M.mem δ η → M.IsRegularCardinal I δ → M.IsStrongLimitCardinal I δ →
        (∀ ξ y, M.mem ξ δ → (M.PairMember I ξ y F₀ ∨ M.PairMember I ξ y F₂) → M.mem y δ) →
        Co_lcoll_predense_window_d CM ω κ A b δ V) ∧
      ∀ δ ζ, M.PairMember I δ ζ F₃ → M.mem κ δ → Co_lcoll_bad_budget_window_d I ω κ A b c δ ζ := by
  obtain_dep ⟨wη,rη,sη,_,wκ,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  have oη := rη.isCardinal.1
  obtain_dep ⟨O,b',em,b'P,top'⟩ := lcoll_on_order_l Z whole
  have eq : b' = b := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (em x h).elim,fun h => (empty x h).elim⟩
  obtain_dep ⟨F₀,f₀,spec₀⟩ := ns_array_closure_fn_l CM wη κη rη rank whole array
  obtain_dep ⟨F₂,f₂,spec₂⟩ := budget_predense_step_l CM hw wη hκ κη rη sη rank whole O empty
    (eq ▸ b'P) (eq ▸ top') check array
  obtain_dep ⟨F₃,f₃,spec₃⟩ := co_bad_budget_select_l CM
    (fun a aη => by
      obtain_dep ⟨d,ad,dη,_,r,s⟩ := woodin_inaccessible_above_l I CM hw wd aη
      exact ⟨d,ad,dη,r,s⟩)
    f₀ f₂ (fun a b h => (spec₀ a (f₀.input_mem_of_pairMember h) b h).2.1)
    (fun a b h => (spec₂ a b h).1)
  refine_pack ⟨F₀,F₂,F₃,f₀,f₂,f₃,?_,?_⟩
  · intro δ κδ δη rδ sδ closed B R early n W nω nW
    obtain ⟨Vδ,vδ⟩ := ZF.v_exists_l I Z rδ.isCardinal.1
    obtain_dep ⟨Oδ,b₀,emp,b₀B,_⟩ := lcoll_on_order_l Z early
    have e : b₀ = b := Z.1.eq_of_same_members _ _ fun x =>
      ⟨fun h => (emp x h).elim,fun h => (empty x h).elim⟩
    have wδ := rδ.isCardinal.1.transitive κ κδ ω wκ
    obtain_dep ⟨α,fam,nα,nice,read⟩ := ns_predense_at_closed_inacc_l CM hw wδ
      wη hκ κδ κη δη rδ sδ rη sη rank vδ whole early O Oδ empty (e ▸ b₀B) (eq ▸ top') check array f₀
      (fun ξ y h => spec₀ ξ (f₀.input_mem_of_pairMember h) y h)
      (fun ξ y hx h => closed ξ y hx (.inl h)) f₂ spec₂
      (fun ξ y hx h => closed ξ y hx (.inr h)) nω nW
    have names {β τ} (βδ : M.mem β δ) (h : Rd_entry_d β τ W) : M.mem τ Vδ := by
      obtain_dep ⟨ξ,ξδ,βξ⟩ := rδ.isLimitOrdinal.2.2 β βδ
      have ξη := rη.isCardinal.1.transitive δ δη ξ ξδ
      obtain_dep ⟨t,_,edge⟩ := f₀.2.2 ξ ξη
      have tδ := closed ξ t ξδ (.inl edge)
      obtain_dep ⟨Vt,vt⟩ := ZF.v_exists_l I Z (rδ.isCardinal.1.mem tδ)
      obtain_dep ⟨C,S,col⟩ := lcoll_on_exists_l Z ω κ t
      have bound := (spec₀ ξ ξη t edge).2.2 n W β τ nω nW βξ h Vt C S vt col
      exact ZF.v_mono_l I Z vt vδ (rδ.isCardinal.1.transitive.memberSubset tδ) τ bound.1
    have VδV := ZF.v_mem_l I Z vδ rank δη
    obtain_dep ⟨U,restrict⟩ := ZF.exists_restriction Z I W δ
    have UV := v_relation_mem_l I rank rη.isLimitOrdinal VδV (F := U) (fun p hp => by
      obtain_dep ⟨ξ,τ,pair⟩ := restrict.1 p hp
      obtain ⟨ξδ,ξτ⟩ := (restrict.2 ξ τ).mp ⟨p,pair,hp⟩
      exact ⟨ξ,ZF.v_ordinal_mem_l I Z vδ ξδ,τ,names ξδ ξτ,pair⟩)
    obtain_dep ⟨o,emp',oω⟩ := hw.1.1
    have bo : b = o := Z.1.eq_of_same_members _ _ fun x =>
      ⟨fun h => (empty x h).elim,fun h => (emp' x h).elim⟩
    have bVδ : M.mem b Vδ := bo.symm ▸ ZF.v_ordinal_mem_l I Z vδ (rδ.isCardinal.1.transitive ω wδ o oω)
    have αV := v_relation_mem_l I rank rη.isLimitOrdinal VδV (F := α) (fun p hp => by
      obtain_dep ⟨ξ,τ,hξ,ξτ,pair⟩ := fam.1 p hp
      exact ⟨τ,names hξ ξτ,b,bVδ,pair⟩)
    exact_pack ⟨α,U,αV,UV,restrict,
      ⟨fun p hp => let ⟨ξ,τ,ξδ,ξτ,pair⟩ := fam.1 p hp
        ⟨ξ,τ,ξδ,(restrict.2 ξ τ).mpr ⟨ξδ,ξτ⟩,pair⟩,
        fun ξ τ ξδ ξτ => fam.2 ξ τ ξδ ((restrict.2 ξ τ).mp ξτ).2⟩,nα,nice,read⟩
  intro δ ζ pair κδ
  obtain_dep ⟨rζ,sζ,θ,γ,y,t,δθ,θγ,γy,yt,tζ,rθ,sθ,rγ,sγ,γF₂,yF₀⟩ := spec₃ δ ζ pair
  have ζη := f₃.output_mem_of_pairMember pair
  have tη := oη.transitive ζ ζη t tζ
  obtain ⟨Vθ,vθ⟩ := ZF.v_exists_l I Z rθ.isCardinal.1
  obtain ⟨Vγ,vγ⟩ := ZF.v_exists_l I Z rγ.isCardinal.1
  obtain_dep ⟨Vt,vt⟩ := ZF.v_exists_l I Z (oη.mem tη)
  obtain_dep ⟨C,S,middle⟩ := lcoll_on_exists_l Z ω κ γ
  obtain_dep ⟨L,Q,bounded⟩ := lcoll_on_exists_l Z ω κ ζ
  refine_pack ⟨θ,γ,y,t,Vθ,Vγ,Vt,C,S,L,Q,δθ,θγ,γy,yt,tζ,vθ,vγ,vt,rθ,sθ,rζ,sζ,middle,bounded,?_⟩
  intro B R early
  have first := (spec₀ y (f₀.input_mem_of_pairMember yF₀) t yF₀).2.2
  have second := (spec₂ γ y γF₂).2.2
  exact co_lcoll_bad_budget_hit_l CM hw hκ κδ δθ θγ γy yt tζ ζη oη rθ sθ vθ rγ sγ vγ
    early middle bounded whole empty check
    (fun n W β τ Bₜ Rₜ nω nW βy βτ col =>
      let h := first n W β τ nω nW βy βτ Vt Bₜ Rₜ vt col
      ⟨h.1,h.2.1⟩)
    (fun n W r σ nω nW => second Vγ C S n W r σ vγ middle nω nW)

end YesMetaZFC.SetTheory.Pmax
