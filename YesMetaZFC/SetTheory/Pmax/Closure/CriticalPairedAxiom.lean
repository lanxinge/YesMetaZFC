import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalPartition
import YesMetaZFC.SetTheory.Pmax.Closure.GenericIdealTrace
import YesMetaZFC.SetTheory.Pmax.Closure.HereditaryWellOrder
import YesMetaZFC.SetTheory.Pmax.Closure.GenericHistoryRecovery

/-! # 实际 Pmax 扩张的规范函数比较公理 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z

/-- (E4) 在同一个真实扩张中成立。右侧只需一个与给定集合不交的正集。 -/
theorem co_pmax_canonical_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    ∃ w k z₀ B R : (N).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      ∀ G, Generic_d N B R B G →
        let E := extension_l N W B R B G
        ∃ ZE : E.Models ZF, ∃ j : (N).Domain → E.Domain, ∃ A NS,
          Function.Injective j ∧ (∀ a y, E.mem y (j a) ↔ ∃ x, (N).mem x a ∧ j x = y) ∧
          (∀ a, Gval_d N B R B G a (j a)) ∧ E.MemberSubset A (j k) ∧ Ns_ideal_d (j k) NS ∧
          (∀ a b c, E.MemberSubset a (j k) → Id_pos_d (j k) NS b → Id_pos_d (j k) NS c →
            Cl_pair_disjoint_d b c → Cl_canonical_agreement_d (ZF.modelsKP ZE) (j k) a b) ∧
          ∃ P μ f H g, E.IsPowerSetOf P (j k) ∧ E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) μ (j k) ∧
            E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZE)) f P μ ∧ H_d (kp_pair_l (ZF.modelsKP ZE)) μ H ∧
            E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZE)) g H μ ∧
            (∀ p, (N).mem p B → (G p ↔ Cl_end_certificate_d ZE (j w) (j k) (j z₀) (j p) μ A NS)) := by
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,inner,generic⟩ := co_pmax_generic_ideal_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  obtain_dep ⟨w',k',z',B',R',ew',ek',ez',ow,_,inner',outer⟩ := co_pmax_lr_l CM wf hw zero hΩ
  have eqw : w' = w := Subtype.ext (ew'.trans ew.symm)
  have eqk : k' = k := Subtype.ext (ek'.trans ek.symm)
  have eqz : z' = z₀ := Subtype.ext (ez'.trans ez.symm)
  subst w' k' z'
  obtain_dep ⟨eB,eR⟩ := co_generic_poset_eq_l W inner inner'
  subst B' R'
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ hx => Subtype.ext hx
  have ef := lr_inclusion_full_l Z
  have mem {x y : (N).Domain} := image_member_l e ei ef (a := x) (b := y)
  have zeroN y (hy : (N).mem y z₀) : False := zero (e y) (ez ▸ mem.mpr hy)
  have hω : M.IsOmega (e w) := by simpa only [e,ew] using hw
  have hκ : M.IsHartogsNumber I (e k) (e w) := by simpa only [e,ew,ek] using hΩ
  obtain_dep ⟨_,_,_,_,_,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have cover x (hx : Hmem_d I (e k) x) : ∃ a, e a = x := ((hc x).mp (show _ from ek ▸ hx)).imp fun _ h => h.1
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,inner,fun G gen => ?_⟩
  dsimp only
  let E := extension_l N W B R B G
  obtain_dep ⟨ZE,j,A,NS,ji,jf,gv,ωE,hκE,reg,ns,roots,values,_,trace,ν,hν,capture⟩ := generic G gen
  let kN := ZF.modelsKP W
  let kE := ZF.modelsKP ZE
  let iE := kp_pair_l kE
  suffices agree : ∀ a b c, E.MemberSubset a (j k) → Id_pos_d (j k) NS b → Id_pos_d (j k) NS c →
      Cl_pair_disjoint_d b c → Cl_canonical_agreement_d kE (j k) a b by
    have wk : (N).mem w k := mem.mp (show M.mem w.val k.val by
      simpa only [ew,ek] using cl_omega_below_hartogs_l (ZF.modelsKP Z) hw hΩ)
    have wE := (image_member_l j ji jf).mpr wk
    obtain_dep ⟨p,gp⟩ := gen.inhabited
    obtain ⟨S⟩ := (inner.carrier p).mp (gen.proper p gp).1
    obtain_dep ⟨T,Q,F,H,u,Y,root⟩ := roots p gp S
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,trY,sm,cone,_,zu,ku,_,_,_⟩ := root.terminal
    have src := image_smem_l j ji jf kN kE S.src
    have map := cone.elementary _ _ _ _ _ zu root.history.first src.1
    have aΩ := (map.subset_l ZE ωE (image_transitive_l j jf S.transitive) trY src sm root.parameter ku).mp
      ((image_subset_iff_l j ji jf).mpr (cl_condition_parameter_subset_l W S))
    obtain_dep ⟨J,jJ,tr⟩ := trace p gp S T Q F H u Y root
    obtain_dep ⟨F',U,V,bp,cp,dis,family,pos,sep⟩ := cl_generic_ulam_l W ZE ji jf ow ωE wE S root jJ tr
    obtain_dep ⟨Pow,pow⟩ := ZF.exists_powerSet ZE (j k)
    obtain_dep ⟨μ,f,ord,fn⟩ := cl_canonical_powerset_l ZE ωE wE reg ns pow bp cp dis family pos sep (fun a => agree a U V)
    obtain_dep ⟨H,hH⟩ := ZF.h_exists_l iE ZE (ord.isCardinal ZE iE)
    obtain_dep ⟨g,hg⟩ := cl_hsmall_wellorder_l ZE ωE hκE ord pow fn hH
    have eqμ : ν = μ := ZE.1.eq_of_same_members _ _ fun a =>
      ⟨fun ha => ((hν.2 a (hν.1.mem ha)).trans (ord.2 a (hν.1.mem ha)).symm).mp ha,
        fun ha => ((ord.2 a (ord.1.mem ha)).trans (hν.2 a (ord.1.mem ha)).symm).mp ha⟩
    obtain ⟨i₀,idk⟩ := ZF.exists_identityBijection ZE iE (j k)
    have kμ := (ord.2 (j k) hκE.1).mpr ⟨i₀,idk.1⟩
    have wμ := ord.1.transitive (j k) kμ (j w) wE
    have lim := ZF.infiniteCardinal_isLimitOrdinal ZE iE ωE (ZF.omega_cardinal_l iE ZE ωE)
      ⟨ord.isCardinal ZE iE,ZF.exists_inclusionInjection ZE iE (ord.1.transitive (j w) wμ)⟩
    have wfN : WellFounded (N).mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
    refine_pack ⟨ZE,j,A,NS,ji,jf,gv,aΩ,ns,agree,Pow,μ,f,H,g,pow,ord,fn,hH,hg,fun p pB => ?_⟩
    obtain ⟨P⟩ := (inner.carrier p).mp pB
    exact cl_end_certificate_iff_l W ZE ji jf wfN ow zeroN ωE hκE lim kμ hH hg inner gen roots
      (fun x hx => by
        obtain_dep ⟨q,gq,Q,a,_,T,Q₀,F,H,u,Y,h,edge⟩ := capture x (eqμ.symm ▸ hx)
        exact_pack ⟨q,gq,Q,a.val,T,Q₀,F,H,u,Y,h,edge⟩) trace P
  intro a b c as bs cs dis
  have lift {p q : (N).Domain} (P : Co_pmax_condition_d W w k z₀ p) (Q : Co_pmax_condition_d W w k z₀ q)
      (gq : G q) (pq : Co_pmax_lt_d W P Q)
      {T D F H u Y T' D' F' H' u' Y' : E.Domain}
      (hP : Co_generic_root_d W ZE j G A P T D F H u Y)
      (hQ : Co_generic_root_d W ZE j G A Q T' D' F' H' u' Y')
      {X : (N).Domain} {x : E.Domain} (hx : Rd_entry_d (j X) x u) :
      ∃ X', (N).mem X' Q.D ∧ Rd_entry_d (j X') x u' := by
    obtain_dep ⟨t,arc⟩ := hP.archives q Q pq
    obtain_dep ⟨_,_,comp,_,_⟩ := co_generic_root_compare_l W ZE CM e ei ef j ji jf wf ow hω ωE hκ zeroN cover P Q gq pq hP hQ arc
    obtain_dep ⟨y,xy,yx⟩ := (comp.2 _ _).mp hx
    obtain_dep ⟨X₀,X',edge,_,rfl⟩ := cl_image_entry_pull_l kE kN j ji jf xy
    obtain_dep ⟨D,tag,own,_,_⟩ := arc
    have qD : D = Q.D := congrFun (rt_tuple_inj_l tag Q.code) 0
    exact ⟨X',(rd_entry_transitive_l Q.transitive (qD ▸ own 14) edge).2,yx⟩
  obtain_dep ⟨p,U,gp,P,uP,T₀,D₀,F₀,H₀,u₀,Y₀,hP,ua₀⟩ := values a as
  obtain_dep ⟨q,V,gq,Q,vQ,T₁,D₁,F₁,H₁,u₁,Y₁,hQ,vb₁⟩ := values b bs.1
  obtain_dep ⟨r,C,gr,S,cS,T₂,D₂,F₂,H₂,u₂,Y₂,hS,cc₂⟩ := values c cs.1
  obtain_dep ⟨l,gl,L,pl,ql⟩ := hP.directed p q gp gq P Q
  obtain_dep ⟨T₃,D₃,F₃,H₃,u₃,Y₃,hL⟩ := roots l gl L
  obtain_dep ⟨s,gs,S',ls,rs⟩ := hL.directed l r gl gr L S
  obtain_dep ⟨T₄,D₄,F₄,H₄,u₄,Y₄,h⟩ := roots s gs S'
  obtain_dep ⟨U₁,_,ua₁⟩ := lift P L gl pl hP hL ua₀
  obtain_dep ⟨V₁,_,vb₃⟩ := lift Q L gl ql hQ hL vb₁
  obtain_dep ⟨U₂,uS,ua⟩ := lift L S' gs ls hL h ua₁
  obtain_dep ⟨V₂,vS,vb⟩ := lift L S' gs ls hL h vb₃
  obtain_dep ⟨C₂,cS',cc⟩ := lift S S' gs rs hS h cc₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,tr,sm,cone,_,zu,ku,_,_,_⟩ := h.terminal
  have src := image_smem_l j ji jf kN kE S'.src
  have map := cone.elementary _ _ _ _ _ zu h.history.first src.1
  obtain_dep ⟨J,jJ,trJ⟩ := trace s gs S' T₄ D₄ F₄ H₄ u₄ Y₄ h
  have sub {X : (N).Domain} {x : E.Domain} (xx : Rd_entry_d (j X) x u₄) (hx : E.MemberSubset x (j k)) :
      M.MemberSubset X.val S'.k.val.val :=
    (image_subset_iff_l e ei ef).mpr ((image_subset_iff_l j ji jf).mp
      ((map.subset_l ZE ωE (image_transitive_l j jf S'.transitive) tr src sm xx ku).mpr hx))
  have pos {X : (N).Domain} {x : E.Domain} (xx : Rd_entry_d (j X) x u₄) (hx : Id_pos_d (j k) NS x) :
      Id_pos_d S'.k.val.val S'.J.val.val X.val := ⟨sub xx hx.1,fun hJ =>
    hx.2 (trJ.1 x ((map.member_l iE ZE ωE src sm xx jJ).mp ((image_member_l j ji jf).mpr (mem.mp hJ)))).2⟩
  let ρ : Env N 2 := ⟨Fin.cases V₂ (fun _ => C₂),fun _ => V₂⟩
  let η : Env E 2 := ⟨Fin.cases b (fun _ => c),fun _ => b⟩
  let φ := cl_pair_disjoint_m (.bound (0 : Fin 2)) (.bound 1)
  have δ : φ.IsDelta0 := .forallMem _ (.neg (.mem ..))
  have hv := smap_delta_l iE ZE ωE (image_transitive_l j jf S'.transitive) tr src sm map φ
    (cl_pair_disjoint_m_freeClosed _ _ rfl rfl) δ (image_env_l j ρ) η (Fin.cases vb fun _ => cc)
  have dis' : Cl_pair_disjoint_d V₂.val C₂.val :=
    (cl_pair_disjoint_sat_l (image_env_l e ρ) ..).mp ((delta0_image_l e ei ef δ ρ).mp
      ((delta0_image_l j ji jf δ ρ).mpr (hv.mpr ((cl_pair_disjoint_sat_l η ..).mpr dis))))
  have emptyL : La_d K₀ z := la_ordinal_l K₀ (ZF.models_kpi_l Z) tc.1 (Structure.IsOrdinal.of_no_members zero)
  exact cl_paired_generic_lr_l ZE CM hw wf hΩ hΛ wΛ cof Λm meas baire tc emptyL
    (fun x hx => (zero x hx).elim) zero ew ek ez inner outer gen gs ji jf ωE roots S' h uS vS cS'
    (sub ua as) (pos vb bs) (pos cc cs) dis' ua vb

end YesMetaZFC.SetTheory.Pmax
