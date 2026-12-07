import YesMetaZFC.SetTheory.Pmax.Closure.NameRunAbsorption
import YesMetaZFC.SetTheory.Pmax.Closure.GenericIdealNull
import YesMetaZFC.SetTheory.Pmax.Closure.GenericHereditaryValue

/-! # 实际 Pmax 扩张的泛型理想与非平稳理想 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z

/-- 同一实际扩张中，V8 覆盖全部 Ω 子集，V10–V11 识别真实 NS，V12 覆盖遗传大小至多 Ω 的对象。 -/
theorem co_pmax_generic_ideal_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    ∃ w k z₀ B R : (N).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      ∀ G, Generic_d N B R B G →
        let E := extension_l N W B R B G
        ∃ ZE : E.Models ZF, ∃ j : (N).Domain → E.Domain, ∃ A NS,
          Function.Injective j ∧ (∀ a y, E.mem y (j a) ↔ ∃ x, (N).mem x a ∧ j x = y) ∧
          (∀ a, Gval_d N B R B G a (j a)) ∧ E.IsOmega (j w) ∧
          E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) (j k) (j w) ∧
          E.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (j k) ∧ Ns_ideal_d (j k) NS ∧
          (∀ q, G q → ∀ P : Co_pmax_condition_d W w k z₀ q,
            ∃ T Q F H u Y, Co_generic_root_d W ZE j G A P T Q F H u Y) ∧
          (∀ y, E.MemberSubset y (j k) →
            ∃ q b, G q ∧ ∃ P : Co_pmax_condition_d W w k z₀ q, (N).mem b P.D ∧
              ∃ T Q F H u Y, Co_generic_root_d W ZE j G A P T Q F H u Y ∧ Rd_entry_d (j b) y u) ∧
          (∀ V, E.mem V NS ↔ ∃ q, G q ∧ ∃ P : Co_pmax_condition_d W w k z₀ q,
            ∃ T Q F H u Y J, Co_generic_root_d W ZE j G A P T Q F H u Y ∧
              Rd_entry_d (j P.J.val) J u ∧ E.mem V J) ∧
          (∀ q, G q → ∀ (P : Co_pmax_condition_d W w k z₀ q) T Q F H u Y,
            Co_generic_root_d W ZE j G A P T Q F H u Y →
              ∃ J, Rd_entry_d (j P.J.val) J u ∧ Co_ns_trace0_d J Y NS) ∧
          ∃ μ, E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) μ (j k) ∧
            ∀ x, Hmem_d (kp_pair_l (ZF.modelsKP ZE)) μ x →
              ∃ q, G q ∧ ∃ P : Co_pmax_condition_d W w k z₀ q,
                ∃ a : (smdl_structure_l (kp_pair_l (ZF.modelsKP W)) (R := P.R) P.src.1.2.1).Domain,
                  Cl_hsmall_d P.kpD P.k a ∧ ∃ T Q F H u Y,
                    Co_generic_root_d W ZE j G A P T Q F H u Y ∧ Rd_entry_d (j a.val) x u := by
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ord,value⟩ :=
    co_pmax_name_run_value_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  have mem {a b : (N).Domain} := image_member_l e ei ef (a := a) (b := b)
  have wfN : WellFounded (N).mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
  have zeroN a (az : (N).mem a z₀) : False := zero (e a) (ez ▸ mem.mpr az)
  have wk : (N).mem w k := by
    apply mem.mp
    change M.mem w.val k.val
    simpa only [ew,ek] using cl_omega_below_hartogs_l K hw hΩ
  obtain_dep ⟨w₀,k₀,eω,eΩ,nw,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have we : w₀ = w := Subtype.ext (eω.trans ew.symm)
  have ke : k₀ = k := Subtype.ext (eΩ.trans ek.symm)
  subst w₀ k₀
  have hΩ' : M.IsHartogsNumber I (e k) (e w) := by
    change M.IsHartogsNumber I k.val w.val
    simpa only [ew,ek] using hΩ
  have cover a (ha : Hmem_d I (e k) a) : ∃ b, e b = a :=
    ((hc a).mp (show Hmem_d I Ω a from ek ▸ ha)).imp fun _ h => h.1
  have hw' : M.IsOmega (e w) := by
    change M.IsOmega w.val
    simpa only [ew] using hw
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,ord,fun G gen => ?_⟩
  dsimp only
  let E := extension_l N W B R B G
  obtain_dep ⟨ZE,j,A,ji,jf,gv,ow,ok,reg,roots,values⟩ := value G gen
  obtain_dep ⟨NS,ns⟩ := ns_ideal_exists_l ZE (j k)
  have club {p} (P : Co_pmax_condition_d W w k z₀ p) {T Q F H u Y}
      (root : Co_generic_root_d W ZE j G A P T Q F H u Y) :=
    root.ideal_club_l W ZE j ji jf wfN nw ow wk zeroN reg P
  have compare {p q} (P : Co_pmax_condition_d W w k z₀ p) (Q : Co_pmax_condition_d W w k z₀ q)
      (gq : G q) (pq : Co_pmax_lt_d W P Q) {T₀ Q₀ F₀ H₀ u₀ X T₁ Q₁ F₁ H₁ u₁ Y}
      (hp : Co_generic_root_d W ZE j G A P T₀ Q₀ F₀ H₀ u₀ X)
      (hq : Co_generic_root_d W ZE j G A Q T₁ Q₁ F₁ H₁ u₁ Y) :
      E.MemberSubset X Y ∧ ∃ J L, Rd_entry_d (j P.J.val) J u₀ ∧ Rd_entry_d (j Q.J.val) L u₁ ∧
        Co_ns_trace0_d J X L := by
    obtain_dep ⟨v,av⟩ := hp.archives q Q pq
    obtain_dep ⟨sub,_,_,_,trace⟩ := co_generic_root_compare_l W ZE CM e ei ef j ji jf wf nw hw' ow hΩ'
      zeroN cover P Q gq pq hp hq av
    exact ⟨sub,trace⟩
  have unique {p} (P : Co_pmax_condition_d W w k z₀ p) {T Q F H u Y b x y}
      (root : Co_generic_root_d W ZE j G A P T Q F H u Y)
      (bx : Rd_entry_d b x u) (by' : Rd_entry_d b y u) : x = y := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,cone,_,zu,_⟩ := root.terminal
    have src := image_smem_l j ji jf (ZF.modelsKP W) (ZF.modelsKP ZE) P.src
    exact (cone.elementary _ _ _ _ _ zu root.history.first src.1).1.1.1.2 b x y bx by'
  have trace {p} (gp : G p) (P : Co_pmax_condition_d W w k z₀ p) {T Q F H u Y}
      (root : Co_generic_root_d W ZE j G A P T Q F H u Y) :
      ∃ J, Rd_entry_d (j P.J.val) J u ∧ Co_ns_trace0_d J Y NS := by
    obtain_dep ⟨J,ju,forward,_⟩ := club P root
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,tr,_,cone,_,zu,_⟩ := root.terminal
    have src := image_smem_l j ji jf (ZF.modelsKP W) (ZF.modelsKP ZE) P.src
    have jY := (cone.elementary _ _ _ _ _ zu root.history.first src.1).1.1.output_mem_of_pairMember ju
    refine ⟨J,ju,co_ns_trace0_iff_l.mpr (fun V => ⟨fun vJ => ⟨tr J jY V vJ,(ns V).mpr (forward V vJ)⟩,?_⟩)⟩
    rintro ⟨vY,vNS⟩
    obtain_dep ⟨sub,C,cClub,apart⟩ := (ns V).mp vNS
    obtain_dep ⟨q,b,gq,Q,_,T₁,Q₁,F₁,H₁,u₁,Y₁,hq,bc⟩ := values C cClub.1.1
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,cone₁,_,zu₁,_⟩ := hq.terminal
    have src₁ := image_smem_l j ji jf (ZF.modelsKP W) (ZF.modelsKP ZE) Q.src
    have cY := (cone₁.elementary _ _ _ _ _ zu₁ hq.history.first src₁.1).1.1.output_mem_of_pairMember bc
    -- 两条根历史在同一个严格加强处合并。闭无界见证随第二个末载体进入该行。
    obtain_dep ⟨r,gr,S,pr,qr⟩ := root.directed p q gp gq P Q
    obtain_dep ⟨T₂,Q₂,F₂,H₂,u₂,Y₂,hr⟩ := roots r gr S
    obtain_dep ⟨left,J₁,L₁,j₁,l₁,trace₁⟩ := compare P S gr pr root hr
    have right := (compare Q S gr qr hq hr).1
    obtain_dep ⟨L,l,_,back⟩ := club S hr
    have vL := back V C (left V vY) (right C cY) sub cClub apart
    have ej := unique P root j₁ ju
    have el := unique S hr l l₁
    exact ej ▸ (co_ns_trace0_iff_l.mp trace₁ V).mpr ⟨vY,el ▸ vL⟩
  refine_pack ⟨ZE,j,A,NS,ji,jf,gv,ow,ok,reg,ns,roots,values,?_,fun _ gp P _ _ _ _ _ _ root => trace gp P root,?_⟩
  · intro V
    constructor
    · intro vNS
      obtain_dep ⟨p,_,gp,P,_,T,Q,F,H,u,Y,root,bv⟩ := values V ((ns V).mp vNS).1
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,cone,_,zu,_⟩ := root.terminal
      have src := image_smem_l j ji jf (ZF.modelsKP W) (ZF.modelsKP ZE) P.src
      have vY := (cone.elementary _ _ _ _ _ zu root.history.first src.1).1.1.output_mem_of_pairMember bv
      obtain_dep ⟨J,ju,h⟩ := trace gp P root
      exact_pack ⟨p,gp,P,T,Q,F,H,u,Y,J,root,ju,(co_ns_trace0_iff_l.mp h V).mpr ⟨vY,vNS⟩⟩
    · rintro ⟨p,gp,P,T,Q,F,H,u,Y,J,root,ju,vJ⟩
      obtain_dep ⟨L,l,forward,_⟩ := club P root
      exact (ns V).mpr (forward V ((unique P root ju l) ▸ vJ))
  · let I' := kp_pair_l (ZF.modelsKP ZE)
    obtain ⟨μ,hμ⟩ := ZF.exists_hartogsNumber ZE I' (j k)
    refine ⟨μ,hμ,fun x hx => ?_⟩
    obtain_dep ⟨T,δ,tc,δμ,f,inj⟩ := hx
    obtain_dep ⟨g,hg⟩ := (hμ.2 δ (hμ.1.mem δμ)).mp δμ
    have small : Cl_hsmall_d (ZF.modelsKP ZE) (j k) x :=
      ⟨T,tc,ZF.exists_compositionInjection ZE I' inj hg⟩
    have empty (t : E.Domain) : ¬ E.mem t (j z₀) := fun h => ((jf z₀ t).mp h).elim (fun a ha => zeroN a ha.1)
    obtain_dep ⟨b,L,η,C,D,R,r,V,f,sub,sq,read,iso,rx,tc⟩ := cl_hsmall_encode_l ZE ow ok empty small
    obtain_dep ⟨p,b₀,gp,P,bD,T,Q,F,H,u,Y,root,bu⟩ := values b sub
    obtain_dep ⟨a,ha,ax⟩ := root.hsmall_value_l W ZE j ji jf nw ow zeroN P bD bu sq read iso rx tc
    exact_pack ⟨p,gp,P,a,ha,T,Q,F,H,u,Y,root,ax⟩

end YesMetaZFC.SetTheory.Pmax
