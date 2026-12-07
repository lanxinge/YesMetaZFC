import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredWoodinTail
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredPayoffClose
import YesMetaZFC.Tactic.ObtainDep

/-! # 从原返回秩层经正规尾迭代排除反例 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原目标秩层排除最小坏代码，把同一收益参数和排除句一起送入越界的末模型。 -/
theorem nm_counterexample_close_l {Ω A κ : M.Domain} (hw : M.IsOmega Ω)
    (seq : Wd_sequence_d I Ω A) (bound : M.IsSetFunctionFromTo I A Ω κ)
    (meas : Measurable_d I κ) (bad : ¬ M.SatisfiesSentence Axioms.lr_ad) : False := by
  obtain_dep ⟨A',o,K,α,Vα,seq',bound',empty,first,hK,hα,rα,wα,αK⟩ := nm_woodin_tail_l Z hw seq bound
  obtain_dep ⟨x,U,Y,dY,a,X,T,b,V,W,j,mV,rV,src,cert,tX,
    w,A₁,μ,o₁,ξ,p,Q,G,wΩ,px,binary,fn,zero,initial,K',o',empty',first',image,
    T₀,β,V₀,d₀,S₀,P₀,c₀,R₀,π₀,z,test,γ,ℓ,height,limOrd,γℓ,
    y,yi,ey,eyp,seed,finite,data,number,no,i,p₀,F,r,s,v,izero,ip,ps,vr,
    ev₀,ev₁,_,ev₃,ev₄,ev₅,ev₆,C,V',W',finish⟩ := nm_counterexample_run_l hZFC hw seq' bound' meas bad
  have eo : o' = o := Z.1.eq_of_same_members o' o (fun t => iff_of_false (empty' t) (empty t))
  have eK := bound'.1.2 o K' K (eo ▸ first') first
  have imageK : Rd_entry_d ξ.val K j := eK ▸ image
  obtain_dep ⟨H,R₁,R₂,c,N,R,J,σ,A₀,Q₀,G₀,H₀,η,_,_,lim,_,_,ret,rootLeg,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n₂,N₂,D₂,f₂,mN₂,tN₂,high,tail,fix,cert₂,
    w₂,a₂,q₂,g₂,ew₂,ea₂,eq₂,eg₂,prod₂,_,gen₂,same⟩ := finish
  -- 零轮与吸收极限的返回方块给出乘积参数和首个 Woodin 的实际像。
  obtain_dep ⟨q,root,comm,qa,qq,qg⟩ := rootLeg i p₀ r s v izero ip ps vr
    (ev₁.symm ▸ ev₄.symm ▸ A₁.property) (ev₁.symm ▸ ev₅.symm ▸ Q.property) (ev₁.symm ▸ ev₆.symm ▸ G.property)
  rw [ev₀,ev₁] at root
  rw [ev₃] at comm
  rw [ev₄] at qa
  rw [ev₅] at qq
  rw [ev₆] at qg
  let S := smdl_structure_l I (R := T) src.1.2.1
  let O := smdl_structure_l I (R := R) lim.model.1.2.1
  let old := ZFC.models_zf_l (lim.theory.native_l I Z hw)
  let srcZF := ZFC.models_zf_l (cert.native_l I Z hw)
  let final := ZFC.models_zf_l (cert₂.native_l I Z hw)
  obtain_dep ⟨e₀,pe₀,row₀⟩ := root.project_l I Z hw src.1 lim.model.1
  obtain_dep ⟨e,pe,row⟩ := ret.project_l I Z hw lim.model.1 mV.1
  obtain_dep ⟨f,pf,rf⟩ := tail.project_l I Z hw lim.model.1 mN₂.1
  have wX : M.mem Ω X := wΩ ▸ w.property
  have ωq := root.omega_l I Z hw tX lim.transitive src lim.model wX
  have ew₀ : (e₀ w).val = Ω := root.1.1.1.2 _ _ _ (row₀ w) (by simpa only [wΩ] using ωq)
  have ea₀ : (e₀ A₁).val = A₀ := root.1.1.1.2 _ _ _ (row₀ A₁) qa
  have eq₀ : (e₀ Q).val = Q₀ := root.1.1.1.2 _ _ _ (row₀ Q) qq
  have eg₀ : (e₀ G).val = G₀ := root.1.1.1.2 _ _ _ (row₀ G) qg
  have nat := root.natural_l Z hw tX lim.transitive src lim.model wX
  have real := (smem_fn0_l I Z.1 src tX w w p).mp binary.1
  have real' : Fn0_d Ω Ω p.val := by simpa only [wΩ] using real
  have fixed := root.fixed_function_l Z hw tX lim.transitive src lim.model ωq nat wX p.property real'
    (fun _ t edge => nat t (real'.bound_l edge).2)
  have ep₀ : (e₀ p).val = y 4 := (root.1.1.1.2 _ _ _ (row₀ p) fixed).trans (px.trans eyp.symm)
  have clock₀ : O.IsOmega (e₀ w) := by
    have eq : e₀ w = ⟨Ω,lim.inside.1⟩ := Subtype.ext ew₀
    exact eq.symm ▸ lim.clock
  have prod₀ : Fp_product_d old (e₀ w) (e₀ A₁) (e₀ Q) (e₀ G) := by
    have ew : e₀ w = ⟨Ω,lim.inside.1⟩ := Subtype.ext ew₀
    have ea : e₀ A₁ = ⟨A₀,lim.inside.2.1⟩ := Subtype.ext ea₀
    have eq : e₀ Q = ⟨Q₀,lim.inside.2.2.1⟩ := Subtype.ext eq₀
    have eg : e₀ G = ⟨G₀,lim.inside.2.2.2⟩ := Subtype.ext eg₀
    exact ew.symm ▸ ea.symm ▸ eq.symm ▸ eg.symm ▸ lim.product
  let ν : Env S 3 := ⟨fun i => [w,μ,A₁].get i,fun _ => w⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have fν : Formula.satisfies ν φ := (fn0_sat_l srcZF.1 ν _ _ _).mpr (fn0_of_function_l (ZF.modelsKP srcZF) fn)
  have f₀ := fn0_function_l (ZF.modelsKP old)
    ((fn0_sat_l old.1 (image_env_l e₀ ν) _ _ _).mp ((pe₀ φ fc ν).mp fν))
  obtain ⟨σ₀,name₀⟩ := rp_name_exists_l old clock₀ f₀ prod₀
  let ρ : Env O 9 := ⟨fun i => [e₀ w,e₀ A₁,e₀ Q,e₀ G,e₀ μ,σ₀,e₀ p,e₀ o₁,e₀ ξ].get i,fun _ => e₀ w⟩
  have eω : (e (e₀ w)).val = Ω := ret.1.1.1.2 _ _ _ (row (e₀ w))
    (by simpa only [ew₀] using ret.omega_l I Z hw lim.transitive (v_transitive_l I rV) lim.model mV lim.inside.1)
  have eξ : (e (e₀ ξ)).val = K := by
    obtain_dep ⟨t,qt,tK⟩ := (comm.2 ξ.val K).mp imageK
    have eq := root.1.1.1.2 _ _ _ (row₀ ξ) qt
    exact ret.1.1.1.2 _ _ _ (row (e₀ ξ)) (eq.symm ▸ tK)
  have cv := lim.theory.map_l Z hw mV.1 ret
  let target := ZFC.models_zf_l (cv.native_l I Z hw)
  have seq₁ : Wd_sequence_d (kp_pair_l (ZF.modelsKP old)) (e₀ w) (e₀ A₁) := by
    have ew : e₀ w = ⟨Ω,lim.inside.1⟩ := Subtype.ext ew₀
    have ea : e₀ A₁ = ⟨A₀,lim.inside.2.1⟩ := Subtype.ext ea₀
    exact ew.symm ▸ ea.symm ▸ lim.alphabet
  have seqV := Wd_sequence_d.image_l (kp_pair_l (ZF.modelsKP old))
    (kp_pair_l (ZF.modelsKP target)) old.1 target.1 e pe seq₁
  have αsub (t : M.Domain) (ht : M.mem t α) : M.mem t K :=
    hK.1.1.transitive α αK t ht
  let ψ := nm_payoff_safe_m lr_payoff_m
  have ψc := nm_payoff_safe_closed_l lr_payoff_closed_l
  -- 在背景的真实秩层排除最小坏收益，再经吸收极限送入正规尾的末模型。
  have safeV : Formula.satisfies (image_env_l e ρ) ψ :=
    nm_payoff_safe_rank_l hZFC lr_payoff_closed_l mV rV (image_env_l e ρ)
      (eω.symm ▸ hw) (eω.symm ▸ cv) (eω.symm ▸ eξ.symm ▸ hK)
      seqV hα rα (eω.symm ▸ wα) (eξ.symm ▸ αsub)
  have safe := (pf ψ ψc ρ).mp ((pe ψ ψc ρ).mpr safeV)
  let τ := image_env_l f ρ
  have fix' (t : O.Domain) : (f t).val = t.val := tail.1.1.1.2 _ _ _ (rf t) (fix t.val t.property)
  have ew : τ.bound 0 = w₂ := Subtype.ext ((fix' (e₀ w)).trans (ew₀.trans ew₂.symm))
  have ea : τ.bound 1 = a₂ := Subtype.ext ((fix' (e₀ A₁)).trans (ea₀.trans ea₂.symm))
  have eq : τ.bound 2 = q₂ := Subtype.ext ((fix' (e₀ Q)).trans (eq₀.trans eq₂.symm))
  have eg : τ.bound 3 = g₂ := Subtype.ext ((fix' (e₀ G)).trans (eg₀.trans eg₂.symm))
  have ep : (τ.bound 6).val = y 4 := (fix' (e₀ p)).trans ep₀
  have fτ := fn0_function_l (ZF.modelsKP final)
    ((fn0_sat_l final.1 (image_env_l f (image_env_l e₀ ν)) _ _ _).mp
      ((pf φ fc _).mp ((pe₀ φ fc ν).mp fν)))
  let χ := rp_name_m (.bound 0 : Term 9) (.bound 1) (.bound 2) (.bound 5)
  have χc : χ.FreeClosed := by simp -implicitDefEqProofs [χ,rp_name_m,Definitional.Formula.FreeClosed]
  have name : Rp_name_d final (τ.bound 0) (τ.bound 1) (τ.bound 2) (τ.bound 5) :=
    (rp_name_sat_l final τ _ _ _ _).mp ((pf χ χc ρ).mp
      ((rp_name_sat_l old ρ _ _ _ _).mpr name₀))
  let ν := (⟨Fin.cases w (fun _ => p),fun _ => w⟩ : Env S 2)
  let χ := bc_binary_m (.bound 0 : Term 2) (.bound 1)
  have χc : χ.FreeClosed := by simp -implicitDefEqProofs [χ]
  have binary₂ : Bc_binary_d (τ.bound 0) (τ.bound 6) :=
    (bc_binary_sat_l final.1 (image_env_l f (image_env_l e₀ ν)) _ _).mp
      ((pf χ χc _).mp ((pe₀ χ χc ν).mp ((bc_binary_sat_l srcZF.1 ν _ _).mpr binary)))
  let ν := (⟨fun _ => o₁,fun _ => o₁⟩ : Env S 1)
  have zero₂ : ∀ t, ¬ (smdl_structure_l I (R := D₂) mN₂.1.2.1).mem t (τ.bound 7) :=
    (Formula.satisfies_isEmpty_iff (image_env_l f (image_env_l e₀ ν)) .newest).mp
      ((pf (Formula.isEmpty .newest) (by simp -implicitDefEqProofs) _).mp
        ((pe₀ (Formula.isEmpty .newest) (by simp -implicitDefEqProofs) ν).mp
          ((Formula.satisfies_isEmpty_iff ν .newest).mpr zero)))
  have first₂ := (em_entry_l old.1 final.1 f pf (e₀ o₁) (e₀ ξ) (e₀ A₁)).mp
    ((em_entry_l srcZF.1 old.1 e₀ pe₀ o₁ ξ A₁).mp initial)
  have clock₂ : (smdl_structure_l I (R := D₂) mN₂.1.2.1).IsOmega (τ.bound 0) := by
    let ν : Env O 1 := ⟨fun _ => e₀ w,fun _ => e₀ w⟩
    exact (Formula.satisfies_isOmega_iff (image_env_l f ν) .newest).mp
      ((pf (Formula.isOmega .newest) (by simp -implicitDefEqProofs) ν).mp
        ((Formula.satisfies_isOmega_iff ν .newest).mpr clock₀))
  refine nm_payoff_close_l hZFC (H₀ := H₀) hw test.transitive (fun t => test.map.1.1.input_mem_of_pairMember (yi t))
    ey height γℓ high limOrd.1 seed finite data number no mN₂ tN₂ cert₂ τ
    ((congrArg Subtype.val ew).trans ew₂) ep clock₂ safe fτ ?_ name binary₂ zero₂ first₂ ?_ ?_
  · simpa only [ew,ea,eq,eg] using prod₂
  · simpa only [eq,eg,eq₂,eg₂] using gen₂
  · intro t
    rw [ew,ea,eg]
    exact same t

end YesMetaZFC.SetTheory.LargeCardinal
