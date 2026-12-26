import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredWoodinTail
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredPayoffClose
import YesMetaZFC.Tactic.Transfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 从原返回秩层经正规尾迭代排除反例 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原目标秩层排除最小坏代码，把同一收益参数和排除句一起送入越界的末模型。 -/
theoremₛ nm_lar_counterexample_close_l {Ω A κ B₀ τ₀ U₀} (hw : M.IsOmega Ω)
    (seq : Wd_sequence_d I Ω A) (bound : M.IsSetFunctionFromTo I A Ω κ)
    (meas : Measurable_d I κ) (top : Ds_baire_top_d I Ω B₀ τ₀) (ub : Ub_top_d Z Ω B₀ τ₀ U₀)
    (bad : ¬ (lar_model_l Z U₀).SatisfiesSentence Axioms.ad_axiom) : False := by
  haveₛ⟨A',o,K,α,Vα,seq',bound',empty,first,hK,hα,rα,wα,αK⟩ := nm_woodin_tail_l Z hw seq bound
  haveₛ⟨x,U,Y,dY,a,X,T,b,V,W,j,mV,rV,src,cert,tX,
    w,A₁,μ,o₁,ξ,p,Q,G,U₁,imageU,wΩ,px,binary,fn,zero,initial,K',o',empty',first',image,
    T₀,β,V₀,d₀,S₀,P₀,c₀,R₀,π₀,z,test,γ,ℓ,height,limOrd,γℓ,
    y,yi,ey,eyp,U₂,traceU,seed,finite,data,number,no,i,p₀,F,r,s,v,izero,ip,ps,vr,
    ev₀,ev₁,_,ev₃,ev₄,ev₅,ev₆,C,V',W',finish⟩ := nm_counterexample_run_l hZFC hw seq' bound' meas ub.baire ub.sub bad
  have eo : o' = o := Z.1.eq_of_empty_l empty' empty
  have imageK : Rd_entry_d ξ.val K j := by chaseₛ
  haveₛ⟨H,R₁,R₂,c,N,R,J,σ,A₀,Q₀,G₀,H₀,η,_,_,lim,_,_,ret,rootLeg,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n₂,N₂,D₂,f₂,mN₂,tN₂,high,tail,fix,cert₂,
    w₂,a₂,q₂,g₂,ew₂,ea₂,eq₂,eg₂,prod₂,_,gen₂,same⟩ := finish
  -- 零轮与吸收极限的返回方块给出乘积参数和首个 Woodin 的实际像。
  haveₛ⟨q,root,comm,qa,qq,qg⟩ := rootLeg i p₀ r s v izero ip ps vr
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
  haveₛ⟨e₀,pe₀,row₀⟩ := root.project_l I Z hw src.1 lim.model.1
  haveₛ⟨e,pe,row⟩ := ret.project_l I Z hw lim.model.1 mV.1
  haveₛ⟨f,pf,rf⟩ := tail.project_l I Z hw lim.model.1 mN₂.1
  have wX : M.mem Ω X := wΩ ▸ w.property
  have ωq := root.omega_l I Z hw tX lim.transitive src lim.model wX
  have ew₀ : (e₀ w).val = Ω := root.1.1.1.2 _ _ _ (row₀ w) (wΩ.symm ▸ ωq)
  have ea₀ : (e₀ A₁).val = A₀ := root.1.1.1.2 _ _ _ (row₀ A₁) qa
  have eq₀ : (e₀ Q).val = Q₀ := root.1.1.1.2 _ _ _ (row₀ Q) qq
  have eg₀ : (e₀ G).val = G₀ := root.1.1.1.2 _ _ _ (row₀ G) qg
  have nat := root.natural_l Z hw tX lim.transitive src lim.model wX
  have real' : Fn0_d Ω Ω p.val := wΩ ▸ (smem_fn0_l I Z.1 src tX w w p).mp binary.1
  have fixed := root.fixed_function_l Z hw tX lim.transitive src lim.model ωq nat wX p.property real'
    (fun _ t edge => nat t (real'.bound_l edge).2)
  have ep₀ : (e₀ p).val = y 4 := (root.1.1.1.2 _ _ _ (row₀ p) fixed).trans (px.trans eyp.symm)
  have ewL : e₀ w = ⟨Ω, lim.inside.1⟩ := Subtype.ext ew₀
  have eaL : e₀ A₁ = ⟨A₀, lim.inside.2.1⟩ := Subtype.ext ea₀
  have eqL : e₀ Q = ⟨Q₀, lim.inside.2.2.1⟩ := Subtype.ext eq₀
  have egL : e₀ G = ⟨G₀, lim.inside.2.2.2⟩ := Subtype.ext eg₀
  have clock₀ : O.IsOmega (e₀ w) := ewL.symm ▸ lim.clock
  have prod₀ : Fp_product_d old (e₀ w) (e₀ A₁) (e₀ Q) (e₀ G) :=
    ewL.symm ▸ eaL.symm ▸ eqL.symm ▸ egL.symm ▸ lim.product
  have fsrc : Fn0_d w μ A₁ := fn0_of_function_l (ZF.modelsKP srcZF) fn
  have f₀₀ : Fn0_d (e₀ w) (e₀ μ) (e₀ A₁) := by
    transferₛ from fsrc via pe₀ using [srcZF.1, old.1] reading fn0_sat_l
  have f₀ := fn0_function_l (ZF.modelsKP old) f₀₀
  -- 在吸收极限重新构造唯一的对称配对名，原九槽排除句同时携带两个值。
  obtain ⟨σ₀,name₀⟩ := rp_lar_exists_l old clock₀ f₀ prod₀ (e₀ U₁)
  let ρ : Env O 9 := ⟨fun i => [e₀ w,e₀ A₁,e₀ Q,e₀ G,e₀ μ,σ₀,e₀ p,e₀ o₁,e₀ ξ].get i,fun _ => e₀ w⟩
  have eω : (e (e₀ w)).val = Ω := ret.1.1.1.2 _ _ _ (row (e₀ w))
    (ew₀.symm ▸ ret.omega_l I Z hw lim.transitive (v_transitive_l I rV) lim.model mV lim.inside.1)
  have eξ : (e (e₀ ξ)).val = K := by
    haveₛ⟨t,qt,tK⟩ := (comm.2 ξ.val K).mp imageK
    have eq := root.1.1.1.2 _ _ _ (row₀ ξ) qt
    exact ret.1.1.1.2 _ _ _ (row (e₀ ξ)) (eq.symm ▸ tK)
  have eU : (e (e₀ U₁)).val = U₀ := by
    obtain ⟨t,qt,tu⟩ := (comm.2 U₁.val U₀).mp imageU
    have eq := root.1.1.1.2 _ _ _ (row₀ U₁) qt
    exact ret.1.1.1.2 _ _ _ (row (e₀ U₁)) (eq.symm ▸ tu)
  have cv := lim.theory.map_l Z hw mV.1 ret
  let target := ZFC.models_zf_l (cv.native_l I Z hw)
  have seq₁ : Wd_sequence_d (kp_pair_l (ZF.modelsKP old)) (e₀ w) (e₀ A₁) :=
    ewL.symm ▸ eaL.symm ▸ lim.alphabet
  haveₛ seqV := Wd_sequence_d.image_l .. (kp_pair_l (ZF.modelsKP target)) old.1 target.1 e pe seq₁
  have nameV : Rp_lar_d target (e (e₀ w)) (e (e₀ A₁)) (e (e₀ Q)) (e (e₀ G)) (e (e₀ U₁)) (e σ₀) := by
    transferₛ from name₀ via pe using [old,target] reading rp_lar_sat_l
  have ubV : Ub_top_d Z Ω B₀ τ₀ (e (e₀ U₁)).val := eU.symm ▸ ub
  have αsub (t : M.Domain) (ht : M.mem t α) : M.mem t K :=
    hK.1.1.transitive α αK t ht
  let ψ := nm_payoff_safe_m lr_payoff_m
  have ψc := nm_payoff_safe_closed_l lr_payoff_closed_l
  -- 在背景的真实秩层排除最小坏收益，再经吸收极限送入正规尾的末模型。
  have safeV : Formula.satisfies (image_env_l e ρ) ψ :=
    nm_payoff_safe_rank_l hZFC lr_payoff_closed_l mV rV (image_env_l e ρ)
      (eω.symm ▸ hw) (eω.symm ▸ cv) (eω.symm ▸ eξ.symm ▸ hK)
      seqV nameV (eω.symm ▸ top) (eω.symm ▸ ubV) hα rα (eω.symm ▸ wα) (eξ.symm ▸ αsub)
  have safe := (pf ψ ψc ρ).mp ((pe ψ ψc ρ).mpr safeV)
  let τ := image_env_l f ρ
  have fix' (t : O.Domain) : (f t).val = t.val := tail.1.1.1.2 _ _ _ (rf t) (fix t.val t.property)
  have ew : τ.bound 0 = w₂ := Subtype.ext ((fix' (e₀ w)).trans (ew₀.trans ew₂.symm))
  have ea : τ.bound 1 = a₂ := Subtype.ext ((fix' (e₀ A₁)).trans (ea₀.trans ea₂.symm))
  have eq : τ.bound 2 = q₂ := Subtype.ext ((fix' (e₀ Q)).trans (eq₀.trans eq₂.symm))
  have eg : τ.bound 3 = g₂ := Subtype.ext ((fix' (e₀ G)).trans (eg₀.trans eg₂.symm))
  have ep : (τ.bound 6).val = y 4 := (fix' (e₀ p)).trans ep₀
  have fτ₀ : Fn0_d (τ.bound 0) (τ.bound 4) (τ.bound 1) := by
    transferₛ from f₀₀ via pf using [old.1, final.1] reading fn0_sat_l
  have fτ := fn0_function_l (ZF.modelsKP final) fτ₀
  have binary₂ : Bc_binary_d (τ.bound 0) (τ.bound 6) := by
    transferₛ from binary via [pe₀, pf] using [srcZF.1, final.1] reading bc_binary_sat_l
  have zero₂ : ∀ t, ¬ (smdl_structure_l I (R := D₂) mN₂.1.2.1).mem t (τ.bound 7) := by
    transferₛ from zero via [pe₀, pf] reading Formula.satisfies_isEmpty_iff
  have first₂ := (em_entry_l old.1 final.1 f pf (e₀ o₁) (e₀ ξ) (e₀ A₁)).mp
    ((em_entry_l srcZF.1 old.1 e₀ pe₀ o₁ ξ A₁).mp initial)
  have clock₂ : (smdl_structure_l I (R := D₂) mN₂.1.2.1).IsOmega (τ.bound 0) := by
    transferₛ from clock₀ via pf reading Formula.satisfies_isOmega_iff
  have prodτ : Fp_product_d final (τ.bound 0) (τ.bound 1) (τ.bound 2) (τ.bound 3) :=
    ew.symm ▸ ea.symm ▸ eq.symm ▸ eg.symm ▸ prod₂
  have genτ : Gset_d (τ.bound 2).val (τ.bound 3).val (τ.bound 2).val N₂ H₀ :=
    (congrArg Subtype.val eq).symm ▸ (congrArg Subtype.val eg).symm ▸ eq₂.symm ▸ eg₂.symm ▸ gen₂
  exact nm_payoff_close_l Z (H₀ := H₀) hw test.transitive
    (fun t => by chaseₛ [test.map.1.1]) ey height γℓ high limOrd.1
    seed finite data number no mN₂ tN₂ final lim.model lim.transitive old mV rV target
    ret e pe row f pf fix' ρ name₀ prod₀ clock₀ top ubV (by rw [eU]; exact traceU)
    ((congrArg Subtype.val ew).trans ew₂) ep clock₂ safe fτ prodτ binary₂ zero₂ first₂ genτ
    (fun t => by rw [ew, ea, eg]; exact same t)

end YesMetaZFC.SetTheory.LargeCardinal
