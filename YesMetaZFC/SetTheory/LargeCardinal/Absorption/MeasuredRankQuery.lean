import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredWitness
open scoped YesMetaZFC.Tactic.Slim

/-! # 地面的相对传递见证在原 Woodin 乘积上由顶条件迫使

使用同一次吸收运行的根映射、真实返回图和越界尾图。
不需要挑选反例或作最小化，对空参数列也有效。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 返回目标为真实的 Vκ。序列、谓词和全部实参按字面相同。 -/
noncomputable def Lw_rank_d (Ω A κ U₀ : M.Domain) {n} (φ : Formula 1 (n+2)) (x : Fin n → M.Domain) : Prop :=
  ∃ b V W, V_d I κ V ∧ ∃ model : Smem_d I b V W, ∃ cert : Zc_model_d I Ω b V W,
    ∃ hw : M.IsOmega Ω,
    let N := smdl_structure_l I (R := W) model.1.2.1
    let native := ZFC.models_zf_l (cert.native_l I Z hw)
    let J := kp_pair_l (ZF.modelsKP native)
    ∃ w a μ U Q R σ o : N.Domain, ∃ y : Fin n → N.Domain,
      w.val = Ω ∧ a.val = A ∧ U.val = U₀ ∧ (∀ i, (y i).val = x i) ∧
      N.IsOmega w ∧ Wd_sequence_d J w a ∧ N.IsSetFunctionFromTo J a w μ ∧
      Fp_product_d native w a Q R ∧ Rp_lar_d native w a Q R U σ ∧ Rp_ready_d native w a Q R U ∧ (∀ t, ¬ N.mem t o) ∧
      Lw_top_d φ Q R σ o y

/-- B1 的正方向。选择二值码只为复用原始壳构造，查询实参不借该码解出。 -/
theoremₛ nm_lar_witness_rank_l {Ω A κ B₀ U₀} (hw : M.IsOmega Ω)
    (seq : Wd_sequence_d I Ω A) (bound : M.IsSetFunctionFromTo I A Ω κ)
    (meas : Measurable_d I κ) (ub : Rp_regular_d Z Ω A B₀ U₀)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) {x : Fin n → M.Domain}
    (truth : Dr_lar_truth_d U₀ B₀ φ x) : Lw_rank_d hZFC Ω A κ U₀ φ x := by
  have fx (i : Fin n) : Fn0_d Ω Ω (x i) := fn0_of_function_l (ZF.modelsKP Z) ((ub.baire.2 _).mp (truth.1 i))
  obtain ⟨z,hz⟩ := lar_baire_ne_l Z ub.baire
  obtain ⟨b₀,hb,_⟩ := bc_encode_l Z hw (fn0_of_function_l (ZF.modelsKP Z) ((ub.baire.2 _).mp hz))
  haveₛ⟨U,Y,dY,a,X,T,b,V,W,j,mV,rV,src,cert,tX,
    w,A₁,μ,o₁,ξ,p,Q,G,U₁,imageU,wΩ,_,_,imageA,images,fn,zero,_,_,_,_,_,_,
    T₀,β,V₀,d₀,S₀,P₀,c₀,R₀,π₀,_,test,hωP,points,γ,ℓ,height,limOrd,γℓ,
    _,_,U₂,B₂,au,bb,reals,traceU,i,p₀,F,r,s,v,izero,ip,ps,vr,
    ev₀,ev₁,_,ev₃,ev₄,ev₅,ev₆,C,V',W',finish⟩ :=
    nm_measured_test_l hZFC hw seq bound meas ub.baire ub.sub hb
      (lw_query_m φ) (lw_query_closed_l hc) Fin.elim0 x fx
  have data := test.lar_witness_l Z hw hωP hc
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))))
    ub.baire reals au bb points truth
  haveₛ⟨H,R₁,R₂,c,N,R,J,σ,A₀,Q₀,G₀,H₀,η,_,_,lim,_,_,ret,rootLeg,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n₂,N₂,D₂,f₂,mN₂,tN₂,high,tail,fix,cert₂,
    w₂,a₂,q₂,g₂,ew₂,ea₂,eq₂,eg₂,prod₂,_,gen₂,same⟩ := finish
  -- 零轮与吸收极限的返回方块给出乘积参数和整列 Woodin 的实际像。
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
  let t : Fin n → S.Domain := fun i => ⟨x i,by
    obtain ⟨_,hx,_⟩ := (comm.2 (x i) (x i)).mp (images i)
    exact root.1.1.input_mem_of_pairMember hx⟩
  have fixedX (i : Fin n) : (e₀ (t i)).val = x i := by
    have h := root.fixed_function_l Z hw tX lim.transitive src lim.model ωq
      (root.natural_l Z hw tX lim.transitive src lim.model wX) wX (t i).property (fx i)
      (fun _ y edge => root.natural_l Z hw tX lim.transitive src lim.model wX y ((fx i).bound_l edge).2)
    exact root.1.1.1.2 _ _ _ (row₀ (t i)) h
  have square (z : S.Domain) (y : M.Domain) (hz : Rd_entry_d z.val y j) : (e (e₀ z)).val = y := by
    obtain ⟨u,qu,uy⟩ := (comm.2 z.val y).mp hz
    have eq := root.1.1.1.2 _ _ _ (row₀ z) qu
    exact ret.1.1.1.2 _ _ _ (row (e₀ z)) (eq.symm ▸ uy)
  have eU := square U₁ U₀ imageU
  have eA := square A₁ A imageA
  have eω : (e (e₀ w)).val = Ω := ret.1.1.1.2 _ _ _ (row (e₀ w))
    (ew₀.symm ▸ ret.omega_l I Z hw lim.transitive (v_transitive_l I rV) lim.model mV lim.inside.1)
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
  -- 在吸收极限重新构造对称配对名，再将同一名字送到两个目标。
  obtain ⟨σ₀,name₀⟩ := rp_lar_exists_l old clock₀ f₀ prod₀ (e₀ U₁)
  have cv := lim.theory.map_l Z hw mV.1 ret
  let target := ZFC.models_zf_l (cv.native_l I Z hw)
  have seq₁ : Wd_sequence_d (kp_pair_l (ZF.modelsKP old)) (e₀ w) (e₀ A₁) :=
    ewL.symm ▸ eaL.symm ▸ lim.alphabet
  haveₛ seqV := Wd_sequence_d.image_l .. (kp_pair_l (ZF.modelsKP target)) old.1 target.1 e pe seq₁
  have nameV : Rp_lar_d target (e (e₀ w)) (e (e₀ A₁)) (e (e₀ Q)) (e (e₀ G)) (e (e₀ U₁)) (e σ₀) := by
    transferₛ from name₀ via pe using [old,target] reading rp_lar_sat_l
  have empty₀ : ∀ t, ¬ O.mem t (e₀ o₁) := by
    transferₛ from zero via pe₀ reading Formula.satisfies_isEmpty_iff
  have fix' (t : O.Domain) : (f t).val = t.val := tail.1.1.1.2 _ _ _ (rf t) (fix t.val t.property)
  have fw : f (e₀ w) = w₂ := Subtype.ext ((fix' _).trans (ew₀.trans ew₂.symm))
  have fa : f (e₀ A₁) = a₂ := Subtype.ext ((fix' _).trans (ea₀.trans ea₂.symm))
  have fq : f (e₀ Q) = q₂ := Subtype.ext ((fix' _).trans (eq₀.trans eq₂.symm))
  have fg : f (e₀ G) = g₂ := Subtype.ext ((fix' _).trans (eg₀.trans eg₂.symm))
  have clockV : (smdl_structure_l I (R := W) mV.1.2.1).IsOmega (e (e₀ w)) := by
    transferₛ from clock₀ via pe reading Formula.satisfies_isOmega_iff
  have funV : Fn0_d (e (e₀ w)) (e (e₀ μ)) (e (e₀ A₁)) := by
    transferₛ from f₀₀ via pe using [old.1,target.1] reading fn0_sat_l
  have prodV := fp_product_image_l old target e pe prod₀
  have readyV := ub.test mV rV target _ _ _ _ _ _ eω eA eU clockV (fn0_function_l (ZF.modelsKP target) funV) prodV
  have ready₀ := (rp_ready_image_l old target e pe).mpr readyV
  have forced := lw_tail_force_l Z hw height γℓ high limOrd.1 mN₂ tN₂ final lim.model lim.transitive old
    mV rV target ret e pe row f pf fix' ew₀ clock₀ f₀ prod₀ name₀ empty₀ ready₀
    (U₂ := U₂) (B₂ := B₂) (by rw [eU];exact traceU)
    (by rw [fq,fg,eq₂,eg₂]; exact gen₂) (by rw [fw,fa,fg];exact same)
    hc (fun i => e₀ (t i)) (by
      have eq : (fun i => (e₀ (t i)).val) = x := funext fixedX
      rw [eq]; exact data)
  have zeroV : ∀ y, ¬ (smdl_structure_l I (R := W) mV.1.2.1).mem y (e (e₀ o₁)) := by
    transferₛ from empty₀ via pe reading Formula.satisfies_isEmpty_iff
  exact ⟨b,V,W,rV,mV,cv,hw,e (e₀ w),e (e₀ A₁),e (e₀ μ),e (e₀ U₁),e (e₀ Q),e (e₀ G),e σ₀,e (e₀ o₁),
    fun i => e (e₀ (t i)),eω,eA,eU,fun i => square (t i) (x i) (images i),clockV,seqV,
    fn0_function_l (ZF.modelsKP target) funV,prodV,nameV,readyV,zeroV,
    forced.image_l old.1 target.1 e pe hc⟩

end YesMetaZFC.SetTheory.LargeCardinal
