import YesMetaZFC.SetTheory.LargeCardinal.Absorption.CounterLimit
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward
import YesMetaZFC.Tactic.ObtainDep

/-! # 不可达秩层以下的实数吸收与派生决定性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 有界 Woodin 序列的初始乘积参数全部属于同一个不可达秩段。 -/
theorem wd_bounded_rank_l {Ω A θ a : M.Domain} (hw : M.IsOmega Ω)
    (seq : Wd_sequence_d I Ω A) (bound : M.IsSetFunctionFromTo I A Ω θ)
    (reg : M.IsRegularCardinal I θ) (binary : Bc_binary_d Ω a) :
    ∃ o K VK Y μ, (∀ x, ¬ M.mem x o) ∧ Rd_entry_d o K A ∧ Woodin_d I K ∧
      V_d I K VK ∧ M.IsUncountableCardinal I Ω K ∧ M.mem Ω θ ∧ V_d I θ Y ∧
      M.IsSetFunctionFromTo I A Ω μ ∧ M.mem A Y ∧ M.mem μ Y ∧ M.mem a Y := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨K,first⟩ := (seq.domain o).mp ho
  have woodin := seq.woodin o K first
  have wd := woodin
  obtain_dep ⟨w₁,VK,hw₁,wK,_,hK,rK,_⟩ := wd
  have ew₁ : w₁ = Ω := hZF.1.eq_of_same_members _ _ (fun i => ⟨hw₁.2 Ω hw.1 i,hw.2 w₁ hw₁.1 i⟩)
  have card : M.IsUncountableCardinal I Ω K := ⟨hK.1,ew₁ ▸ wK⟩
  have wθ := reg.isCardinal.1.transitive K (bound.output_mem_of_pairMember first) Ω card.2
  obtain_dep ⟨Y,rank⟩ := ZF.v_exists_l I hZF reg.isCardinal.1
  have wY := ZF.v_ordinal_mem_l I hZF rank wθ
  obtain_dep ⟨id,bj⟩ := ZF.exists_identityBijection hZF I Ω
  obtain_dep ⟨_,_,_,hAY⟩ := ZF.v_small_function_l hZF reg wθ ⟨id,bj.1⟩ wY rank
    (bound.mono_target_l I (fun _ h => ZF.v_ordinal_mem_l I hZF rank h))
  obtain_dep ⟨μ,U,μθ,rU,vA⟩ := ZF.v_list_bound_l I hZF rank reg.isLimitOrdinal [A] (by
    intro t ht
    simpa only [List.mem_singleton.mp ht] using hAY)
  have fa' : M.IsSetFunctionFromTo I A Ω μ := ⟨bound.1,bound.2.1,fun i hi => by
    obtain_dep ⟨δ,hδ,edge⟩ := bound.2.2 i hi
    exact ⟨δ,ZF.v_ordinal_height_l hZF rU (reg.isCardinal.1.mem hδ)
      (rd_entry_transitive_l (v_transitive_l I rU) (vA A (by simp)) edge).2,edge⟩⟩
  obtain_dep ⟨B,fB⟩ := ZF.exists_functionSpace hZF I Ω Ω
  have hB := ZF.v_function_space_mem_l I hZF rank reg.isLimitOrdinal wY (fun _ h => h) fB
  have ha := v_transitive_l I rank B hB a
    ((fB _).mpr (fn0_function_l (ZF.modelsKP hZF) binary.1))
  exact_pack ⟨o,K,VK,Y,μ,empty,first,woodin,rK,card,wθ,rank,fa',hAY,ZF.v_ordinal_mem_l I hZF rank μθ,ha⟩

/-- 用序列上方的不可达秩层作返回目标。原乘积吸收测试壳的全部实数，
且每个由原实数参数与序数码呈示的派生收益已经决定。 -/
theorem wd_inaccessible_limit_l {Ω A θ : M.Domain} (hw : M.IsOmega Ω)
    (seq : Wd_sequence_d I Ω A) (bound : M.IsSetFunctionFromTo I A Ω θ)
    (reg : M.IsRegularCardinal I θ) (strong : M.IsStrongLimitCardinal I θ)
    (bad : ¬ M.SatisfiesSentence Axioms.lr_ad) :
    ∃ T₀ α V₀ d₀ W₀ P b₀ R₀ π₀, ∃ z : Fin 23 → M.Domain,
      Rf_hull_d hZF Ω T₀ (ab_test_queries_l lr_ad_m lr_ad_closed_l) z α V₀ d₀ W₀ P b₀ R₀ π₀ ∧
      M.mem Ω P ∧ ∃ y : Fin 18 → M.Domain, (∀ i, M.mem (y i) P) ∧
      y 0 = Ω ∧ Rb_reals_d P Ω (y 2) ∧ Tc_d (y 2) (y 1) ∧
      Fseq_space_d I Ω Ω (y 3) ∧ Jp_counter_d lr_payoff_m y ∧ Gs_number_d I Ω (y 3) (y 7) ∧
      Jp_d I lr_payoff_m (y 1) (y 2) (y 4) (y 5) (y 6) ∧
      ¬ Gs_det_d Ω (y 2) (y 3) (y 7) (y 8) (y 6) ∧
    ∃ d Y S, Smem_d I d Y S ∧ V_d I θ Y ∧
    ∃ c X R η, ∃ model : Smem_d I c X R, ∃ theory : Zc_model_d I Ω c X R,
      M.TransitiveSet X ∧ M.CardinalLessOrEqual I X Ω ∧ Smap_d I Ω c d X Y η ∧
      let N := smdl_structure_l I (R := R) model.1.2.1
      let native := ZFC.models_zf_l (theory.native_l I hZF hw)
      let J := kp_pair_l (ZF.modelsKP native)
    ∃ w A' μ o κ a Q U σ : N.Domain,
      w.val = Ω ∧ a.val = y 4 ∧ N.IsOmega w ∧ Bc_binary_d w a ∧ Wd_sequence_d J w A' ∧
      N.IsSetFunctionFromTo J A' w μ ∧ (∀ x, ¬ N.mem x o) ∧ Entry_d N o κ A' ∧
      ∃ K, Rd_entry_d κ.val K η ∧ Woodin_d I K ∧
      ∃ product : Fp_product_d native w A' Q U, Rp_name_d native w A' Q σ ∧
      ∃ H₀, Gset_d Q.val U.val Q.val X H₀ ∧
      (∀ r, Rp_bg_d hZF model native w A' U H₀ r ↔ M.mem r (y 2)) ∧
      let H : N.Domain → Prop := fun q => M.mem q.val H₀
    ∃ g : Generic_d N Q U Q H,
      let E := extension_l N native Q U Q H
    ∃ k : N.Domain → E.Domain, (∀ t, Gval_d N Q U Q H t (k t)) ∧
    ∃ Z S', Qval_d N Q U Q H σ Z ∧ ∃ tc : Tc_d Z S',
      let hE := preserves_zf_l (product.order_l native) native g
      let D := la_model_l S' (ZF.models_kpi_l hE)
      let hD := la_model_zf_l S' hE tc.1
    ∃ w' b s T a' : D.Domain, w'.val = k w ∧ b.val = Z ∧ s.val = S' ∧ a'.val = k a ∧
      Lr_seed_d hD w' b s ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP hD)) w' w' T ∧ D.mem a' b ∧
      ∀ q B, Jp_d (kp_pair_l (ZF.modelsKP hD)) lr_payoff_m s b a' q B →
        Det_d (kp_pair_l (ZF.modelsKP hD)) w' b T B := by
  obtain_dep ⟨x,seed,data,number⟩ := lr_counterexample_data_l hZF bad
  have eΩ : x 0 = Ω := hZF.1.eq_of_same_members _ _ (fun i =>
    ⟨seed.1.1.2 Ω hw.1 i,hw.2 (x 0) seed.1.1.1 i⟩)
  have binary : Bc_binary_d Ω (x 4) := eΩ ▸ data.binary
  obtain_dep ⟨o,K,VK,Y,μ,empty,first,woodin,rK,card,wθ,rank,fa',hAY,hμ,ha⟩ :=
    wd_bounded_rank_l hZFC hw seq bound reg binary
  obtain_dep ⟨d,S,target,_,c,X,R,π,source,cert,trans,count,map,w,A₁,μ₁,o₁,κ₁,a,Q,U₁,_,ew,ea,_,clock,
    binary₁,seq₁,fa₁,_,empty₁,first₁,img,prod,_,_,H,g⟩ :=
    wd_initial_rank_l hZFC hw binary rank wθ reg strong seq fa' empty first hAY
      hμ ha (n := 0) Fin.elim0 (fun i => i.elim0)
  have run := ab_counterexample_run_l hZFC hw cert source trans count target rank map clock seq₁ prod g eΩ
    (eΩ ▸ seed.1) data (eΩ ▸ number)
  have hw' : M.IsOmega w.val := ew.symm ▸ hw
  have cert' : Zc_model_d I w.val c X R := ew.symm ▸ cert
  have run' : Ab_counter_run_d hZF w.val c X R d Y S π A₁.val Q.val U₁.val H x := ew.symm ▸ run
  obtain_dep ⟨T₀,α,V₀,d₀,W₀,P,b₀,R₀,π₀,_,test,hωP,y,images,eyω,_,reals,tc₀,finite,data',number',present,no,
    c₂,X₂,R₂,_,η,model,theory,trans',count',_,ret,_,e,_,_,eω,eₐ,clock',binary',seq',fa'',empty',first',
    img',prod',σ,name,H₀,generic,same⟩ := run'.limit_l hZF source hw' cert' target fa₁ binary₁ empty₁ first₁ img ea
  let N := smdl_structure_l I (R := R₂) model.1.2.1
  let native := ZFC.models_zf_l (theory.native_l I hZF hw')
  have hω : M.IsOmega (e w).val := eω.symm ▸ hw'
  have tω : Zc_model_d I (e w).val c₂ X₂ R₂ := eω.symm ▸ theory
  let H' : N.Domain → Prop := fun q => M.mem q.val H₀
  have g' : Generic_d N (e Q) (e U₁) (e Q) H' :=
    ((model.generic_code_l I hZF.1 trans' (ZF.modelsKP native) (e Q) (e U₁) (e Q) H₀).mp generic).2
  obtain_dep ⟨Z,value,_⟩ := name.value_l native clock' fa'' prod' g'
  obtain_dep ⟨q,hq⟩ := g'.inhabited
  obtain_dep ⟨k,checks,_,_⟩ := check_map_l (prod'.order_l native) native g' hq
  have ground t := (gval_check_map_l (prod'.order_l native) native g' hq k checks t (k t)).mpr rfl
  have hE := preserves_zf_l (prod'.order_l native) native g'
  obtain_dep ⟨S',tc⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP hE)) hE Z
  have determined := qs_derived_det_l hZFC lr_payoff_closed_l model trans' (e w) hω tω
    target rank (eω.symm ▸ ret) fa'' prod' name binary' empty' first' img'
    ((eω.trans ew).symm ▸ card) seq' woodin rK
    ((eω.trans ew).symm ▸ ZF.v_ordinal_mem_l I hZF rK card.2) (fun _ h => h)
    H' g' k ground Z value S' tc
  cases ew
  exact_pack ⟨T₀,α,V₀,d₀,W₀,P,b₀,R₀,π₀,_,test,hωP,y,
    (fun i => test.map.1.1.input_mem_of_pairMember (images i)),eyω,reals,tc₀,finite,data',number',present,no,
    d,Y,S,target,rank,c₂,X₂,R₂,η,model,theory,trans',count',ret,
    e w,e A₁,e μ₁,e o₁,e κ₁,e a,e Q,e U₁,σ,eω,eₐ,clock',binary',seq',fa'',empty',first',
    K,img',woodin,prod',name,H₀,generic,same,g',k,ground,Z,S',value,tc,determined⟩

end YesMetaZFC.SetTheory.LargeCardinal
