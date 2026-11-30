import YesMetaZFC.SetTheory.Stationary.CaptureSchedule

/-! # SH14 的实际平稳捕获点集

先在任意闭包检验下生产完整初等的捕获点，再分离这些点组成实际集合。
第一低塔的每个条件都有平稳多个相容点；没有要求它与任意全塔条件相容。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sh14_d / sh14_m (ω η U X) in M using I :=
  ⟪Bh_elem_d(ω, U, X) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X, ω) ∧ η ∈ X ∧
    (∀ i δ V D, Formula.satisfies_orderedPairMem_iff(i, δ, η) → v_sat_l(δ, V) → D ∈ X →
    Formula.satisfies_subset_iff(D, V) → Ct_predense_d(ω, V, D) → Ch_capture_d(D, X))⟫

section Actual
variable (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω η L o δ V U : M.Domain}
  (hω : M.IsOmega ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) η ω L)
  (woodin : ∀ i δ, Rd_entry_d i δ η → Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
  (increasing : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
  (empty : ∀ x, ¬ M.mem x o) (eδ : Rd_entry_d o δ η) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (hη : M.mem η U)
  (cover : ∀ i ε W, Rd_entry_d i ε η → V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ε W → M.MemberSubset W U)
include hω fn woodin increasing empty eδ rank hη cover

/-- 对任意实际有限元闭包函数，构造 SH14 点并保持指定低条件的捕获迹。 -/
theorem sh14_closed_point_l {b S F : M.Domain} (condition : Ct_cond_d 𝕀 ω V b)
    (test : M.IsSetFunctionFromTo 𝕀 F S U) :
    ∃ X, Sh14_d 𝕀 ω η U X ∧ Fs_closed_d 𝕀 ω F X ∧ M.mem b X ∧
      ∃ t, M.mem t b ∧ Ch_hit_d b X t := by
  obtain ⟨c,R,model,relation⟩ := smdl_membership_l 𝕀 Z₀ ⟨η,hη⟩
  obtain ⟨u,C,Q,T,D,G,skolem⟩ := ssk_exists_l 𝕀 hZFC hω c model.2.1
  let v : Fin 4 → M.Domain := fun i => [ω,T,G,F].get i
  obtain ⟨B,finite,members⟩ := ZF.finite_params_l 𝕀 Z₀ hω v
  obtain ⟨χ,H,Y,regular,above,hH,elemY,countY,byY,hwY,heY,hbY,⟨t,ht,hit⟩,capture⟩ :=
    sh14_capture_hull_l hZFC hω fn woodin increasing empty eδ rank condition (ZF.finite_countable_l 𝕀 Z₀ hω finite)
  have params i : M.mem (v i) Y := byY _ ((members _).mpr ⟨i,rfl⟩)
  obtain ⟨cH,RH,d,SY,mH,subY,eY⟩ := elemY
  obtain ⟨X,trace⟩ := sp_inter_exists_l (ZF.modelsKP Z₀) U Y
  have xy : M.MemberSubset X Y := fun x hx => ((trace x).mp hx).1
  have xu : M.MemberSubset X U := fun x hx => ((trace x).mp hx).2
  obtain ⟨j,ji⟩ := countY
  obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection Z₀ 𝕀 xy
  have countX := ZF.exists_compositionInjection Z₀ 𝕀 ki ji
  obtain ⟨identity,id⟩ := ZF.exists_identityBijection Z₀ 𝕀 ω
  have labels := ZF.countable_product_l 𝕀 Z₀ hω (scode_countable_l 𝕀 Z₀ hω skolem.codes) ⟨identity,id.1⟩ skolem.labels
  have closedY := ch_skolem_closed_l hZFC hω regular above hH mH subY eY hwY
    (params 1) (params 2) labels (fn0_of_function_l (ZF.modelsKP Z₀) skolem.graph)
  have closedX : Fc_closed_d 𝕀 ω T G X := by
    rintro x ⟨n,s,t,p,hn,fs,ht,pair,edge⟩
    exact (trace x).mpr ⟨closedY x ⟨n,s,t,p,hn,fs.mono_target_l 𝕀 xy,ht,pair,edge⟩,
      skolem.graph.output_mem_of_pairMember edge⟩
  obtain ⟨dX,RX,sx,ex⟩ := selem_of_skolem_l 𝕀 Z₀ hω model skolem.codes xu
    (skolem.point_mem_l 𝕀 Z₀ hω model closedX) (skolem.closed_l 𝕀 xu closedX)
  have captureX : ∀ i ε W D, Rd_entry_d i ε η → V_d 𝕀 ε W →
      M.mem D X → M.MemberSubset D W → Ct_predense_d 𝕀 ω W D → Ch_capture_d D X := by
    intro i ε W D edge rankW hD subD dense
    obtain ⟨b',hbD,hbY',t',ht',hit'⟩ := capture i ε W D edge rankW (xy _ hD) subD dense
    have hbW := subD b' hbD
    have low := cover i ε W edge rankW
    have vt := v_transitive_l 𝕀 rankW
    exact ⟨b',hbD,(trace b').mpr ⟨hbY',low b' hbW⟩,t',ht',
      fun x hx => (trace x).mpr ⟨hit'.1 x hx,low x (vt t' (vt b' hbW t' ht') x hx)⟩,
      hit'.2.1,fun z hz x hx hxX => hit'.2.2 z hz x hx (xy x hxX)⟩
  have bU := cover o δ V eδ rank b condition.1.1
  have vt := v_transitive_l 𝕀 rank
  exact ⟨X,⟨⟨c,R,dX,RX,⟨model,relation⟩,sx,ex⟩,countX,(trace η).mpr ⟨heY,hη⟩,captureX⟩,
    mh_trace_closed_l hZFC hω regular above hH mH subY eY (params 3) (fn0_of_function_l (ZF.modelsKP Z₀) test) trace,
    (trace b).mpr ⟨hbY,bU⟩,t,ht,
    fun x hx => (trace x).mpr ⟨hit.1 x hx,cover o δ V eδ rank x (vt t (vt b condition.1.1 t ht) x hx)⟩,
    hit.2.1,fun z hz x hx hxX => hit.2.2 z hz x hx (xy x hxX)⟩

/-- 指定低条件下的全部合格捕获点实际组成可数平稳集。 -/
theorem sh14_below_stationary_l {b : M.Domain} (condition : Ct_cond_d 𝕀 ω V b) :
    ∃ S A, Cs_stationary_d 𝕀 ω U S A ∧
      ∀ X, M.mem X A ↔ Sh14_d 𝕀 ω η U X ∧ M.mem b X ∧ ∃ t, M.mem t b ∧ Ch_hit_d b X t := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z₀ U
  let φ : UnarySchema 4 := { code := closedₛ (.conj (sh14_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) .newest)
    (.conj (.mem (.bound 4) .newest) (Formula.existsMem (.bound 4) (ch_hit_m (.bound 5) (.bound 1) .newest)))) }
  let ρ : Env M 4 := ⟨fun i => [ω,η,U,b].get i,fun _ => ω⟩
  have sat X : φ.denote ρ X ↔ Sh14_d 𝕀 ω η U X ∧ M.mem b X ∧ ∃ t, M.mem t b ∧ Ch_hit_d b X t := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,sh14_sat_l 𝕀 Z₀.1,
      Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,ch_hit_sat_l]; rfl
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z₀ φ ρ P
  have read X : M.mem X A ↔ Sh14_d 𝕀 ω η U X ∧ M.mem b X ∧ ∃ t, M.mem t b ∧ Ch_hit_d b X t := by
    exact (sep X).trans ((and_congr (power X) (sat X)).trans
      ⟨And.right,fun h => ⟨h.1.1.subset_l 𝕀,h⟩⟩)
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l 𝕀 Z₀ hω U
  have meet F (test : M.IsSetFunctionFromTo 𝕀 F S U) : ∃ X, M.mem X A ∧ Fs_closed_d 𝕀 ω F X := by
    obtain ⟨X,good,closed,hb,hit⟩ := sh14_closed_point_l hZFC hω fn woodin increasing empty eδ rank hη cover condition test
    exact ⟨X,(read X).mpr ⟨good,hb,hit⟩,closed⟩
  obtain ⟨F,constant,_⟩ := ZF.exists_constantFunction Z₀ 𝕀 (source := S) hη
  obtain ⟨X,hX,_⟩ := meet F constant
  exact ⟨S,A,⟨⟨space,fun X hX => ((read X).mp hX).1.1.subset_l 𝕀,⟨X,hX⟩,meet⟩,
    fun X hX => ((read X).mp hX).1.2.1⟩,read⟩

/-- 同一个 SH14 点集与第一低塔的每个条件都有实际平稳共同加强。 -/
theorem sh14_stationary_l :
    ∃ S A, Cs_stationary_d 𝕀 ω U S A ∧ (∀ X, M.mem X A ↔ Sh14_d 𝕀 ω η U X) ∧
      ∀ b, Ct_cond_d 𝕀 ω V b → ∃ T B, Cs_stationary_d 𝕀 ω U T B ∧
        M.MemberSubset B A ∧ Ft_le_d (M := M) B b := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z₀ U
  let φ : UnarySchema 3 := { code := closedₛ sh14_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ : Env M 3 := ⟨fun i => [ω,η,U].get i,fun _ => ω⟩
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z₀ φ ρ P
  have read X : M.mem X A ↔ Sh14_d 𝕀 ω η U X :=
    (sep X).trans ((and_congr (power X) (readₛ sh14_sat_l 𝕀 Z₀.1 ..)).trans
      ⟨And.right,fun h => ⟨h.1.subset_l 𝕀,h⟩⟩)
  have below b (condition : Ct_cond_d 𝕀 ω V b) : ∃ T B, Cs_stationary_d 𝕀 ω U T B ∧
      M.MemberSubset B A ∧ Ft_le_d (M := M) B b := by
    obtain ⟨T,B,stationary,member⟩ := sh14_below_stationary_l hZFC hω fn woodin increasing empty eδ rank hη cover condition
    obtain ⟨_,W,_,unionB,_⟩ := condition.1
    have hWV := ft_support_rank_l 𝕀 Z₀ rank condition.1.1 unionB
    refine ⟨T,B,stationary,(fun X hX => (read X).mpr ((member X).mp hX).1),
      U,W,stationary.1.union_l 𝕀 Z₀ hω,unionB,
      (fun x hx => cover o δ V eδ rank x (v_transitive_l 𝕀 rank W hWV x hx)),?_⟩
    intro X hX
    obtain ⟨_,_,t,ht,hit⟩ := (member X).mp hX
    refine ⟨t,ht,fun x => ⟨fun hx => ⟨hit.1 x hx,(unionB x).mpr (hit.2.1 x hx)⟩,?_⟩⟩
    rintro ⟨hxX,hxW⟩
    obtain ⟨z,hzb,hxz⟩ := (unionB x).mp hxW
    exact hit.2.2 z hzb x hxz hxX
  obtain ⟨_,_,_,_,regular,_,_,_⟩ := woodin o δ eδ
  obtain ⟨Q,_,carrier,_,_,b,hb⟩ := ct_rank_exists_l hZFC hω regular.isLimitOrdinal rank
  obtain ⟨S,B,stationary,sub,_⟩ := below b ((carrier b).mp hb)
  exact ⟨S,A,⟨stationary.1.mono_l 𝕀 sub (fun X hX => ((read X).mp hX).1.subset_l 𝕀),
    fun X hX => ((read X).mp hX).2.1⟩,read,below⟩

end Actual
end YesMetaZFC.SetTheory.Stationary
