import YesMetaZFC.SetTheory.Stationary.BadShellReflection
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Stationary.EndExtension

section _merged_0_CapturePackage
/-! # 捕获后继的实际可数参数包

反射点、避免 club 及低层 Skolem 图由同一次真实构造给出，并装入一个内部有限集合。
对所有任务与保护集一次收集选择，后续大壳只需包含这张实际选择图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

section
variable (hKP : M.Models KP)

/-- 坐标依次为 κ,K,U,E,C,T,F,c,R,u,C₀,S₀,T₀,D₀,G。 -/
set_predicate Cp_data_d / cp_data_m (ω δ D a v:15) in M using I, hKP, hKP.1 :=
  ⟪v[0] ∈ δ ∧ KP.limit0_sat_l(v[0]) ∧ v_sat_l(v[0] , v[1]) ∧ a ∈ v[1] ∧
    Formula.satisfies_isPowerSet_iff(v[2] , v[1]) ∧ Sp_inter_d(D, v[1] , v[3]) ∧
    Bh_badset_d(ω, v[0] , v[1] , v[2] , v[3] , v[4]) ∧ Fseq_space_d(ω, v[2] , v[5]) ∧ Formula.satisfies_isFunctionFromTo_iff(v[6] , v[5] , v[2]) ∧
    (∀ Z ∈ v[4] , ¬ Fs_closed_d(ω, v[6] , Z)) ∧ Smem_d(v[7] , v[2] , v[8]) ∧
    ssk_sat_l(ω, v[7] , v[2] , v[9] , v[10] , v[11] , v[12] , v[13] , v[14])⟫

end

@[simp] theorem cp_data_closed_l {n} (ω δ D a : Term n) (v : Fin 15 → Term n)
    (hw : ω.freeSupport = []) (hδ : δ.freeSupport = []) (hd : D.freeSupport = []) (ha : a.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) : (cp_data_m (𝒞 := 𝒞) ω δ D a v).FreeClosed := by
  simp -implicitDefEqProofs [cp_data_m,Definitional.Formula.FreeClosed,hw,hδ,hd,ha,hv]

section
variable (hKP : M.Models KP)

set_predicate Cp_reply_d / cp_reply_m (ω δ D a r) in M using I, hKP, hKP.1 :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(r, ω) ∧ ∃ v : 15,
    (⋀ᶠ i : 15, v[i] ∈ r) ∧ Cp_data_d(ω, δ, D, a, v)⟫

end

omit I in
/-- 从原 Woodin 反射和实际 Skolem 选择构造参数包。 -/
theorem cp_reply_exists_l (hZFC : M.Models ZFC) {ω δ V D a : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V) (ha : M.mem a V)
    (predense : Ct_predense_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V D) :
    ∃ r, Cp_reply_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω δ D a r := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨κ,K,U,E,C,T,F,hκ,measurable,rankK,haK,power,inter,bad,space,fn,avoid,_⟩ :=
    bh_woodin_reflect_l hZFC hω hd rank ha predense
  obtain_dep ⟨c,R,model,relation⟩ := smdl_membership_l J Z ⟨K,(power K).mpr (fun _ h => h)⟩
  obtain_dep ⟨u,C₀,S₀,T₀,D₀,G,skolem⟩ := ssk_exists_l J hZFC hω c model.2.1
  let v : Fin 15 → M.Domain := Fin.cases κ (Fin.cases K (Fin.cases U (Fin.cases E (Fin.cases C
    (Fin.cases T (Fin.cases F (Fin.cases c (Fin.cases R (Fin.cases u (Fin.cases C₀
      (Fin.cases S₀ (Fin.cases T₀ (Fin.cases D₀ (fun _ => G))))))))))))))
  obtain_dep ⟨r,finite,read⟩ := ZF.finite_params_l J Z hω v
  exact_pack ⟨r,ZF.finite_countable_l J Z hω finite,v,fun i => (read (v i)).mpr ⟨i,rfl⟩,
    hκ,(measurable.regular_l J Z).isLimitOrdinal,rankK,haK,power,inter,bad,space,fn,avoid,
    ⟨model,relation⟩,skolem⟩

omit I in
/-- 一张实际图同时为所有预稠密子集与保护集选取参数包。 -/
theorem cp_selector_exists_l (hZFC : M.Models ZFC) {ω δ V : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V) :
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
    ∃ A B F, M.IsSetFunctionFromTo J F A B ∧
      (∀ D a p, M.MemberSubset D V → M.mem a V → Ct_predense_d J ω V D → KPair_d M p D a → M.mem p A) ∧
      ∀ D a p r, KPair_d M p D a → Rd_entry_d p r F → Cp_reply_d J ω δ D a r := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z V
  obtain_dep ⟨Q,product⟩ := ZF.exists_cartesianProduct Z J P V
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => ω),fun _ => V⟩
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (ct_predense_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3) (.bound 1)))) }
  have test p : φ.denote ρ p ↔ ∃ D a, KPair_d M p D a ∧ Ct_predense_d J ω V D := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,ct_predense_sat_l J Z.1]; rfl
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z φ ρ Q
  have member p : M.mem p A ↔ ∃ D a, M.MemberSubset D V ∧ M.mem a V ∧
      KPair_d M p D a ∧ Ct_predense_d J ω V D := by
    constructor
    · intro hp
      obtain_dep ⟨D,hD,a,ha,pair⟩ := (product p).mp ((sep p).mp hp).1
      obtain_dep ⟨D',a',pair',dense⟩ := (test p).mp ((sep p).mp hp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact_pack ⟨D,a,(power D).mp hD,ha,pair,dense⟩
    · rintro ⟨D,a,hD,ha,pair,dense⟩
      exact (sep p).mpr ⟨(product p).mpr ⟨D,(power D).mpr hD,a,ha,pair⟩,(test p).mpr ⟨D,a,pair,dense⟩⟩
  let η : Env M 2 := ⟨Fin.cases δ (fun _ => ω),fun _ => δ⟩
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
    (cp_reply_m (𝒞 := kpair_convention_l) (.bound 5) (.bound 4) (.bound 1) .newest (.bound 2)))) }
  have reply p r : ψ.denote η p r ↔ ∃ D a, KPair_d M p D a ∧ Cp_reply_d J ω δ D a r := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,cp_reply_sat_l J (ZF.modelsKP Z)]; rfl
  obtain_dep ⟨B,F,fn,select⟩ := ZFC.collect_choice_l J hZFC ψ η A (fun p hp => by
    obtain_dep ⟨D,a,_,ha,pair,dense⟩ := (member p).mp hp
    obtain_dep ⟨r,hr⟩ := cp_reply_exists_l hZFC hω hd rank ha dense
    exact ⟨r,(reply p r).mpr ⟨D,a,pair,hr⟩⟩)
  refine_pack ⟨A,B,F,fn,fun D a p hD ha dense pair => (member p).mpr ⟨D,a,hD,ha,pair,dense⟩,?_⟩
  intro D a p r pair edge
  obtain_dep ⟨D',a',pair',result⟩ := (reply p r).mp (select p r edge)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact result

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CapturePackage

section _merged_1_CaptureStep
/-! # 当前初等壳上的真实捕获后继

先读取实际选择图给出的可数参数包，证明当前壳的低迹完整初等且对避免 club 闭合。
坏壳反射于是给出真实小扩壳；ST9 将它提升，并保持指定保护集合的全部旧迹。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H c R X d S : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
  (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
  (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R X S)
  (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d)
include hω regular above hH model sub elem

/-- 新保护集同时覆盖旧保护集、捕获条件及其全部支撑；实际留在当前壳和低秩段中。 -/
theorem cp_protect_l {δ V a b : M.Domain} (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (ha : M.mem a V) (hb : M.mem b V) (haX : M.mem a X) (hbX : M.mem b X) :
    ∃ P, M.mem P X ∧ M.mem P V ∧ M.MemberSubset a P ∧ M.mem b P ∧
      ∀ z, M.mem z b → M.MemberSubset z P := by
  have algebra := sc_v_algebra_l hZFC limit rank
  obtain_dep ⟨A,hAX,insert⟩ := mh_insert_l hZFC hω regular above hH model sub elem haX hbX
  obtain_dep ⟨A',hAV,insert'⟩ := algebra.insert_l ha hb
  have eqA := Z₀.1.eq_of_same_members A' A (fun x => (insert' x).trans (insert x).symm)
  have hAV : M.mem A V := eqA ▸ hAV
  obtain_dep ⟨U,hUX,union⟩ := mh_union_l hZFC hω regular above hH model sub elem hbX
  have hUV := ft_support_rank_l I Z₀ rank hb union
  obtain_dep ⟨Q,hQX,pair⟩ := mh_pair_l hZFC hω regular above hH model sub elem hAX hUX
  obtain_dep ⟨Q',hQV,pair'⟩ := algebra.pair A U hAV hUV
  have eqQ := Z₀.1.eq_of_same_members Q' Q (fun x => (pair' x).trans (pair x).symm)
  obtain_dep ⟨P,hPX,join⟩ := mh_union_l hZFC hω regular above hH model sub elem hQX
  have hPV := ft_support_rank_l I Z₀ rank (eqQ ▸ hQV) join
  have intoA : M.MemberSubset A P := fun x hx => (join x).mpr ⟨A,(pair A).mpr (Or.inl rfl),hx⟩
  have intoU : M.MemberSubset U P := fun x hx => (join x).mpr ⟨U,(pair U).mpr (Or.inr rfl),hx⟩
  exact_pack ⟨P,hPX,hPV,fun x hx => intoA x ((insert x).mpr (Or.inl hx)),
    intoA b ((insert b).mpr (Or.inr rfl)),fun z hz x hx => intoU x ((union x).mpr ⟨z,hz,hx⟩)⟩

/-- 在固定的秩界下做一次捕获端延伸，同时保护旧壳中每个低秩集合上的交迹。 -/
theorem cp_club_step_l {κ K U E F c₀ R₀ u C Q L D G T₀ : M.Domain}
    (limit : M.IsLimitOrdinal κ) (rank : V_d I κ K) (power : M.IsPowerSetOf U K)
    (low : Smem_d I c₀ U R₀) (skolem : Ssk_d I ω c₀ U u C Q L D G)
    (fn : M.IsSetFunctionFromTo I F T₀ U) (subE : M.MemberSubset E K)
    (good : ∀ Z, Bh_elem_d I ω U Z → M.CardinalLessOrEqual I Z ω → M.mem κ Z → M.mem E Z →
      Fs_closed_d I ω F Z → Bh_extension_d I ω κ K U E Z)
    (hwX : M.mem ω X) (hκX : M.mem κ X) (hKX : M.mem K X) (hEX : M.mem E X)
    (hFX : M.mem F X) (hLX : M.mem L X) (hGX : M.mem G X) (smallX : M.CardinalLessOrEqual I X ω) :
    ∃ Y e T, Ssub_d I c e H R Y T ∧ Selem_d I ω c e ∧ M.MemberSubset X Y ∧
      M.CardinalLessOrEqual I Y ω ∧ Ch_capture_d E Y ∧
      ∀ a, M.mem a K → M.mem a X → ∀ x, M.mem x a → (M.mem x Y ↔ M.mem x X) := by
  obtain_dep ⟨Z,trace⟩ := sp_inter_exists_l (ZF.modelsKP Z₀) U X
  have zx : M.MemberSubset Z X := fun x hx => ((trace x).mp hx).1
  have zu : M.MemberSubset Z U := fun x hx => ((trace x).mp hx).2
  obtain_dep ⟨j,ji⟩ := smallX
  obtain_dep ⟨k,ki⟩ := ZF.exists_inclusionInjection Z₀ I zx
  have smallZ := ZF.exists_compositionInjection Z₀ I ki ji
  have closedX := ch_skolem_closed_l hZFC hω regular above hH model sub elem hwX
    hLX hGX (by
      obtain_dep ⟨id,identity⟩ := ZF.exists_identityBijection Z₀ I ω
      exact ZF.countable_product_l I Z₀ hω (scode_countable_l I Z₀ hω skolem.codes) ⟨id,identity.1⟩ skolem.labels)
    (fn0_of_function_l (ZF.modelsKP Z₀) skolem.graph)
  have closedZ : Fc_closed_d I ω L G Z := by
    rintro x ⟨n,s,t,p,hn,fs,ht,pair,edge⟩
    exact (trace x).mpr ⟨closedX x ⟨n,s,t,p,hn,fs.mono_target_l I zx,ht,pair,edge⟩,
      skolem.graph.output_mem_of_pairMember edge⟩
  obtain_dep ⟨eZ,TZ,sz,ez⟩ := selem_of_skolem_l I Z₀ hω low.1 skolem.codes zu
    (skolem.point_mem_l I Z₀ hω low.1 closedZ) (skolem.closed_l I zu closedZ)
  have zElem : Bh_elem_d I ω U Z := ⟨c₀,R₀,eZ,TZ,low,sz,ez⟩
  have hkZ := (trace κ).mpr ⟨hκX,(power κ).mpr (ZF.v_ordinal_subset_l I Z₀ rank)⟩
  have heZ := (trace E).mpr ⟨hEX,(power E).mpr subE⟩
  have closed := mh_trace_closed_l hZFC hω regular above hH model sub elem hFX
    (fn0_of_function_l (ZF.modelsKP Z₀) fn) trace
  have extension := good Z zElem smallZ hkZ heZ closed
  obtain_dep ⟨W,⟨eU,RU,eW,RW,modelU,sw,ew⟩,smallW,zw,cap,β,P,hβ,rankP,ending⟩ := extension
  have contain : ∀ x, M.mem x X → M.mem x U → M.mem x W :=
    fun x hx hu => zw x ((trace x).mpr ⟨hx,hu⟩)
  obtain_dep ⟨id,identity⟩ := ZF.exists_identityBijection Z₀ I ω
  obtain_dep ⟨Y,e,T,sy,ey,xy,smallY,lowTrace,capture,keep⟩ :=
    ce_captured_extension_l hZFC hω regular above hH model sub elem limit rank power modelU sw ew
      hKX contain ⟨ZF.omega_cardinal_l I Z₀ hω,id,identity.1⟩ ⟨j,ji⟩ smallW
  refine_pack ⟨Y,e,T,sy,ey,xy,smallY,capture E subE cap,?_⟩
  intro a haK haX
  have ak := v_transitive_l I rank a haK
  have ku : M.MemberSubset K U := fun x hx => (power x).mpr (v_transitive_l I rank x hx)
  have haZ := (trace a).mpr ⟨haX,ku a haK⟩
  have haP := (ending.2 a haZ haK).2
  have ap := v_transitive_l I rankP a haP
  have agree : ∀ x, M.mem x a → (M.mem x W ↔ M.mem x X) := by
    intro x hx
    exact ⟨fun hw => ((trace x).mp (ending.1 x hw (ap x hx)).1).1,
      fun hX => contain x hX (ku x (ak x hx))⟩
  exact keep a ak agree

/-- SH14 读原选择包，以包中的保护集调用同一个端延伸证明。 -/
theorem cp_data_step_l {δ D a : M.Domain} {v : Fin 15 → M.Domain}
    (data : Cp_data_d I ω δ D a v) (inside : ∀ i, M.mem (v i) X)
    (hwX : M.mem ω X) (haX : M.mem a X) (smallX : M.CardinalLessOrEqual I X ω) :
    ∃ Y e T, Ssub_d I c e H R Y T ∧ Selem_d I ω c e ∧ M.MemberSubset X Y ∧
      M.CardinalLessOrEqual I Y ω ∧ Ch_capture_d D Y ∧
      ∀ x, M.mem x a → (M.mem x Y ↔ M.mem x X) := by
  obtain_dep ⟨_,limit,rank,haK,power,inter,bad,_,fn,avoid,low,skolem⟩ := data
  have good Z he hc hk hE closed : Bh_extension_d I ω (v 0) (v 1) (v 2) (v 3) Z :=
    Classical.byContradiction (fun no => avoid Z ((bad Z).mpr ⟨he,hc,hk,hE,no⟩) closed)
  obtain_dep ⟨Y,e,T,sy,ey,xy,smallY,cap,keep⟩ := cp_club_step_l hZFC hω regular above hH model sub elem
    limit rank power low skolem fn (fun x hx => ((inter x).mp hx).1) good
    hwX (inside 0) (inside 1) (inside 3) (inside 6) (inside 12) (inside 14) smallX
  obtain_dep ⟨b,hb,hbY,t,ht,hit⟩ := cap
  exact_pack ⟨Y,e,T,sy,ey,xy,smallY,⟨b,((inter b).mp hb).2,hbY,t,ht,hit⟩,keep a haK haX⟩

/-- 消费真实选择图；包的内部可数性保证其中每个构造参数都属于当前壳。 -/
theorem cp_selector_step_l {δ V A B F D a : M.Domain}
    (fn : M.IsSetFunctionFromTo I F A B)
    (ready : ∀ D a p, M.MemberSubset D V → M.mem a V → Ct_predense_d I ω V D → KPair_d M p D a → M.mem p A)
    (select : ∀ D a p r, KPair_d M p D a → Rd_entry_d p r F → Cp_reply_d I ω δ D a r)
    (hwX : M.mem ω X) (hFX : M.mem F X) (hDX : M.mem D X) (haX : M.mem a X)
    (hDV : M.MemberSubset D V) (haV : M.mem a V) (predense : Ct_predense_d I ω V D)
    (smallX : M.CardinalLessOrEqual I X ω) :
    ∃ Y e T, Ssub_d I c e H R Y T ∧ Selem_d I ω c e ∧ M.MemberSubset X Y ∧
      M.CardinalLessOrEqual I Y ω ∧ Ch_capture_d D Y ∧
      ∀ x, M.mem x a → (M.mem x Y ↔ M.mem x X) := by
  obtain_dep ⟨p,hpX,pair⟩ := mh_kpair_l hZFC hω regular above hH model sub elem hDX haX
  obtain_dep ⟨r,_,edge⟩ := fn.2.2 p (ready D a p hDV haV predense pair)
  have hrX := mh_function_value_mem_l Z₀ hω (ZF.h_transitive_l I Z₀ hH) model sub elem hFX hpX
    (fn0_of_function_l (ZF.modelsKP Z₀) fn) edge
  obtain_dep ⟨count,v,members,data⟩ := select D a p r pair edge
  have all := ch_countable_subset_l hZFC hω regular above hH model sub elem hwX hrX count
  exact cp_data_step_l hZFC hω regular above hH model sub elem data (fun i => all (v i) (members i)) hwX haX smallX

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CaptureStep
