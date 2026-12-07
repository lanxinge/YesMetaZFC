import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClub
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace

section _merged_0_CountableSharpGoodClubReflection
/-! # 好壳俱乐部从可数反例背景反射到原地面 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open Definitional.Project.FirstOrderSemantics
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

set_predicate_rule cr_club_zc := zc_model_sat_l
set_predicate_rule cr_club_map := smap_sat_l
set_predicate_rule cr_club_seq := wd_sequence_sat_l
set_predicate_rule cr_club_ct := ct_cond_sat_l
set_predicate_rule cr_club_le := ft_le_sat_l

/-- 全部参数都是原集合、秩层、实际偏序或坍塌嵌入图，故可以一并反射。 -/
set_predicate Cr_good_budget_d / cr_good_budget_m
    (ω η B S L o κ P R δ Vδ χ V X c RX α₀ ρ m W d RW α U K j)
    bound in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ cr_club_seq(ω,η) ∧ Formula.satisfies_isFunctionFromTo_iff(η,ω,L) ∧
    Formula.satisfies_isEmpty_iff(o) ∧ entry_sat_l(o,κ,η) ∧
    KP.limit0_sat_l(ρ) ∧ (∀ i a, rd_entry0_sat_l(i,a,η) → a ∈ ρ) ∧
    ρ ∈ m ∧ Measurable_d(m) ∧ v_sat_l(m,W) ∧
    κ ∈ α ∧ α ∈ m ∧ ω ∈ α ∧ Formula.satisfies_isRegularCardinal_iff(α) ∧
    Formula.satisfies_isStrongLimitCardinal_iff(α) ∧ v_sat_l(α,U) ∧ B ∈ U ∧ S ∈ U ∧
    fp_product_sat_l(ω,η,B,S) ∧ v_sat_l(κ,K) ∧ P ∈ K ∧ R ∈ K ∧ δ ∈ κ ∧
    woodin_sat_l(δ) ∧ v_sat_l(δ,Vδ) ∧ X ∈ Vδ ∧
    (∀ a, a ∈ P ↔ cr_club_ct(ω,Vδ,a)) ∧
    (∀ a b, entry_sat_l(a,b,R) ↔ a ∈ P ∧ b ∈ P ∧ cr_club_le(a,b)) ∧
    χ ∈ δ ∧ ω ∈ χ ∧ Formula.satisfies_isRegularCardinal_iff(χ) ∧
    Formula.satisfies_isStrongLimitCardinal_iff(χ) ∧ v_sat_l(χ,V) ∧ V ⊆ X ∧
    Formula.satisfies_isTransitive_iff(X) ∧ Smem_d(c,X,RX) ∧ Smem_d(d,W,RW) ∧
    cr_club_zc(ω,c,X,RX) ∧ cr_club_zc(ω,d,W,RW) ∧ cr_club_map(ω,c,d,X,W,j) ∧
    ω ∈ X ∧ χ ∈ X ∧ α₀ ∈ X ∧ (∀ x ∈ V, rd_entry0_sat_l(x,x,j)) ∧ rd_entry0_sat_l(α₀,α,j)⟫

set_predicate Cr_good_club_d / cr_good_club_m (ω χ α₀ X α) in M
    using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ A D T f, baire_sat_l(ω,A) ∧ cr_sharp_club_sat_l(ω,A,α,D) ∧ Fseq_space_d(ω,X,T) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,T,X) ∧
    ∀ Y, Fs_closed_d(ω,f,Y) → ¬ Cr_bad_shell_d(ω,χ,α₀,X,D,Y)⟫

end

/-- 反射只用于取得真正塔滤子。俱乐部的函数图和 sharp 均回到原地面。 -/
theorem Cr_good_budget_d.club_l (CM : M.Models ZFC)
    {ω η B S L o κ P R δ Vδ χ V X c RX α₀ ρ m W d RW α U K j : M.Domain}
    (b : Cr_good_budget_d (ZFC.models_zf_l CM) ω η B S L o κ P R δ Vδ χ V X c RX α₀ ρ m W d RW α U K j)
    (acc : Acc M.mem m) : Cr_good_club_d (ZFC.models_zf_l CM) ω χ α₀ X α := by
  let Z := ZFC.models_zf_l CM
  let a : Fin 26 → M.Domain := fun i => [ω,η,B,S,L,o,κ,P,R,δ,Vδ,χ,V,X,c,RX,α₀,ρ,m,W,d,RW,α,U,K,j].get i
  obtain_dep ⟨F,elem,params,ext,u,onto⟩ := countable_parameters_l M CM.1 a
  let N := reduct F.structure_m
  let CN := (submodel_models_l F elem CM.1 ZFC).mpr CM
  let ZN := ZFC.models_zf_l CN
  let I := kp_pair_l (ZF.modelsKP ZN)
  let ξ : Env N 26 := ⟨fun i => ⟨a i,params i⟩,fun _ => u 0⟩
  let ζ := submodel_env_l F ξ
  have b' := (cr_good_budget_sat_l ZN ξ).mp
    ((submodel_formula_l F elem CM.1 ext cr_good_budget_m cr_good_budget_m_freeClosed ξ).mpr
      ((cr_good_budget_sat_l Z ζ).mpr b))
  have na {x : M.Domain} (hx : Acc M.mem x) :
      ∀ p : N.Domain, p.val = x → Acc N.mem p := by
    induction hx with
    | intro x _ ih =>
      intro p eq
      refine .intro p (fun q qp => ih q.val ?_ q rfl)
      change M.mem q.val p.val at qp
      exact eq ▸ qp
  have ax := na acc (ξ.bound 18) rfl
  obtain_dep ⟨hw,seq,fn,empty,row,lim,bound,below,meas,rankm,κa,αm,wa,ra,sa,rU,bU,sU,prod,rK,pK,rK',
    δκ,wdδ,rδ,xV,carrier,order,χδ,wχ,rχ,sχ,rV,sub,tr,src,dst,m₀,m₁,map,wx,χx,ax₀,fix,eα⟩ := b'
  let H := smdl_structure_l I (R := ξ.bound 15) src.1.2.1
  let Q := smdl_structure_l I (R := ξ.bound 21) dst.1.2.1
  have total (x : H.Domain) : ∃ y : Q.Domain, Rd_entry_d x.val y.val (ξ.bound 25) := by
    obtain_dep ⟨y,hy,edge⟩ := map.1.1.2.2 x.val x.property
    exact ⟨⟨y,hy⟩,edge⟩
  obtain_dep ⟨e,graph⟩ := Classical.axiomOfChoice total
  have el : @Pe_d H Q e := fun φ hc ρ =>
    smap_source_l I ZN hw src.1 dst.1 map φ hc ρ (image_env_l e ρ) (fun i => graph (ρ.bound i))
  have fx (x : H.Domain) (hx : N.mem x.val (ξ.bound 12)) : (e x).val = x.val :=
    map.1.1.1.2 _ _ _ (graph x) (fix x.val hx)
  have ew := fx ⟨ξ.bound 0,wx⟩ (ZF.v_ordinal_mem_l I ZN rV wχ)
  have ea := map.1.1.1.2 _ _ _ (graph ⟨ξ.bound 16,ax₀⟩) eα
  obtain_dep ⟨A,D,T,f,ba,sharp,space,ff,good⟩ :=
    cr_good_club_countable_l CN u onto hw seq fn empty row lim bound below meas ax rankm κa αm wa ra sa
      rU bU sU prod rK pK rK' δκ wdδ rδ xV carrier order χδ wχ rχ sχ rV sub tr src dst ⟨wx,χx,ax₀⟩
      (ZFC.models_zf_l (m₀.native_l I ZN hw)) (ZFC.models_zf_l (m₁.native_l I ZN hw)) e el fx ew ea
  let φ := cr_good_club_m (.bound (0 : Fin 26)) (.bound 11) (.bound 16) (.bound 13) (.bound 22)
  have closed : φ.FreeClosed := cr_good_club_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have goodN := (cr_good_club_sat_l ZN ξ ..).mpr ⟨A,D,T,f,ba,sharp,space,ff,good⟩
  exact (cr_good_club_sat_l Z ζ ..).mp ((submodel_formula_l F elem CM.1 ext φ closed ξ).mp goodN)

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableSharpGoodClubReflection

section _merged_1_CountableSharpGoodClubPoints
/-! # 由地面好壳函数得到实际可数点俱乐部 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 对实际有限元函数闭合的可数初等壳组成一个实际俱乐部，
    每个点固定同一组参数并避开原 sharp 坏壳族。 -/
theorem Cr_good_club_d.points_l {ω χ α₀ X α c R : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R)
    (params : M.mem ω X ∧ M.mem χ X ∧ M.mem α₀ X)
    (h : Cr_good_club_d Z ω χ α₀ X α) :
    ∃ A D T f C, Descriptive.Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧
      Fseq_space_d I ω X T ∧ M.IsSetFunctionFromTo I f T X ∧ Cc_club_d I ω X C ∧
      (∀ Y, Fs_closed_d I ω f Y → ¬ Cr_bad_shell_d I ω χ α₀ X D Y) ∧
      ∀ Y, M.mem Y C → Bh_elem_d I ω X Y ∧ M.mem ω Y ∧ M.mem χ Y ∧ M.mem α₀ Y ∧
        Fs_closed_d I ω f Y ∧ ¬ Cr_bad_shell_d I ω χ α₀ X D Y := by
  obtain_dep ⟨A,D,T,f,ba,sharp,space,fn,good⟩ := h
  obtain_dep ⟨o,empty,oω⟩ := hw.1.1
  obtain ⟨B,ins₀⟩ := KP.exists_insert (ZF.modelsKP Z) o ω
  obtain ⟨B',ins₁⟩ := KP.exists_insert (ZF.modelsKP Z) B χ
  obtain ⟨K,ins₂⟩ := KP.exists_insert (ZF.modelsKP Z) B' α₀
  have hK : M.MemberSubset K X := fun a ha =>
    ((ins₂ a).mp ha).elim (fun ha => ((ins₁ a).mp ha).elim
      (fun ha => ((ins₀ a).mp ha).elim (fun ha => (empty a ha).elim) (fun e => e.symm ▸ params.1))
      (fun e => e.symm ▸ params.2.1)) (fun e => e.symm ▸ params.2.2)
  have small := ZF.countable_insert_l I Z hw (ZF.countable_insert_l I Z hw
    (ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun a ha => (empty a ha).elim)) ins₀) ins₁) ins₂
  obtain_dep ⟨C,club,read⟩ := selem_trace_club_l I CM hw src.1 hK small (fun _ h => h)
  obtain_dep ⟨O,sing⟩ := KP.exists_singleton (ZF.modelsKP Z) o
  have osmall : M.CardinalLessOrEqual I O ω := ZF.exists_inclusionInjection Z I (fun a ha =>
    ((sing a).mp ha).symm ▸ oω)
  obtain_dep ⟨P,pair⟩ := ZF.exists_cartesianProduct Z I O T
  let ρ : Env M 2 := ⟨Fin.cases o (fun _ => f),fun _ => f⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (kpair0_m (.bound 2) (.bound 3) .newest) (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  have sat p x : φ.denote ρ p x ↔ ∃ s, KPair_d M p o s ∧ Rd_entry_d s x f := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  have row {p x : M.Domain} (hx : φ.denote ρ p x) : M.mem x X := by
    obtain_dep ⟨s,_,sx⟩ := (sat p x).mp hx
    exact fn.output_mem_of_pairMember sx
  obtain_dep ⟨F,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ
    (source := P) (target := X) (by
      intro p hp
      obtain_dep ⟨a,ao,s,st,pr⟩ := (pair p).mp hp
      have pr₀ : KPair_d M p o s := (sing a).mp ao ▸ pr
      obtain_dep ⟨x,_,sx⟩ := fn.2.2 s st
      exact ⟨x,(sat p x).mpr ⟨s,pr₀,sx⟩⟩)
    (fun p _ x y hx hy => by
      obtain_dep ⟨s,ps,sx⟩ := (sat p x).mp hx
      obtain_dep ⟨t,pt,ty⟩ := (sat p y).mp hy
      have eq := (kpair_injective_l M ps pt).2
      exact fn.1.2 s x y sx (eq.symm ▸ ty))
    (fun _ _ _ h => row h)
  obtain_dep ⟨C',club',read'⟩ := ZFC.fc_club_refine_l I CM hw space pair ff osmall club
  refine_pack ⟨A,D,T,f,C',ba,sharp,space,fn,club',good,fun Y hY => ?_⟩
  obtain_dep ⟨inC,closed⟩ := (read' Y).mp hY
  obtain_dep ⟨N,d,S,sub,elem,base,_,trace⟩ := read Y inC
  have eq : Y = N := Z.1.eq_of_same_members _ _ fun a =>
    (trace a).trans ⟨And.left,fun h => ⟨h,sub.subset a h⟩⟩
  subst N
  have fs : Fs_closed_d I ω f Y := by
    intro n s x hn sy sx
    have st := (space s).mpr ⟨n,hn,sy.mono_target_l I sub.subset⟩
    obtain_dep ⟨p,pr⟩ := (I).total o s
    have pP := (pair p).mpr ⟨o,(sing o).mpr rfl,s,st,pr⟩
    exact closed x ⟨n,s,o,p,hn,sy,(sing o).mpr rfl,pr,
      (graph p x).mpr ⟨pP,(sat p x).mpr ⟨s,pr,sx⟩⟩⟩
  exact_pack ⟨⟨c,R,d,S,src,sub,elem⟩,
    base ω ((ins₂ ω).mpr (.inl ((ins₁ ω).mpr (.inl ((ins₀ ω).mpr (.inr rfl)))))),
    base χ ((ins₂ χ).mpr (.inl ((ins₁ χ).mpr (.inr rfl)))),base α₀ ((ins₂ α₀).mpr (.inr rfl)),fs,good Y fs⟩

set_option maxHeartbeats 400000 in
/-- 好壳上被实际滤子接受的正负根，分别给出同一地面蓝图的成员与非成员。 -/
theorem cr_good_shell_sign_l {ω χ α₀ X D Y N F w κ α U q t b τ p H S x : M.Domain}
    (good : ¬ Cr_bad_shell_d I ω χ α₀ X D Y)
    (elem : Bh_elem_d I ω X Y) (count : M.CardinalLessOrEqual I Y ω)
    (wy : M.mem ω Y) (χy : M.mem χ Y) (ay : M.mem α₀ Y)
    (tr : M.TransitiveSet N) (iso : Mc_iso_d Y N F)
    (ww : Rd_entry_d ω w F) (kk : Rd_entry_d χ κ F) (aa : Rd_entry_d α₀ α F)
    (rank : V_d I κ U) (qu : M.mem q U) (tu : M.mem t U)
    (qn : M.mem q N) (tn : M.mem t N) (bn : M.mem b N) (τn : M.mem τ N)
    (pn : M.mem p N) (wn : M.mem w N) (an : M.mem α N) (sn : M.mem S N)
    (O : Cond_order_d M q t q) (g : Gset_d q t q N H) (bh : M.mem b H) (ph : M.mem p H)
    (supp : Supp_d M q S) (value : Nv_value_d H S τ x) (s : Bool)
    (root : Lr_env_d N (fun _ => N) (cr_query_force_m s)
      (Fin.cases q (Fin.cases t (Fin.cases w (Fin.cases α (Fin.cases b
        (Fin.cases τ (fun _ => p)))))))) :
    if s then M.mem x D else ¬ M.mem x D := by
  have reject (h : Cr_bad_witness_d N U w α D) : False :=
    good ⟨elem,count,wy,χy,ay,N,F,w,κ,α,U,⟨tr,iso⟩,ww,kk,aa,rank,h⟩
  let a : Fin 7 → M.Domain := Fin.cases q (Fin.cases t (Fin.cases w (Fin.cases α
    (Fin.cases b (Fin.cases τ (fun _ => p))))))
  have lift {v : Fin 7 → M.Domain} (eq : ∀ i, a i = v i) :
      Lr_env_d N (fun _ => N) (cr_query_force_m s) v :=
    (funext eq) ▸ (show Lr_env_d N (fun _ => N) (cr_query_force_m s) a from root)
  cases s with
  | true =>
    apply Classical.byContradiction
    intro missing
    refine reject ⟨q,t,b,τ,p,H,S,x,qu,tu,qn,tn,bn,τn,pn,wn,an,sn,O,g,bh,ph,supp,value,Or.inl ⟨?_,missing⟩⟩
    exact lift (fun j => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) j)
  | false =>
    intro member
    refine reject ⟨q,t,b,τ,p,H,S,x,qu,tu,qn,tn,bn,τn,pn,wn,an,sn,O,g,bh,ph,supp,value,Or.inr ⟨?_,member⟩⟩
    exact lift (fun j => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))))) j)

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpGoodClubPoints
