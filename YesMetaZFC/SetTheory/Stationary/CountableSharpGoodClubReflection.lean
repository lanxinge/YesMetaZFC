import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClub
import YesMetaZFC.Model.SetTheory.ProjectReflection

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
  obtain ⟨F,elem,params,ext,u,onto⟩ := countable_parameters_l M CM.1 a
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
  obtain ⟨hw,seq,fn,empty,row,lim,bound,below,meas,rankm,κa,αm,wa,ra,sa,rU,bU,sU,prod,rK,pK,rK',
    δκ,wdδ,rδ,xV,carrier,order,χδ,wχ,rχ,sχ,rV,sub,tr,src,dst,m₀,m₁,map,wx,χx,ax₀,fix,eα⟩ := b'
  let H := smdl_structure_l I (R := ξ.bound 15) src.1.2.1
  let Q := smdl_structure_l I (R := ξ.bound 21) dst.1.2.1
  have total (x : H.Domain) : ∃ y : Q.Domain, Rd_entry_d x.val y.val (ξ.bound 25) := by
    obtain ⟨y,hy,edge⟩ := map.1.1.2.2 x.val x.property
    exact ⟨⟨y,hy⟩,edge⟩
  obtain ⟨e,graph⟩ := Classical.axiomOfChoice total
  have el : @Pe_d H Q e := fun φ hc ρ =>
    smap_source_l I ZN hw src.1 dst.1 map φ hc ρ (image_env_l e ρ) (fun i => graph (ρ.bound i))
  have fx (x : H.Domain) (hx : N.mem x.val (ξ.bound 12)) : (e x).val = x.val :=
    map.1.1.1.2 _ _ _ (graph x) (fix x.val hx)
  have ew := fx ⟨ξ.bound 0,wx⟩ (ZF.v_ordinal_mem_l I ZN rV wχ)
  have ea := map.1.1.1.2 _ _ _ (graph ⟨ξ.bound 16,ax₀⟩) eα
  obtain ⟨A,D,T,f,ba,sharp,space,ff,good⟩ :=
    cr_good_club_countable_l CN u onto hw seq fn empty row lim bound below meas ax rankm κa αm wa ra sa
      rU bU sU prod rK pK rK' δκ wdδ rδ xV carrier order χδ wχ rχ sχ rV sub tr src dst ⟨wx,χx,ax₀⟩
      (ZFC.models_zf_l (m₀.native_l I ZN hw)) (ZFC.models_zf_l (m₁.native_l I ZN hw)) e el fx ew ea
  let φ := cr_good_club_m (.bound (0 : Fin 26)) (.bound 11) (.bound 16) (.bound 13) (.bound 22)
  have closed : φ.FreeClosed := cr_good_club_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have goodN := (cr_good_club_sat_l ZN ξ ..).mpr ⟨A,D,T,f,ba,sharp,space,ff,good⟩
  exact (cr_good_club_sat_l Z ζ ..).mp ((submodel_formula_l F elem CM.1 ext φ closed ξ).mp goodN)

end YesMetaZFC.SetTheory.Stationary
