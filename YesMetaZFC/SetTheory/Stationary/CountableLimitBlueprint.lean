import YesMetaZFC.SetTheory.Stationary.CountableLimitRelative
import YesMetaZFC.SetTheory.Stationary.CountableLimitRealBase
import YesMetaZFC.SetTheory.Stationary.CountableLimitReals
import YesMetaZFC.Model.SetTheory.EM.InternalTailCertificate
import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Relative.Hierarchy
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalDefinition
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport
import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 可测源的实际相对 Jensen 蓝图在低塔极限中的像

产生不可分辨元的同一个正规测度保留在原始极限内部，和蓝图共用原地嵌入。
外层取值只读取实际坍塌中的成员关系。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

noncomputable def Cr_task_domain_d {𝒞 : OrderedPairConvention} (P : 𝒞.Interpretation M) (ω B J : M.Domain) : Prop :=
  ∃ C Q T, Scode_d P ω C ∧ Fseq_space_d P ω B Q ∧ M.IsCartesianProduct P T C ω ∧ M.IsCartesianProduct P J T Q

section
variable (z : M.Models ZF)

/-- 完整任务域包含全部内部公式码、不可分辨元数和有限实参数列。 -/
set_predicate Cr_tasks_native_d / cr_tasks_m (ω B J) in M using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) satisfies cr_tasks_read_l :=
  ⟪∃ C Q T,
    Scode_d(ω, C) ∧ Fseq_space_d(ω, B, Q) ∧
    Formula.satisfies_isCartesianProduct_iff(T, C, ω) ∧
    Formula.satisfies_isCartesianProduct_iff(J, T, Q)⟫

end

theorem cr_tasks_sat_l (z : M.Models ZF) {n} (σ : Env M n) (ω B J : Term n) :
    Formula.satisfies σ (cr_tasks_m ω B J) ↔
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP z)) (ω.eval σ) (B.eval σ) (J.eval σ) :=
  cr_tasks_read_l z σ ω B J

section
variable (z : M.Models ZF)

set_predicate cr_ind_native_d / cr_ind_m (ω c X B H) in M using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) satisfies cr_ind_native_sat_l :=
  ⟪∀ a l F r i m p s t,
    Sformula_d(ω, a, l, F, r) → i ∈ ω → m ∈ ω →
    fn0_sat_l(m, B, p) → fn0_sat_l(i, H, s) → fn0_sat_l(i, H, t) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(s, i) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(t, i) →
    (mc_truth_sat_l(ω, c, X, B, B, i, a, p, s) ↔
    mc_truth_sat_l(ω, c, X, B, B, i, a, p, t))⟫

end

theorem cr_ind_sat_l (z : M.Models ZF) {n} (σ : Env M n) (ω c X B H : Term n) :
    Formula.satisfies σ (cr_ind_m ω c X B H) ↔
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) (ω.eval σ) (c.eval σ) (X.eval σ)
        (B.eval σ) (B.eval σ) (H.eval σ) := by
  simp only [cr_ind_m,Mc_indiscernible_d,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_iff_iff,sformula_sat_l (kp_pair_l (ZF.modelsKP z)) z.1,
    fn0_sat_l z.1,Formula.satisfies_isIncreasingOrdinalSequence_iff (kp_pair_l (ZF.modelsKP z)) z.1,
    mc_truth_sat_l (kp_pair_l (ZF.modelsKP z)) z.1,Definitional.Term.eval_weaken]
  rfl

/-- 齐化针对完整相对构造层。蓝图自身的秩只由公式及有限实参数决定。 -/
theorem cr_blueprint_source_l {ω m W B : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d I m W) (meas : Measurable_d I m)
    (hb : Baire_d I ω B) :
    ∃ S X c R H J d, Tc_d (M := M) B S ∧ Relative.Ja_value_d S m X ∧
      Smem_d I c X R ∧ Mc_indiscernible_d I ω c X B B H ∧
      Cr_task_domain_d I ω B J ∧ Bp_set_d I ω c X B B H J d ∧
      M.mem S W ∧ M.mem J W ∧ M.mem d W ∧ M.MemberSubset H m ∧ ∃ f,
        M.IsSetBijectionFromTo I f m H ∧ M.IsIncreasingOrdinalSequence I f m ∧
        Ep_ready_d I ω m c X B B H ∧ ∃ U, Nm_measure_d m U ∧ M.mem H U := by
  obtain_dep ⟨_,above,regular,strong,_⟩ := measurable_fully_jonsson_l hZFC hw meas
  have hwW := ZF.v_ordinal_mem_l I Z rank above
  have hBW := ZF.v_function_space_mem_l I Z rank regular.isLimitOrdinal hwW (fun _ hx => hx) hb.2
  obtain_dep ⟨β,hβ,card⟩ := ZFC.inaccessible_member_small_l hZFC hw above regular strong rank hBW
  obtain_dep ⟨μ,hμ,infinite,small,_⟩ := ZF.common_cardinal_l I Z (v_ordinal_l I rank) above hβ hβ
  obtain_dep ⟨f,hf⟩ := card
  obtain_dep ⟨g,hg⟩ := small
  have bound := ZF.exists_compositionInjection Z I hf hg
  obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l I Z B
  obtain_dep ⟨δ,Y,hδ,rY,BY⟩ := (ZF.v_unfold_l I Z rank B).mp hBW
  obtain_dep ⟨ε,hε,hδε⟩ := regular.isLimitOrdinal.2.2 δ hδ
  obtain_dep ⟨V,rV⟩ := ZF.v_exists_l I Z ((v_ordinal_l I rank).mem hε)
  have BV := (ZF.v_unfold_l I Z rV B).mpr ⟨δ,Y,hδε,rY,BY⟩
  have hSW := v_subset_mem_l I rank (ZF.v_mem_l I Z rV rank hε) (tc.2.2 V (v_transitive_l I rV) BV)
  let kp := ZF.models_kpi_l Z
  obtain_dep ⟨X,level⟩ := Relative.ja_value_exists_l S kp m
  obtain_dep ⟨c,R,smdl,read⟩ := smdl_membership_l I Z ⟨B,Relative.ja_seed_l S kp level B tc.2.1⟩
  obtain_dep ⟨U,H,k,C,Q,_,_,T,J,_,_,d,measure,hH,hk,inc,ind,family,bp,ready⟩ :=
    bp_measurable_ready_l (ZFC.models_zfdc_l hZFC) I hw meas hμ (c := c) (X := X) (u := B) infinite bound
  have lim := regular.isLimitOrdinal
  have hC := scode_rank_mem_l Z hw lim rank hwW family.codes
  have hQ := ZF.v_fseq_mem_l I Z rank lim hw hwW hBW family.params
  have hT := ZF.v_product_mem_l I Z rank lim hC hwW family.labels
  have hJ := ZF.v_product_mem_l I Z rank lim hT hQ family.domain
  exact_pack ⟨S,X,c,R,H,J,d,tc,level,⟨smdl,read⟩,ind,⟨C,Q,T,family.codes,family.params,family.labels,family.domain⟩,bp,hSW,hJ,
    v_subset_mem_l I rank hJ (fun x hx => ((bp x).mp hx).1),measure.ultra.1.1 H hH,k,hk,inc,ready,U,measure,hH⟩

variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local notation "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))
local notation "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

private theorem cr_image_unique_l {x : M.Domain} {p r : (N).Domain}
    (ip : Cr_image_d hZFC h x p) (ir : Cr_image_d hZFC h x r) : p = r :=
  cr_to_high_injective_l Z h.order h.generic ω η ((ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ip ir).mpr rfl)

/-- 实际地面蓝图及其完整任务域，连同原始极限中的常值像。 -/
noncomputable def Cr_ground_blueprint_d (w J d : (N).Domain) (Jg dg : M.Domain) : Prop :=
  Cr_image_d hZFC h ω w ∧ Cr_image_d hZFC h Jg J ∧ Cr_image_d hZFC h dg d ∧
  M.mem Jg W ∧ M.MemberSubset dg Jg ∧
  ∃ B S X c R H, Baire_d I ω B ∧ Tc_d (M := M) B S ∧ Relative.Ja_value_d S m X ∧
    Smem_d I c X R ∧ Cr_task_domain_d I ω B Jg ∧ Bp_set_d I ω c X B B H Jg dg ∧
    Mc_indiscernible_d I ω c X B B H ∧ Ep_ready_d I ω m c X B B H ∧ M.mem S W ∧
    ∃ f U, M.IsSetBijectionFromTo I f m H ∧ M.IsIncreasingOrdinalSequence I f m ∧
      Nm_measure_d m U ∧ M.mem H U

/-- 在同一次坍塌中构造 B_N。全部任务码使用同一个真实实数基集，源真值仍在原始极限的相对层中读取。 -/
theorem cr_rank_blueprint_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (meas : Measurable_d I m) {A₀ q C S₀ V F C₁ S₁ j f D : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A₀ q C S₀) (iso : Wc_iso_d C S₀ V F)
    (lo : Wc_iso_d C₁ S₁ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₁ C)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (nd : Nonempty {x // E.mem x D}) (model : (rt_model_l D nd).Models ZFC) :
    ∃ (A BN T H' g' S' Y : E.Domain) (w r t S X c H J d g R' : (N).Domain),
      Cr_image_d hZFC h m t ∧ Tc_d (M := N) r S ∧ Relative.Ja_value_d S t X ∧
      Tc_d (M := E) A S' ∧ Relative.Ja_value_d S' (e m) Y ∧
      (∀ x, E.mem x Y ↔ ∃ p, (N).mem p X ∧ Cr_rank_copy_d hZFC h e q j f p x) ∧
      V_d I₁ t b ∧ (N).TransitiveSet b ∧ (N).MemberSubset X b ∧
      (∃ ny : Nonempty {x // E.mem x Y}, (rt_model_l Y ny).Models ZF ∧
        ∃ s : (rt_model_l Y ny).Domain, s.val = S' ∧ ∀ x, Relative.La_d s x) ∧
      Smem_d I₁ c X R' ∧ Baire_d I₁ w r ∧
      Cr_rank_copy_d hZFC h e q j f w (e ω) ∧
      (Acc M.mem ω → Acc E.mem (e ω)) ∧
      (∃ hwX : (N).mem w X, ∃ hrX : (N).mem r X, ∃ nx : Nonempty {p // (N).mem p X},
        ∃ zX : (rt_model_l X nx).Models ZF,
          Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,hwX⟩ : (rt_model_l X nx).Domain) ⟨r,hrX⟩ ∧
          (∀ x : (rt_model_l X nx).Domain, Op_d (⟨r,hrX⟩ : (rt_model_l X nx).Domain) x) ∧
          ∃ s : (rt_model_l X nx).Domain, s.val = S ∧ ∀ x, Relative.La_d s x) ∧
      (N).IsSetBijectionFromTo I₁ g t H ∧ (N).IsIncreasingOrdinalSequence I₁ g t ∧
      E.MemberSubset H' (e m) ∧ E.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP hE)) g' (e m) H' ∧
      (∀ x y z w, E.mem x y → Rd_entry_d x z g' → Rd_entry_d y w g' → E.mem z w) ∧
      (∀ x, E.mem x H' ↔ ∃ p, (N).mem p H ∧ Cr_rank_copy_d hZFC h e q j f p x) ∧
      (∀ x y, Rd_entry_d x y g' ↔ ∃ p r, Cr_rank_copy_d hZFC h e q j f p x ∧
        Cr_rank_copy_d hZFC h e q j f r y ∧ Rd_entry_d p r g) ∧
      Cr_rank_copy_d hZFC h e q j f J T ∧ Cr_rank_copy_d hZFC h e q j f d BN ∧ E.mem BN D ∧
      Cr_rank_copy_d hZFC h e q j f r A ∧
      (∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x) ∧
      Mc_indiscernible_d I₁ w c X r r H ∧ Cr_task_domain_d I₁ w r J ∧ Bp_set_d I₁ w c X r r H J d ∧
      Ep_ready_d I₁ w t c X r r H ∧ (∃ U, Nm_measure_d t U ∧ (N).mem H U) ∧
      (∀ x, E.mem x BN ↔ ∃ p, Cr_rank_copy_d hZFC h e q j f p x ∧
        (N).mem p J ∧ Bp_truth_d I₁ w c X r r H p) ∧
      ∃ Jg dg, Cr_ground_blueprint_d hZFC h w J d Jg dg := by
  obtain_dep ⟨_,above,regular,strong,_⟩ := measurable_fully_jonsson_l hZFC h.omega meas
  obtain_dep ⟨B,space⟩ := ZF.exists_functionSpace Z I ω ω
  have groundBaire : Baire_d I ω B := ⟨h.omega,space⟩
  obtain_dep ⟨Sg,Xg,cg,Rg,Hg,Jg,dg,tc,level,source,ind,tasks,bp,hS,hJ,hd,subH,gg,bijection,increasing,ready,U,measure,hU⟩ :=
    cr_blueprint_source_l hZFC h.omega h.rank meas groundBaire
  obtain_dep ⟨A,w,r,iw,rb,wcopy,rA,read,_⟩ := cr_rank_reals_l hZFC h hE e inj full above regular strong ib lo.transitive rel nd model
  have aw (x : M.Domain) (a : Acc M.mem x) : Acc E.mem (e x) := by
    induction a with
    | intro x _ ih =>
      refine .intro _ (fun y hy => ?_)
      obtain ⟨p,hp,rfl⟩ := (full x y).mp hy
      exact ih p hp
  let σ : Env M 12 := ⟨fun i => [ω,B,m,Sg,Xg,cg,Hg,Jg,dg,gg,Rg,U].get i,fun _ => ω⟩
  obtain_dep ⟨p,images⟩ := wt_collect_l (fun i => cr_image_total_l hZFC h (σ.bound i))
  let τ : Env (N) 12 := ⟨p,fun _ => w⟩
  have move {φ : Formula 1 12} (closed : φ.FreeClosed) (truth : Formula.satisfies σ φ) :=
    (cr_ground_elementary_l hZFC h φ closed σ τ images).mp truth
  have sameω : τ.bound 0 = w := cr_image_unique_l hZFC h (images 0) iw
  have space' := (baire_sat_l I₁ NZ.1 τ (.bound 0) (.bound 1)).mp
    (move (baire_free_l (𝒞 := kpair_convention_l) _ _ rfl rfl)
      ((baire_sat_l I Z.1 σ (.bound 0) (.bound 1)).mpr groundBaire))
  have sameR : τ.bound 1 = r := by
    change Baire_d I₁ (τ.bound 0) (τ.bound 1) at space'
    rw [sameω] at space'
    exact NZ.1.eq_of_same_members _ _ fun x => (space'.2 x).trans (rb.2 x).symm
  have rawTC := (tc_sat_l τ (.bound 1) (.bound 3)).mp
    (move (tc_m_freeClosed _ _ rfl rfl) ((tc_sat_l σ (.bound 1) (.bound 3)).mpr tc))
  have rawLevel := (Relative.ja_value_sat_l τ (.bound 3) (.bound 2) (.bound 4)).mp
    (move (Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl)
      ((Relative.ja_value_sat_l σ (.bound 3) (.bound 2) (.bound 4)).mpr level))
  have rawSource := (smem_sat_l I₁ τ (.bound 5) (.bound 4) (.bound 10)).mp
    (move (smem_m_freeClosed (𝒞 := kpair_convention_l) _ _ _ rfl rfl rfl)
      ((smem_sat_l I σ (.bound 5) (.bound 4) (.bound 10)).mpr source))
  have rawInd := (cr_ind_sat_l NZ τ (.bound 0) (.bound 5) (.bound 4) (.bound 1) (.bound 6)).mp
    (move (cr_ind_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
      ((cr_ind_sat_l Z σ (.bound 0) (.bound 5) (.bound 4) (.bound 1) (.bound 6)).mpr ind))
  have rawTasks := (cr_tasks_sat_l NZ τ (.bound 0) (.bound 1) (.bound 7)).mp
    (move (cr_tasks_m_freeClosed _ _ _ rfl rfl rfl)
      ((cr_tasks_sat_l Z σ (.bound 0) (.bound 1) (.bound 7)).mpr tasks))
  have rawBij := (Formula.satisfies_isBijectionFromTo_iff I₁ NZ.1 τ (.bound 9) (.bound 2) (.bound 6)).mp
    (move (Formula.isBijectionFromTo_freeClosed kpair_convention_l _ _ _ rfl rfl rfl)
      ((Formula.satisfies_isBijectionFromTo_iff I Z.1 σ (.bound 9) (.bound 2) (.bound 6)).mpr bijection))
  have rawInc := (Formula.satisfies_isIncreasingOrdinalSequence_iff I₁ NZ.1 τ (.bound 9) (.bound 2)).mp
    (move (Formula.isIncreasingOrdinalSequence_freeClosed kpair_convention_l _ _ rfl rfl)
      ((Formula.satisfies_isIncreasingOrdinalSequence_iff I Z.1 σ (.bound 9) (.bound 2)).mpr increasing))
  have rawMeasure := (nm_measure_sat_l NZ.1 τ (.bound 2) (.bound 11)).mp
    (move (nm_measure_m_freeClosed _ _ rfl rfl)
      ((nm_measure_sat_l Z.1 σ (.bound 2) (.bound 11)).mpr measure))
  have rawHU := (Formula.satisfies_mem_iff τ (.bound 6) (.bound 11)).mp
    (move ⟨rfl,rfl⟩ ((Formula.satisfies_mem_iff σ (.bound 6) (.bound 11)).mpr hU))
  have rawReady := (ep_ready_sat_l I₁ NZ.1 τ (.bound 0) (.bound 2) (.bound 5) (.bound 4)
      (.bound 1) (.bound 1) (.bound 6)).mp
    (move (ep_ready_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)
      ((ep_ready_sat_l I Z.1 σ (.bound 0) (.bound 2) (.bound 5) (.bound 4)
        (.bound 1) (.bound 1) (.bound 6)).mpr ready))
  have rawBP := (bp_set_sat_l I₁ NZ.1 τ (.bound 0) (.bound 5) (.bound 4) (.bound 1) (.bound 1)
      (.bound 6) (.bound 7) (.bound 8)).mp
    (move (bp_set_m_freeClosed (𝒞 := kpair_convention_l) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
      ((bp_set_sat_l I Z.1 σ (.bound 0) (.bound 5) (.bound 4) (.bound 1) (.bound 1)
        (.bound 6) (.bound 7) (.bound 8)).mpr bp))
  change Bp_set_d I₁ (τ.bound 0) (τ.bound 5) (τ.bound 4) (τ.bound 1) (τ.bound 1)
    (τ.bound 6) (τ.bound 7) (τ.bound 8) at rawBP
  change Tc_d (M := N) (τ.bound 1) (τ.bound 3) at rawTC
  change Mc_indiscernible_d I₁ (τ.bound 0) (τ.bound 5) (τ.bound 4) (τ.bound 1) (τ.bound 1) (τ.bound 6) at rawInd
  change Cr_task_domain_d I₁ (τ.bound 0) (τ.bound 1) (τ.bound 7) at rawTasks
  change Ep_ready_d I₁ (τ.bound 0) (τ.bound 2) (τ.bound 5) (τ.bound 4)
    (τ.bound 1) (τ.bound 1) (τ.bound 6) at rawReady
  rw [sameω,sameR] at rawTasks
  rw [sameω,sameR] at rawInd
  rw [sameω,sameR] at rawBP
  rw [sameω,sameR] at rawReady
  rw [sameR] at rawTC
  obtain_dep ⟨T,Tcopy⟩ := (rel.left (τ.bound 7)).mp ((cr_image_member_l hZFC h (images 7) ib).mpr hJ)
  obtain_dep ⟨BN,Bcopy⟩ := (rel.left (τ.bound 8)).mp ((cr_image_member_l hZFC h (images 8) ib).mpr hd)
  have Bmem := (rel.right BN).mpr ⟨_,Bcopy⟩
  obtain_dep ⟨H',g',sub,bij,inc,hread,gread⟩ := cr_rank_enumeration_l hZFC h hE e inj full meas quot iso lo map ib
    (images 2) rel (images 6) (images 9) subH bijection.1.1 rawBij rawInc
  obtain_dep ⟨S',Scopy⟩ := (rel.left (τ.bound 3)).mp ((cr_image_member_l hZFC h (images 3) ib).mpr hS)
  obtain_dep ⟨rank,tb,nb,modelb⟩ := cr_rank_model_l hZFC h iw (images 2) ib above regular strong
  have TC := cr_rank_real_tc_l hZFC h rel tb lo.transitive rb rawTC rA Scopy
  have height := cr_rank_height_l hZFC h hE e inj full meas quot iso lo map ib rel
  obtain_dep ⟨Y,level',within,yread⟩ := cr_rank_relative_l hZFC h hE rel rank lo.transitive nb nd
    (ZFC.models_zf_l modelb) (ZFC.models_zf_l model) Scopy rawLevel height
  let ξ : Env M 1 := ⟨fun _ => m,fun _ => m⟩
  let z := ZF.modelsKP hE
  have om : E.IsOrdinal (e m) := (KP.ord0_sat_l z (image_env_l e ξ) .newest).mp
    ((delta0_image_l e inj full (KP.ord0_delta_l .newest) ξ).mp
      ((KP.ord0_sat_l (ZF.modelsKP Z) ξ .newest).mpr meas.1.1))
  let S₀ : (rt_model_l D nd).Domain := ⟨S',(rel.right _).mpr ⟨_,Scopy⟩⟩
  have ZY := Relative.ja_level_zf_l hE lo.transitive nd (ZFC.models_zf_l model) S₀ TC.1 om
    (fun x => (height x).symm) level'
  let t := τ.bound 2
  let X := τ.bound 4
  let s := τ.bound 3
  have ot := v_ordinal_l I₁ rank
  let s₁ : (rt_model_l b nb).Domain := ⟨s,(rel.left s).mpr ⟨S',Scopy⟩⟩
  have hcut x : (N).mem x t ↔ (N).mem x b ∧ (N).IsOrdinal x := ⟨fun hx =>
    ⟨ZF.v_ordinal_mem_l I₁ NZ rank hx,ot.mem hx⟩,fun h => ZF.v_ordinal_height_l NZ rank h.2 h.1⟩
  obtain_dep ⟨nx,zX,s₂,s₂s,build⟩ := Relative.ja_level_zf_l NZ tb nb (ZFC.models_zf_l modelb)
    s₁ rawTC.1 ot hcut rawLevel
  have trX := Relative.ja_transitive_l s (ZF.models_kpi_l NZ) rawTC.1 rawLevel
  have wt : (N).mem w t := sameω ▸
    (Formula.satisfies_mem_iff τ (.bound 0) (.bound 2)).mp
      (move ⟨rfl,rfl⟩ ((Formula.satisfies_mem_iff σ (.bound 0) (.bound 2)).mpr above))
  have hwX := Relative.ja_ordinal_subset_l (ZF.models_kpi_l NZ) rawTC.1 ot rawLevel w wt
  have hrX := Relative.ja_seed_l s (ZF.models_kpi_l NZ) rawLevel r rawTC.2.1
  have code := Relative.ja_rt_op_l NZ rb.1 (fun x _ => rb.2 x) rawTC trX nx zX hwX hrX s₂ s₂s build
  refine_pack ⟨A,BN,T,H',g',S',Y,w,r,τ.bound 2,τ.bound 3,τ.bound 4,τ.bound 5,τ.bound 6,τ.bound 7,τ.bound 8,
    τ.bound 9,τ.bound 10,images 2,rawTC,rawLevel,TC,level',yread,rank,tb,within,ZY,rawSource,rb,wcopy,aw ω,
    ⟨hwX,hrX,nx,zX,code.1,code.2,s₂,s₂s,build⟩,rawBij,rawInc,sub,bij,inc,hread,gread,
    Tcopy,Bcopy,Bmem,rA,read,rawInd,rawTasks,rawBP,rawReady,⟨τ.bound 11,rawMeasure,rawHU⟩,fun x => ?_,
    Jg,dg,iw,images 7,images 8,hJ,(fun x hx => ((bp x).mp hx).1),
    B,Sg,Xg,cg,Rg,Hg,groundBaire,tc,level,source,tasks,bp,ind,ready,hS,gg,U,bijection,increasing,measure,hU⟩
  constructor
  · intro hx
    obtain_dep ⟨z,zx⟩ := (rel.right x).mp (lo.transitive BN Bmem x hx)
    exact ⟨z,zx,(rawBP z).mp ((rel.compare z _ x BN zx Bcopy).2.mpr hx)⟩
  · rintro ⟨z,zx,hz⟩
    exact (rel.compare z _ x BN zx Bcopy).2.mp ((rawBP z).mpr hz)

end YesMetaZFC.SetTheory.Stationary
