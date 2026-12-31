import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Visibility
import YesMetaZFC.Model.SetTheory.Multiverse.ExtensionTrace

/-! # 非标准地模型中的实际 Laver 泛型

使用原库的标准系统和新鲜函数定义。完整型属于地面的标准系统，
这里只涉及标准公式，不要求地面实现这些型。密度零理想给出无额外假设的例子。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Multiverse
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.SmallGraph YesMetaZFC.SetTheory.InnerModel
universe u v

/-- S 是任意外部选出的高度族。一份共同记录是一张旧的子图，
它与 f 处处相容，并覆盖 S 中每个高度以前的全部图项。 -/
defₛ Common_l {M : Structure.{u}} {N : Structure.{v}} (I : kpair_convention_l.Interpretation N)
    (e : M.Domain → N.Domain) (f : N.Domain) (S : M.Domain → Prop) : Prop :=
  ∃ g, N.IsSetRelation I (e g) ∧
    (∀ i y, N.PairMember I i y (e g) → N.PairMember I i y f) ∧
    ∀ a, S a → ∀ i y, N.mem i (e a) → N.PairMember I i y f → N.PairMember I i y (e g)

/-- 对任意模型内的序数及新鲜函数，共同旧记录存在恰好等价于高度族有界。
不要求 S 是模型中的集合，也不要求该序数在外部良基。 -/
theoremₛ common_iff_l {M : Structure.{u}} {N : Structure.{v}}
    {I : kpair_convention_l.Interpretation N}
    (K : M.Models KP) (W : Extensional N) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {κ : M.Domain} {f : N.Domain} (o : M.IsOrdinal κ)
    (fresh : Fresh_l M N I (fun x y => e x = y) κ f)
    (S : M.Domain → Prop) (sub : ∀ a, S a → M.mem a κ) :
    Common_l I e f S ↔ ∃ b, M.mem b κ ∧ ∀ a, S a → ¬ M.mem b a := by
  obtain ⟨_,rfl,fn,dom,_,seg,new⟩ := fresh
  constructor
  · rintro ⟨g,rel,part,read⟩
    apply Classical.byContradiction
    intro cofinal
    apply new
    refine ⟨g,Structure.IsSetRelation.eq_of_pairMember_iff W rel fn.1
      (fun i y => ⟨part i y,fun p => ?_⟩)⟩
    obtain ⟨b,mb,rfl⟩ := (full κ i).mp ((dom i).mpr ⟨y,p⟩)
    apply Classical.byContradiction
    intro no
    exact cofinal ⟨b,mb,fun a sa ba => no (read a sa _ y ((image_member_l e ei full).mpr ba) p)⟩
  · rintro ⟨b,mb,bound⟩
    obtain ⟨g,_,rfl,cut⟩ := seg (e b) ((image_member_l e ei full).mpr mb)
    refine ⟨g,cut.1,fun i y h => ((cut.2 i y).mp h).2,?_⟩
    intro a sa i y ia p
    refine (cut.2 _ _).mpr ⟨?_,p⟩
    obtain ⟨x,xa,rfl⟩ := (full a i).mp ia
    apply (image_member_l e ei full).mpr
    rcases KP.ordinal_trichotomy_l K (o.mem (sub a sa)) (o.mem mb) with rfl | ab | ba
    · exact xa
    · exact (o.mem mb).transitive a ab x xa
    · exact (bound _ sa ba).elim

/-- 一份实际的完整树表示、泛型滤与新鲜函数。保留所有地序数的长度判据。 -/
defₛ Reading_l (M : Structure.{u}) (Z : M.Models ZFC) (ω J : M.Domain) : Prop :=
  let z := ZFC.models_zf_l Z
  let I := kp_pair_l (ZF.modelsKP z)
  ¬ Omega_std_d ω ∧
  ∃ F B R, Lv_site_d I ω J F B R ∧ Lp_family_d I ω J F B ∧
    ∃ (U : M.Domain → Prop) (b : M.Domain) (e : M.Domain → Name_quot_l M B R B U),
      let E := extension_l M z B R B U
      E.Models ZFC ∧ (∀ S, Mv_ssy_d M S ↔ Mv_ssy_d E S) ∧
      Mv_saturated_d (FirstOrderSemantics.model_l E) ∧
      (∀ {Δ : Logic.FirstOrder.SortContext ℒ}
        (η : Logic.FirstOrder.Env (FirstOrderSemantics.model_l E) [] Δ),
        Mv_ssy_d M (Mv_type_d η)) ∧
      ∃ W : World z B R U b e,
        (∀ δ, M.IsOrdinal δ → (InGeneric_l z W.cond W.generic δ ↔ M.IsCofinality I ω δ)) ∧
        E.IsOmega (e ω) ∧
        ∃ f, E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W.zf)) f (e ω) (e ω) ∧
          Fresh_l M E (kp_pair_l (ZF.modelsKP W.zf)) (Gval_d M B R B U) ω f ∧
          (∃ A, M.IsFunctionSpace I A ω ω ∧ ¬ E.mem f (e A)) ∧
          (∀ S : M.Domain → Prop, (∀ a, S a → M.mem a ω) →
            (Common_l (kp_pair_l (ZF.modelsKP W.zf)) e f S ↔
             ∃ c, M.mem c ω ∧ ∀ a, S a → ¬ M.mem c a)) ∧
          (∀ S, (∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ i, S i ↔ Match_l I ω J F U g i) ↔
            OldBounded_l M ω S) ∧
          ∀ i x, Entry_d E (e i) (e x) f ↔
            ∃ P, U P ∧ ∃ t, Lp_tree_d I ω J F P t ∧ M.PairMember I i x t

/-- 直接使用复宇宙中已有的泛型和同构，原模型与实际名字商共享标准系统。 -/
theoremₛ gh_laver_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    {ω J : M.native_l.Domain} (o : M.native_l.IsOmega ω)
    (j : Id_ideal_d ω J) (n : Id_nonprincipal_d ω J) :
    Reading_l M.native_l ((gh_sg_m hw).models_l (gh_family_code_l M hM).1) ω J := by
  let Z := (gh_sg_m hw).models_l (gh_family_code_l M hM).1
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  have ns := gh_nonstandard_l k o (gh_family_code_l M hM).2.1
  obtain ⟨F,B,R,site,full,_,O,_⟩ := general_l Z o j n
  have m := (site.site_l Z).full_l
  have ne : F ≠ B := fun r => KP.mem_irrefl_d k B (r ▸ m)
  obtain ⟨G,N,hN,h,sys⟩ := gh_sg_forcing_l hw M hM B R B O ⟨F,m,ne⟩
  obtain ⟨d,mem,inj,onto,_⟩ := mv_set_iso_l z O h
  obtain ⟨b,e,W⟩ := world_l z site.order_l h.1
  obtain ⟨ow,f,fn,fresh,stems⟩ := W.stem_union_l Z site full
  -- 将复宇宙的饱和性和标准系统沿商同构搬回真正的泛型扩张。
  obtain ⟨r,right⟩ := Classical.axiomOfChoice onto
  have ri : Function.Injective r := fun {x y} eq =>
    (right x).symm.trans ((congrArg d eq).trans (right y))
  have ro : Function.Surjective r := fun x => ⟨d x,inj (right (d x))⟩
  have sat := gh_mem_sat_l r ri ro (fun x y => by
    simpa only [right] using (mem (r x) (r y)).symm) (gh_family_code_l N hN).2.1
  have same := fun S => (sys S).trans (gh_mem_ssy_l d onto mem S).symm
  refine ⟨ns,F,B,R,site,full,_,b,e,preserves_zfc_l O Z h.1,same,sat,
    fun {_} η => (same _).mpr (gh_type_ssy_l (ZF.modelsKP W.zf) ow sat η),W,
    fun _ ord => site.generic_length_l Z h.1 ord,ow,f,fn,fresh,?_,?_,
    fun S => (site.agreement_l Z full h.1 S).1,stems⟩
  · obtain ⟨A,space⟩ := ZF.exists_functionSpace z (kp_pair_l k) ω ω
    refine ⟨A,space,fun inside => ?_⟩
    obtain ⟨g,_,eq⟩ := (W.full _ _).mp inside
    obtain ⟨_,_,_,_,_,_,new⟩ := fresh
    exact new ⟨g,(W.ground_iff_l g f).mpr eq⟩
  have old : Gval_d M.native_l B R B (fun p => (gh_sg_m hw).model.mem p.val G) =
      fun x y => e x = y := funext fun x => funext fun y => propext (W.ground_iff_l x y)
  rw [old] at fresh
  exact common_iff_l k W.zf.1 e W.inj W.full (o.isOrdinal k) fresh

/-- 由小图模型的一致性证书取得实际背景，再从内部的密度零理想取例。 -/
theoremₛ density_example_l :
    ∃ (M : Structure.{1}) (Z : M.Models ZFC) (ω J : M.Domain),
      (∃ a : Nat → M.Domain, Function.Surjective a) ∧
      Mv_saturated_d (FirstOrderSemantics.model_l M) ∧
      Dz_ideal_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω J ∧
      Reading_l M Z ω J := by
  obtain ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l sg_project_zfc.{0})
  obtain ⟨_,M,rfl,z,s,count⟩ :=
    gh_family_inhabited_l hw (FirstOrderSemantics.consistent_l sg_project_zfc.{0})
  have hM : Gh_family_d (gh_sg_m hw) M.code := ⟨M,rfl,z,s,count⟩
  let Z := (gh_sg_m hw).models_l z
  obtain ⟨ω,J,_,_,_,dz,_,site,_⟩ := question_7_18_l Z
  exact ⟨M.native_l,Z,ω,J,count,s,dz,gh_laver_l hw M hM site.1 site.2.1 site.2.2.1⟩

/-- 标准截面不可能是一张旧候选表的精确命中集，包括允许 J 小的整组候选。 -/
theoremₛ Lv_site_d.no_single_standard_l {M : Structure.{u}} (Z : M.Models ZFC)
    {I : kpair_convention_l.Interpretation M} {ω J F B R : M.Domain}
    (site : Lv_site_d I ω J F B R) (all : Lp_family_d I ω J F B)
    {U} (G : Generic_d M B R B U) (ns : ¬ Omega_std_d ω) :
    ¬ ∃ A, SmallRows_l I ω J F A ∧ ∀ i, Std_d i ↔ Hit_l I ω J F U A i := by
  intro contrary
  obtain ⟨_,X,_,_,trace⟩ := (site.agreement_l Z all G _).2.2.mp contrary
  obtain ⟨x,hx,out⟩ := std_overspill_l Z.1 site.1 ns (s := X) (fun i h => (trace i).mp h)
  exact out ((trace x).mpr hx)

/-- 同一条实际泛型枝。真前缀旧、标准系统不变。每个标准位置可单独预测，
一张旧表却无法恰好预测整个标准截面。对非标准位置，所有可定义预测都偏低。 -/
defₛ StandardBoundary_l (M : Structure.{u}) (Z : M.Models ZFC) (ω J : M.Domain)
    {Δ : Logic.FirstOrder.SortContext ℒ} (η : Logic.FirstOrder.Env (FirstOrderSemantics.model_l M) [] Δ) : Prop :=
  let z := ZFC.models_zf_l Z
  let I := kp_pair_l (ZF.modelsKP z)
  ¬ Omega_std_d ω ∧
  ∃ F B R X, Lv_site_d I ω J F B R ∧ Lp_family_d I ω J F B ∧ M.IsFunctionSpace I X F ω ∧
    ∃ (U : M.Domain → Prop) (b : M.Domain) (e : M.Domain → Name_quot_l M B R B U),
      let E := extension_l M z B R B U
      E.Models ZFC ∧ (∀ S, Mv_ssy_d M S ↔ Mv_ssy_d E S) ∧
      (¬ ∃ A, SmallRows_l I ω J F A ∧ ∀ i, Std_d i ↔ Hit_l I ω J F U A i) ∧
      ∃ W : World z B R U b e,
        let K := kp_pair_l (ZF.modelsKP W.zf)
        E.IsOmega (e ω) ∧ ∃ f, E.IsSetFunctionFromTo K f (e ω) (e ω) ∧
          Fresh_l M E K (Gval_d M B R B U) ω f ∧
          (∀ i x, Entry_d E (e i) (e x) f ↔
            ∃ P, U P ∧ ∃ t, Lp_tree_d I ω J F P t ∧ M.PairMember I i x t) ∧
          ∀ i, M.mem i ω → ∃ t k, M.IsSetFunctionFromTo I t i ω ∧ M.mem k ω ∧
            E.IsRestrictionOf K (e t) f (e i) ∧ Entry_d E (e i) (e k) f ∧
            Boundary_l I η X t k (Std_d i)

/-- 无须外给泛型。对任意地面真理想与任意有限参数，直接选择实现标准分界的泛型。 -/
theoremₛ standard_boundary_l {M : Structure.{u}} (Z : M.Models ZFC)
    (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (sat : Mv_saturated_d (FirstOrderSemantics.model_l M))
    {ω J : M.Domain} (hw : M.IsOmega ω) (ideal : Id_ideal_d ω J) (single : Id_nonprincipal_d ω J)
    {Δ : Logic.FirstOrder.SortContext ℒ} (η : Logic.FirstOrder.Env (FirstOrderSemantics.model_l M) [] Δ) :
    StandardBoundary_l M Z ω J η := by
  let z := ZFC.models_zf_l Z
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have ns := gh_nonstandard_l kp hw sat
  obtain ⟨F,B,R,site,all⟩ := full_presentation_l Z I hw ideal single
  obtain ⟨X,space⟩ := ZF.exists_functionSpace z I F ω
  obtain ⟨U,G,run⟩ := site.named_standard_cut_l Z all count sat space η
  obtain ⟨b,e,W⟩ := world_l z site.order_l G
  obtain ⟨ow,f,fn,fresh,read⟩ := W.stem_union_l Z site all
  refine ⟨ns,F,B,R,X,site,all,space,U,b,e,preserves_zfc_l W.cond Z G,
    ssy_forcing_l z hw ns W.cond G,site.no_single_standard_l Z all G ns,
    W,ow,f,fn,fresh,read,?_⟩
  intro i hi
  obtain ⟨t,k,step⟩ := site.step_exists_l Z all G hi
  obtain ⟨_,hk,_,history⟩ := step.history_l site Z
  obtain ⟨cut,entry⟩ := (W.step_iff_l Z site all fn read hi).mp step
  exact ⟨t,k,history,hk,cut,entry,run i t k step⟩

/-- 固定一个具体的非标准地模型和密度零理想。先给任意有限参数，再选泛型。 -/
theoremₛ density_standard_cut_l :
    ∃ (M : Structure.{1}) (Z : M.Models ZFC) (ω J : M.Domain),
      M.IsOmega ω ∧ (∃ d : Nat → M.Domain, Function.Surjective d) ∧
      Mv_saturated_d (FirstOrderSemantics.model_l M) ∧
      Dz_ideal_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω J ∧
      ∀ {Δ : Logic.FirstOrder.SortContext ℒ} (η : Logic.FirstOrder.Env (FirstOrderSemantics.model_l M) [] Δ),
        StandardBoundary_l M Z ω J η := by
  obtain ⟨M,Z,ω,J,count,sat,dz,_,_,_,_,site,_⟩ := density_example_l
  exact ⟨M,Z,ω,J,site.1,count,sat,dz,fun {_} η =>
    standard_boundary_l Z count sat site.1 site.2.1 site.2.2.1 η⟩

end YesMetaZFC.Model.Forcing.Internal.Laver
