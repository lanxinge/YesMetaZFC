import YesMetaZFC.SetTheory.Stationary.CountableRawLimit
import YesMetaZFC.SetTheory.Stationary.FullExtensionCorrespondence
import YesMetaZFC.SetTheory.Stationary.CountableStageLimit
import YesMetaZFC.SetTheory.Stationary.FullPModel

section _merged_0_CountableRankRepresentative
/-! # 原始直极限的低塔有界代表

先在原低塔内反射“属于 Vₘ 的常值像”，再在那里改写代表。
条件仍属于原低塔，正则性把改写后的整张图收入 Vₘ。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

/-- 直极限中的常值像由上方因子唯一识别。 -/
noncomputable def Cr_image_d (x : M.Domain) (p : (N).Domain) : Prop :=
  Ft_image_d Z h.order h.generic x ((k) p)

theorem cr_image_total_l (x : M.Domain) : ∃ p, Cr_image_d hZFC h x p := by
  obtain_dep ⟨o,_,ho⟩ := h.omega.1.1
  obtain_dep ⟨s,_⟩ := h.stage_l hZFC o ho
  let g := h.low_generic_l hZFC s
  obtain_dep ⟨p,image⟩ := ft_image_total_l Z s.order g x
  refine ⟨cr_stage_map_l hZFC h s p,?_⟩
  unfold Cr_image_d
  rw [cr_stage_high_l]
  exact ct_factor_image_l Z s.order g h.order h.generic image

/-- 保留来源阶段的条件资格，得到整个目标秩片段的有界代表。 -/
theorem cr_rank_rep_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) {p b : (N).Domain} {B : M.Domain}
    (image : Cr_image_d hZFC h B b) (sub : M.MemberSubset B W) (member : (N).mem p b) :
    ∃ s : Cr_stage_m Z ω η, ∃ r : Ft_rep_m I G,
      M.mem r.condition s.conditions ∧ M.mem r.graph W ∧ Fn0_d r.condition B r.graph ∧
      ft_class_l Z h.order h.generic r = (k) p := by
  obtain_dep ⟨s,p₀,eq⟩ := cr_stage_cover_l hZFC h p
  let g := h.low_generic_l hZFC s
  obtain ⟨b₀,i₀⟩ := ft_image_total_l Z s.order g B
  have ib := ct_factor_image_l Z s.order g h.order h.generic i₀
  have same := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ib image).mpr rfl
  have pm := (cr_to_high_member_l Z h.order h.generic ω η p b).mpr member
  rw [← same, ← eq, cr_stage_high_l] at pm
  have low := (ct_factor_member_l Z s.order g h.order h.generic h.omega s.rank s.carrier h.carrier p₀ b₀).mp pm
  obtain_dep ⟨r,er,fn⟩ := ft_image_representative_l Z s.order g i₀ low
  let t := ct_factor_rep_l Z r
  have ht : M.mem t.condition W :=
    ((h.carrier t.condition).mp (h.generic.proper _ t.generic).1).1
  obtain_dep ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l hZFC h.omega above regular strong h.rank ht
  obtain_dep ⟨_,_,_,graph⟩ := ZF.v_small_function_l Z regular hμ small ht h.rank (fn.mono_target_l I sub)
  refine_pack ⟨s,t,r.generic.1,graph,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩
  exact (congrArg (ct_factor_l Z s.order g h.order h.generic) er).trans
    ((cr_stage_high_l hZFC h s p₀).symm.trans (congrArg (k) eq))

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableRankRepresentative

section _merged_1_CountableRankCorrespondence
/-! # 两层直极限在目标秩段上的满对应

内部极限通过因子读取上商中的有界代表。正向保留原低塔条件，
反向从实际阶段像读取同一条件和函数图；相等与成员由同一个上商反射。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

noncomputable def Cr_rank_rel_d (e : M.Domain → E.Domain) (q j : E.Domain) (p : (N).Domain) (x : E.Domain) : Prop :=
  ∃ y, Rd_entry_d x y j ∧ Fe_corresponds_d Z h.order h.generic e W q ((k) p) y

theorem cr_rank_correspondence_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S V f : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C S) (iso : Wc_iso_d C S V f)
    {b : (N).Domain} (image : Cr_image_d hZFC h W b) :
    ∃ B F D T J O X p H S₀ π C₀ S₁ j,
      M.IsSetFunctionFromTo I F ω B ∧
      (∀ i Q, Rd_entry_d i Q F ↔ ∃ δ V, Rd_entry_d i δ η ∧ V_d I δ V ∧ Ct_carrier_d I ω V Q) ∧
      Fn0_d (e ω) D T ∧
      (∀ i Y, Rd_entry_d i Y T ↔ ∃ Q, Rd_entry_d i Q (e F) ∧ Fe_stage_d (e W) A q Q Y) ∧
      (∀ Y, E.mem Y J ↔ ∃ i, Rd_entry_d i Y T) ∧
      Di_system_d J O X p H S₀ ∧ Di_limit_d X p H S₀ π C₀ S₁ ∧ Wf_rel_d C₀ S₁ ∧
      E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₀ C ∧
      (∀ p, (N).mem p b ↔ ∃ x, Cr_rank_rel_d hZFC h e q j p x) ∧
      (∀ x, E.mem x C₀ ↔ ∃ p, Cr_rank_rel_d hZFC h e q j p x) ∧
      ∀ p r x y, Cr_rank_rel_d hZFC h e q j p x → Cr_rank_rel_d hZFC h e q j r y →
        (p = r ↔ x = y) ∧ ((N).mem p r ↔ Rd_entry_d x y S₁) := by
  obtain_dep ⟨B,F,D,T,J,O,X,p,H,S₀,π,C₀,S₁,j,_,fn,read,_,fnT,readT,range,system,limit,wf,map,
    _,_,onto,relation,_⟩ := ct_stage_limit_l Z hE e inj full h.heights h.boundRank h.bound quot iso
  have entries := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1
  have decode {y} (hy : ∃ x, Rd_entry_d x y j) : ∃ r : Cr_rep_m Z ω η G,
      Fe_bounded_d Z W r.val ∧ Rd_entry_d (e r.val.graph) y q := by
    obtain_dep ⟨Y,hY,hy⟩ := (onto y).mp hy
    obtain_dep ⟨l,edge⟩ := (range Y).mp hY
    obtain_dep ⟨Q,hQ,stage⟩ := (readT l Y).mp edge
    obtain_dep ⟨i,Q₀,edge₀,_,rfl⟩ := (image_entries_l e full fn.1.1 l Q).mp hQ
    obtain_dep ⟨δ,V,eδ,rank,carrier⟩ := (read i Q₀).mp edge₀
    obtain_dep ⟨r,hr,hc,edge⟩ := (fe_stage_read_l Z hE.1 e inj full quot stage y).mp hy
    exact ⟨⟨r,i,δ,V,eδ,rank,(carrier _).mp hc⟩,hr,edge⟩
  refine_pack ⟨B,F,D,T,J,O,X,p,H,S₀,π,C₀,S₁,j,fn,read,fnT,readT,range,system,limit,wf,map,?_,?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain_dep ⟨s,r,hr,graph,rf,eq⟩ := cr_rank_rep_l hZFC h above regular strong image (fun _ hx => hx) hp
      have bounded : Fe_bounded_d Z W r := ⟨graph,rf⟩
      have fi := (read s.index s.conditions).mpr ⟨s.height,s.set,s.edge,s.rank,s.carrier⟩
      obtain_dep ⟨Y,_,edge⟩ := fnT.2.1 (e s.index) ((image_member_l e inj full).mpr (fn.input_mem_of_pairMember fi))
      obtain_dep ⟨Q,hQ,stage⟩ := (readT _ _).mp edge
      have same := (fn0_function_l (ZF.modelsKP hE)
        ((fe_fn_image_l Z.1 hE.1 e inj full ω B F).mp (fn0_of_function_l (ZF.modelsKP Z) fn))).1.2
        (e s.index) Q (e s.conditions) hQ ((entries _ _ _).mp fi)
      subst Q
      obtain_dep ⟨y,_,edgeq⟩ := quot.function.2.1 (e r.graph) ((quot.representatives _).mpr ⟨r,bounded,rfl⟩)
      have hy := (fe_stage_read_l Z hE.1 e inj full quot stage y).mpr ⟨r,bounded,hr,edgeq⟩
      obtain_dep ⟨x,hx⟩ := (onto y).mpr ⟨Y,(range Y).mpr ⟨e s.index,edge⟩,hy⟩
      exact_pack ⟨x,y,hx,r,bounded,eq,edgeq⟩
    · rintro ⟨x,y,_,rel⟩
      exact (cr_to_high_member_l Z h.order h.generic ω η p b).mp
        (rel.source_l Z h.order h.generic h.carrier image)
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨y,_,edge⟩ := map.1.2.2 x hx
      obtain_dep ⟨r,bounded,hr⟩ := decode ⟨x,edge⟩
      exact_pack ⟨Quotient.mk (cr_setoid_l Z h.order h.generic ω η) r,y,edge,r.val,bounded,rfl,hr⟩
    · rintro ⟨p,y,edge,_⟩
      exact map.1.input_mem_of_pairMember edge
  · intro p r x y hp hr
    obtain_dep ⟨B,xB,pB⟩ := hp
    obtain_dep ⟨D,yD,rD⟩ := hr
    refine ⟨?_, (cr_to_high_member_l Z h.order h.generic ω η p r).symm.trans
      ((pB.member_l Z h.order h.generic quot rD).trans (relation x y B D xB yD).symm)⟩
    constructor
    · intro eq
      exact map.2 x y D (((pB.equality_l Z h.order h.generic quot rD).mp (congrArg (k) eq)) ▸ xB) yD
    · intro eq
      have eqBD := map.1.1.2 y B D (eq ▸ xB) yD
      exact cr_to_high_injective_l Z h.order h.generic ω η
        ((pB.equality_l Z h.order h.generic quot rD).mpr eqBD)

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableRankCorrespondence

section _merged_2_CountableRankCollapse
/-! # 低塔直极限的实际传递秩段

原始秩段对前驱封闭。满对应将其外延性送到扩张内的关系极限，
后者已有内部良基性，故可在同一扩张中执行 Mostowski 坍塌。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

/-- 把地面公式沿常值像送入原始直极限。 -/
theorem cr_ground_elementary_l {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (σ : Env M n) (τ : Env (N) n)
    (image : ∀ i, Cr_image_d hZFC h (σ.bound i) (τ.bound i)) :
    Formula.satisfies σ φ ↔ Formula.satisfies τ φ := by
  let ν : Env (ft_structure_l Z h.order h.generic) n :=
    ⟨fun i => (k) (τ.bound i),fun i => (k) (τ.free i)⟩
  exact (ft_project_elementary_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic φ closed σ ν image).symm.trans
    (cr_project_elementary_l hZFC h φ closed τ ν (fun _ => rfl))

theorem cr_rank_model_l {w t b : (N).Domain}
    (iw : Cr_image_d hZFC h ω w) (it : Cr_image_d hZFC h m t) (ib : Cr_image_d hZFC h W b)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m) :
    V_d J t b ∧ (N).TransitiveSet b ∧
    ∃ nb : Nonempty {p // (N).mem p b}, (rt_model_l b nb).Models ZFC := by
  let σ : Env M 3 := ⟨Fin.cases W (Fin.cases m (fun _ => ω)),fun _ => ω⟩
  let τ : Env (N) 3 := ⟨Fin.cases b (Fin.cases t (fun _ => w)),fun _ => w⟩
  let φ : Formula 1 3 := ft_rank_data_m (.bound 2) (.bound 1) (.bound 0)
  have ground := (ft_rank_data_sat_l I Z.1 σ (.bound 2) (.bound 1) (.bound 0)).mpr
    ⟨h.omega,above,regular,strong,h.rank⟩
  have truth := (cr_ground_elementary_l hZFC h φ (ft_rank_data_m_freeClosed _ _ _ rfl rfl rfl)
    σ τ (Fin.cases ib (Fin.cases it (fun _ => iw)))).mp ground
  obtain_dep ⟨hw,above',reg,strong',rank⟩ := (ft_rank_data_sat_l J NZ.1 τ (.bound 2) (.bound 1) (.bound 0)).mp truth
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨w,ZF.v_ordinal_mem_l J NZ rank above'⟩⟩
  obtain_dep ⟨c,S,model,theory⟩ := zc_inaccessible_l (cr_models_zfc_l hZFC h) hw above' reg strong' rank
  exact ⟨rank,v_transitive_l J rank,nb,theory.membership_l J NZ hw model nb⟩

noncomputable def Cr_rank_copy_d (e : M.Domain → E.Domain) (q j f : E.Domain) (p : (N).Domain) (x : E.Domain) : Prop :=
  ∃ y, Cr_rank_rel_d hZFC h e q j p y ∧ Rd_entry_d y x f

/-- 目标秩段与扩张内传递副本的满成员对应。 -/
structure Cr_rank_iso_d (e : M.Domain → E.Domain) (q j f D : E.Domain) (b : (N).Domain) : Prop where
  left : ∀ p, (N).mem p b ↔ ∃ x, Cr_rank_copy_d hZFC h e q j f p x
  right : ∀ x, E.mem x D ↔ ∃ p, Cr_rank_copy_d hZFC h e q j f p x
  compare : ∀ p r x y, Cr_rank_copy_d hZFC h e q j f p x → Cr_rank_copy_d hZFC h e q j f r y →
    (p = r ↔ x = y) ∧ ((N).mem p r ↔ E.mem x y)

theorem Cr_rank_iso_d.truth_l {e : M.Domain → E.Domain} {q j f D : E.Domain} {b : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (nb : Nonempty {p // (N).mem p b}) (nd : Nonempty {x // E.mem x D})
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (σ : Env (rt_model_l b nb) n) (τ : Env (rt_model_l D nd) n)
    (images : ∀ i, Cr_rank_copy_d hZFC h e q j f (σ.bound i).val (τ.bound i).val) :
    Formula.satisfies σ φ ↔ Formula.satisfies τ φ := by
  let eq : (rt_model_l b nb).Domain → (rt_model_l D nd).Domain → Prop :=
    fun p x => Cr_rank_copy_d hZFC h e q j f p.val x.val
  apply pc_formula_l eq ?_ ?_ ?_ φ closed σ τ images
  · intro p
    obtain_dep ⟨x,px⟩ := (rel.left p.val).mp p.property
    exact ⟨⟨x,(rel.right x).mpr ⟨p.val,px⟩⟩,px⟩
  · intro x
    obtain_dep ⟨p,px⟩ := (rel.right x.val).mp x.property
    exact ⟨⟨p,(rel.left p).mpr ⟨x.val,px⟩⟩,px⟩
  · exact fun {p r x y} px ry => (rel.compare p.val r.val x.val y.val px ry).2

/-- 有界公式在两个背景模型中直接对应。 -/
theorem Cr_rank_iso_d.delta_l {e : M.Domain → E.Domain} {q j f D : E.Domain} {b : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b) (tb : (N).TransitiveSet b) (td : E.TransitiveSet D)
    (nb : Nonempty {p // (N).mem p b}) (nd : Nonempty {x // E.mem x D})
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (delta : φ.IsDelta0)
    (σ : Env (N) n) (τ : Env E n)
    (images : ∀ i, Cr_rank_copy_d hZFC h e q j f (σ.bound i) (τ.bound i)) :
    Formula.satisfies σ φ ↔ Formula.satisfies τ φ := by
  have ⟨p⟩ := nb
  have ⟨x⟩ := nd
  let σ' : Env (rt_model_l b nb) n := ⟨fun i => ⟨σ.bound i,(rel.left _).mpr ⟨_,images i⟩⟩,fun _ => p⟩
  let τ' : Env (rt_model_l D nd) n := ⟨fun i => ⟨τ.bound i,(rel.right _).mpr ⟨_,images i⟩⟩,fun _ => x⟩
  have s := (rt_model_delta_l tb nb delta σ').trans (Formula.closed_env_l φ closed (η := σ) rfl)
  have t := (rt_model_delta_l td nd delta τ').trans (Formula.closed_env_l φ closed (η := τ) rfl)
  exact s.symm.trans ((rel.truth_l hZFC h nb nd φ closed σ' τ' images).trans t)

/-- 满对应产生实际传递坍塌及其 ZFC 模型性，保留原始秩段的每一个元素。 -/
theorem cr_rank_collapse_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S V f : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C S) (iso : Wc_iso_d C S V f)
    {w t b : (N).Domain}
    (iw : Cr_image_d hZFC h ω w) (it : Cr_image_d hZFC h m t) (ib : Cr_image_d hZFC h W b) :
    ∃ C₀ S₁ j D F, Wc_iso_d C₀ S₁ D F ∧
      E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₀ C ∧ Cr_rank_iso_d hZFC h e q j F D b ∧
      ∃ nd : Nonempty {x // E.mem x D}, (rt_model_l D nd).Models ZFC := by
  obtain_dep ⟨_,trans,nb,model⟩ := cr_rank_model_l hZFC h iw it ib above regular strong
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,C₀,S₁,j,_,_,_,_,_,_,_,wf,map,left,right,compare⟩ :=
    cr_rank_correspondence_l hZFC h hE e inj full above regular strong quot iso ib
  have ext : Wc_ext_d C₀ S₁ := by
    intro x hx y hy same
    obtain_dep ⟨p,px⟩ := (right x).mp hx
    obtain_dep ⟨r,ry⟩ := (right y).mp hy
    apply (compare p r x y px ry).1.mp
    apply NZ.1.eq_of_same_members
    intro s
    constructor
    · intro sp
      obtain_dep ⟨z,sz⟩ := (left s).mp (trans p ((left p).mpr ⟨x,px⟩) s sp)
      exact (compare s r z y sz ry).2.mpr ((same z ((right z).mpr ⟨s,sz⟩)).mp ((compare s p z x sz px).2.mp sp))
    · intro sr
      obtain_dep ⟨z,sz⟩ := (left s).mp (trans r ((left r).mpr ⟨y,ry⟩) s sr)
      exact (compare s p z x sz px).2.mpr ((same z ((right z).mpr ⟨s,sz⟩)).mpr ((compare s r z y sz ry).2.mp sr))
  obtain_dep ⟨D,F,collapse⟩ := wc_iso_exists_l (ZF.modelsKP hE) (ZF.separates_l hE) wf ext
  have left' p : (N).mem p b ↔ ∃ x, Cr_rank_copy_d hZFC h e q j F p x := by
    constructor
    · intro hp
      obtain_dep ⟨y,py⟩ := (left p).mp hp
      obtain_dep ⟨x,_,yx⟩ := collapse.function.2.1 y ((right y).mpr ⟨p,py⟩)
      exact ⟨x,y,py,yx⟩
    · rintro ⟨x,y,py,_⟩
      exact (left p).mpr ⟨y,py⟩
  have right' x : E.mem x D ↔ ∃ p, Cr_rank_copy_d hZFC h e q j F p x := by
    constructor
    · intro hx
      obtain_dep ⟨y,hy,yx⟩ := collapse.onto x hx
      obtain_dep ⟨p,py⟩ := (right y).mp hy
      exact ⟨p,y,py,yx⟩
    · rintro ⟨p,y,py,yx⟩
      exact (collapse.function.bound_l yx).2
  have compare' p r x y (px : Cr_rank_copy_d hZFC h e q j F p x)
      (ry : Cr_rank_copy_d hZFC h e q j F r y) : (p = r ↔ x = y) ∧ ((N).mem p r ↔ E.mem x y) := by
    obtain_dep ⟨s,ps,sx⟩ := px
    obtain_dep ⟨t,rt,ty⟩ := ry
    obtain_dep ⟨hs,hx⟩ := collapse.function.bound_l sx
    obtain_dep ⟨ht,hy⟩ := collapse.function.bound_l ty
    exact ⟨(compare p r s t ps rt).1.trans ⟨fun eq => collapse.function.2.2 t ht x hx y hy (eq ▸ sx) ty,
      fun eq => collapse.injective s hs t ht y hy (eq ▸ sx) ty⟩,
      (compare p r s t ps rt).2.trans (collapse.member s hs t ht x hx y hy sx ty)⟩
  obtain_dep ⟨p,hp⟩ := nb.elim (fun x => show ∃ p, (N).mem p b from ⟨x.val,x.property⟩)
  obtain_dep ⟨x,px⟩ := (left' p).mp hp
  let nd : Nonempty {x // E.mem x D} := ⟨⟨x,(right' x).mpr ⟨p,px⟩⟩⟩
  let rel : (rt_model_l b nb).Domain → (rt_model_l D nd).Domain → Prop :=
    fun p x => Cr_rank_copy_d hZFC h e q j F p.val x.val
  refine_pack ⟨C₀,S₁,j,D,F,collapse,map,⟨left',right',compare'⟩,nd,pc_models_l rel ?_ ?_ ?_ ?_ model⟩
  · intro p
    obtain_dep ⟨x,px⟩ := (left' p.val).mp p.property
    exact ⟨⟨x,(right' x).mpr ⟨p.val,px⟩⟩,px⟩
  · intro x
    obtain_dep ⟨p,px⟩ := (right' x.val).mp x.property
    exact ⟨⟨p,(left' p).mpr ⟨x.val,px⟩⟩,px⟩
  · exact fun {p r x y} px ry => (compare' p.val r.val x.val y.val px ry).2
  · exact fun {p x y} px py => Subtype.ext ((compare' p.val p.val x.val y.val px py).1.mp rfl)

end YesMetaZFC.SetTheory.Stationary
end _merged_2_CountableRankCollapse
