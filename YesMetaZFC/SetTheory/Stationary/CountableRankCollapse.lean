import YesMetaZFC.SetTheory.Stationary.CountableRankCorrespondence
import YesMetaZFC.SetTheory.Stationary.FullPModel

/-! # 低塔直极限的实际传递秩段

原始秩段对前驱封闭。满对应将其外延性送到扩张内的关系极限，
后者已有内部良基性，故可在同一扩张中执行 Mostowski 坍塌。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))
local notation "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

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
  obtain ⟨hw,above',reg,strong',rank⟩ := (ft_rank_data_sat_l J NZ.1 τ (.bound 2) (.bound 1) (.bound 0)).mp truth
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨w,ZF.v_ordinal_mem_l J NZ rank above'⟩⟩
  obtain ⟨c,S,model,theory⟩ := zc_inaccessible_l (cr_models_zfc_l hZFC h) hw above' reg strong' rank
  exact ⟨rank,v_transitive_l J rank,nb,theory.membership_l J NZ hw model nb⟩

def Cr_rank_copy_d (e : M.Domain → E.Domain) (q j f : E.Domain) (p : (N).Domain) (x : E.Domain) : Prop :=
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
    obtain ⟨x,px⟩ := (rel.left p.val).mp p.property
    exact ⟨⟨x,(rel.right x).mpr ⟨p.val,px⟩⟩,px⟩
  · intro x
    obtain ⟨p,px⟩ := (rel.right x.val).mp x.property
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
  obtain ⟨_,trans,nb,model⟩ := cr_rank_model_l hZFC h iw it ib above regular strong
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,C₀,S₁,j,_,_,_,_,_,_,_,wf,map,left,right,compare⟩ :=
    cr_rank_correspondence_l hZFC h hE e inj full above regular strong quot iso ib
  have ext : Wc_ext_d C₀ S₁ := by
    intro x hx y hy same
    obtain ⟨p,px⟩ := (right x).mp hx
    obtain ⟨r,ry⟩ := (right y).mp hy
    apply (compare p r x y px ry).1.mp
    apply NZ.1.eq_of_same_members
    intro s
    constructor
    · intro sp
      obtain ⟨z,sz⟩ := (left s).mp (trans p ((left p).mpr ⟨x,px⟩) s sp)
      exact (compare s r z y sz ry).2.mpr ((same z ((right z).mpr ⟨s,sz⟩)).mp ((compare s p z x sz px).2.mp sp))
    · intro sr
      obtain ⟨z,sz⟩ := (left s).mp (trans r ((left r).mpr ⟨y,ry⟩) s sr)
      exact (compare s p z x sz px).2.mpr ((same z ((right z).mpr ⟨s,sz⟩)).mpr ((compare s r z y sz ry).2.mp sr))
  obtain ⟨D,F,collapse⟩ := wc_iso_exists_l (ZF.modelsKP hE) (ZF.separates_l hE) wf ext
  have left' p : (N).mem p b ↔ ∃ x, Cr_rank_copy_d hZFC h e q j F p x := by
    constructor
    · intro hp
      obtain ⟨y,py⟩ := (left p).mp hp
      obtain ⟨x,_,yx⟩ := collapse.function.2.1 y ((right y).mpr ⟨p,py⟩)
      exact ⟨x,y,py,yx⟩
    · rintro ⟨x,y,py,_⟩
      exact (left p).mpr ⟨y,py⟩
  have right' x : E.mem x D ↔ ∃ p, Cr_rank_copy_d hZFC h e q j F p x := by
    constructor
    · intro hx
      obtain ⟨y,hy,yx⟩ := collapse.onto x hx
      obtain ⟨p,py⟩ := (right y).mp hy
      exact ⟨p,y,py,yx⟩
    · rintro ⟨p,y,py,yx⟩
      exact (collapse.function.bound_l yx).2
  have compare' p r x y (px : Cr_rank_copy_d hZFC h e q j F p x)
      (ry : Cr_rank_copy_d hZFC h e q j F r y) : (p = r ↔ x = y) ∧ ((N).mem p r ↔ E.mem x y) := by
    obtain ⟨s,ps,sx⟩ := px
    obtain ⟨t,rt,ty⟩ := ry
    obtain ⟨hs,hx⟩ := collapse.function.bound_l sx
    obtain ⟨ht,hy⟩ := collapse.function.bound_l ty
    exact ⟨(compare p r s t ps rt).1.trans ⟨fun eq => collapse.function.2.2 t ht x hx y hy (eq ▸ sx) ty,
      fun eq => collapse.injective s hs t ht y hy (eq ▸ sx) ty⟩,
      (compare p r s t ps rt).2.trans (collapse.member s hs t ht x hx y hy sx ty)⟩
  obtain ⟨p,hp⟩ := nb.elim (fun x => show ∃ p, (N).mem p b from ⟨x.val,x.property⟩)
  obtain ⟨x,px⟩ := (left' p).mp hp
  let nd : Nonempty {x // E.mem x D} := ⟨⟨x,(right' x).mpr ⟨p,px⟩⟩⟩
  let rel : (rt_model_l b nb).Domain → (rt_model_l D nd).Domain → Prop :=
    fun p x => Cr_rank_copy_d hZFC h e q j F p.val x.val
  refine ⟨C₀,S₁,j,D,F,collapse,map,⟨left',right',compare'⟩,nd,pc_models_l rel ?_ ?_ ?_ ?_ model⟩
  · intro p
    obtain ⟨x,px⟩ := (left' p.val).mp p.property
    exact ⟨⟨x,(right' x).mpr ⟨p.val,px⟩⟩,px⟩
  · intro x
    obtain ⟨p,px⟩ := (right' x.val).mp x.property
    exact ⟨⟨p,(left' p).mpr ⟨x.val,px⟩⟩,px⟩
  · exact fun {p r x y} px ry => (compare' p.val r.val x.val y.val px ry).2
  · exact fun {p x y} px py => Subtype.ext ((compare' p.val p.val x.val y.val px py).1.mp rfl)

end YesMetaZFC.SetTheory.Stationary
