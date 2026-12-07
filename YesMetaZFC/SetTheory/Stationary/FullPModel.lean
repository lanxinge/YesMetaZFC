import YesMetaZFC.SetTheory.Stationary.FullExtensionCorrespondence
import YesMetaZFC.SetTheory.Stationary.FullRankCollapse
import YesMetaZFC.Model.SetTheory.ProjectCorrespondence

/-! # 真实扩张中的目标传递 ZFC 模型

内部商与原始塔秩片段的对应再复合实际坍塌图，给出全域满同构关系。
以相关对象对作共同结构传输任意原公式，得到实际 P 的诱导结构满足 ZFC；
既不选择宿主代表函数，也不把原始塔整体良基性作为输入。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZF : M.Models ZF)
variable {V P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l hZF order generic

noncomputable def Fe_collapse_d (e : M.Domain → E.Domain) (V : M.Domain) (q f : E.Domain)
    (p : Ft_raw_m hZF order generic) (x : E.Domain) : Prop :=
  ∃ B, Fe_corresponds_d hZF order generic e V q p B ∧ Rd_entry_d B x f

variable {e : M.Domain → E.Domain} {A q C L U f : E.Domain}
  (quot : Fe_quotient_d hZF (G := G) e V A q C L) (iso : Wc_iso_d C L U f)
include quot iso

omit quot in
theorem Fe_collapse_d.target_l {p x} (h : Fe_collapse_d hZF order generic e V q f p x) : E.mem x U := by
  obtain_dep ⟨_,_,hx⟩ := h
  exact (iso.function.bound_l hx).2

omit quot iso in
theorem Fe_collapse_d.source_l {ω : M.Domain}
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    {jV p x} (image : Ft_image_d hZF order generic V jV)
    (h : Fe_collapse_d hZF order generic e V q f p x) : (N).mem p jV := by
  obtain_dep ⟨_,hp,_⟩ := h
  exact hp.source_l hZF order generic carrier image

theorem Fe_collapse_d.equality_l {p r x y}
    (h : Fe_collapse_d hZF order generic e V q f p x)
    (k : Fe_collapse_d hZF order generic e V q f r y) : p = r ↔ x = y := by
  obtain_dep ⟨B,pB,Bx⟩ := h
  obtain_dep ⟨D,rD,Dy⟩ := k
  constructor
  · intro eq
    have bd := (pB.equality_l hZF order generic quot rD).mp eq
    exact iso.function.2.2 D (iso.function.bound_l Dy).1 x (iso.function.bound_l Bx).2
      y (iso.function.bound_l Dy).2 (bd ▸ Bx) Dy
  · intro eq
    exact (pB.equality_l hZF order generic quot rD).mpr
      (iso.injective B (iso.function.bound_l Bx).1 D (iso.function.bound_l Dy).1 y
        (iso.function.bound_l Dy).2 (eq ▸ Bx) Dy)

theorem Fe_collapse_d.member_l {p r x y}
    (h : Fe_collapse_d hZF order generic e V q f p x)
    (k : Fe_collapse_d hZF order generic e V q f r y) : (N).mem p r ↔ E.mem x y := by
  obtain_dep ⟨B,pB,Bx⟩ := h
  obtain_dep ⟨D,rD,Dy⟩ := k
  exact (pB.member_l hZF order generic quot rD).trans
    (iso.member B (iso.function.bound_l Bx).1 D (iso.function.bound_l Dy).1
      x (iso.function.bound_l Bx).2 y (iso.function.bound_l Dy).2 Bx Dy)

theorem fe_collapse_backward_l {ω : M.Domain}
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    {jV} (image : Ft_image_d hZF order generic V jV) {x} (hx : E.mem x U) :
    ∃ p, (N).mem p jV ∧ Fe_collapse_d hZF order generic e V q f p x := by
  obtain_dep ⟨B,hB,Bx⟩ := iso.onto x hx
  obtain_dep ⟨p,hp,pB⟩ := fe_corresponds_backward_l hZF order generic quot carrier image hB
  exact ⟨p,hp,B,pB,Bx⟩

/-- 坍塌后仍精确穷尽每个对象的全部前驱；这里只需要地面的 ZF。 -/
theorem Fe_collapse_d.predecessors_l {ω : M.Domain}
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    {jV p x} (image : Ft_image_d hZF order generic V jV)
    (h : Fe_collapse_d hZF order generic e V q f p x) (y : E.Domain) :
    E.mem y x ↔ ∃ r, (N).mem r p ∧ Fe_collapse_d hZF order generic e V q f r y := by
  constructor
  · intro yx
    obtain_dep ⟨r,_,ry⟩ := fe_collapse_backward_l hZF order generic quot iso carrier image
      (iso.transitive x (h.target_l hZF order generic iso) y yx)
    exact ⟨r,(ry.member_l hZF order generic quot iso h).mpr yx,ry⟩
  · rintro ⟨r,rp,ry⟩
    exact (ry.member_l hZF order generic quot iso h).mp rp

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (above : M.mem ω m)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
variable {e : M.Domain → E.Domain} {A q C L U f : E.Domain}
  (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L) (iso : Wc_iso_d C L U f)
include hω above regular strong rank carrier order generic quot iso

theorem fe_collapse_forward_l {jV p} (image : Ft_image_d Z order generic V jV)
    (hp : (N).mem p jV) : ∃ x, E.mem x U ∧ Fe_collapse_d Z order generic e V q f p x := by
  obtain_dep ⟨B,hB,pB⟩ := fe_corresponds_forward_l hZFC hω above regular strong rank carrier order generic quot image hp
  obtain_dep ⟨x,hx,Bx⟩ := iso.function.2.1 B hB
  exact ⟨x,hx,B,pB,Bx⟩

/-- 任意原公式在两个实际秩模型之间双向保持；量词没有省略任何元素。 -/
theorem fe_collapse_truth_l {jV} (image : Ft_image_d Z order generic V jV)
    (nV : Nonempty {p // (N).mem p jV}) (nU : Nonempty {x // E.mem x U})
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l (M := N) jV nV) n) (η : Env (rt_model_l (M := E) U nU) n)
    (images : ∀ i, Fe_collapse_d Z order generic e V q f (ρ.bound i).val (η.bound i).val) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let H : (rt_model_l (M := N) jV nV).Domain → (rt_model_l (M := E) U nU).Domain → Prop :=
    fun p x => Fe_collapse_d Z order generic e V q f p.val x.val
  apply pc_formula_l H ?_ ?_ ?_ φ closed ρ η images
  · intro p
    obtain_dep ⟨x,hx,px⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso image p.property
    exact ⟨⟨x,hx⟩,px⟩
  · intro x
    obtain_dep ⟨p,hp,px⟩ := fe_collapse_backward_l Z order generic quot iso carrier image x.property
    exact ⟨⟨p,hp⟩,px⟩
  · intro p r x y px ry
    exact px.member_l Z order generic quot iso ry

/-- 目标集合的实际诱导模型满足源秩模型的全部理论。 -/
theorem fe_collapse_models_l {jV} (image : Ft_image_d Z order generic V jV)
    (nV : Nonempty {p // (N).mem p jV}) {T : Theory} (model : (rt_model_l (M := N) jV nV).Models T) :
    ∃ nU : Nonempty {x // E.mem x U}, (rt_model_l (M := E) U nU).Models T := by
  obtain_dep ⟨p,hp⟩ := nV.elim (fun p => show ∃ p, (N).mem p jV from ⟨p.val,p.property⟩)
  obtain_dep ⟨x,hx,_⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso image hp
  let nU : Nonempty {x // E.mem x U} := ⟨⟨x,hx⟩⟩
  let H : (rt_model_l (M := N) jV nV).Domain → (rt_model_l (M := E) U nU).Domain → Prop :=
    fun p x => Fe_collapse_d Z order generic e V q f p.val x.val
  refine ⟨nU,pc_models_l H ?_ ?_ ?_ ?_ model⟩
  · intro p
    obtain_dep ⟨y,hy,py⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso image p.property
    exact ⟨⟨y,hy⟩,py⟩
  · intro y
    obtain_dep ⟨r,hr,ry⟩ := fe_collapse_backward_l Z order generic quot iso carrier image y.property
    exact ⟨⟨r,hr⟩,ry⟩
  · intro a b x y ax by'
    exact ax.member_l Z order generic quot iso by'
  · intro a x y ax ay
    exact Subtype.ext ((ax.equality_l Z order generic quot iso ay).mp rfl)

omit above regular strong quot iso in
/-- 将原始商的秩片段实际坍塌到塔扩张中，得到传递 ZFC 模型。 -/
theorem fe_extension_model_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) (O : Cond_order_d M P R P) :
    let E := extension_l M Z P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ A q C L U f, Fe_quotient_d Z (G := G) e V A q C L ∧ Wc_iso_d C L U f ∧
        ∃ nU : Nonempty {x // E.mem x U}, (rt_model_l (M := E) U nU).Models ZFC := by
  obtain_dep ⟨e,inj,full,ground,A,q,C,L,U,f,quot,_wf,fn,graph,range,trans⟩ :=
    fe_extension_collapse_l hZFC hω rank carrier order generic above regular strong cofinal O
  obtain_dep ⟨k,hk⟩ := ft_image_total_l Z order generic m
  obtain_dep ⟨B,hB⟩ := ft_image_total_l Z order generic V
  obtain_dep ⟨_,transB,nB,modelB⟩ := ft_inacc_rank_model_l hZFC hω rank carrier order generic above regular strong hk hB
  have ext := fe_quotient_extensional_l hZFC hω above regular strong rank carrier order generic quot hB transB
  have hE := ZFC.models_zf_l (preserves_zfc_l O hZFC generic)
  have map : Wc_map_d C L U f := ⟨trans,fn,fun x hx => ((range x).mp hx).imp fun a ha =>
    ⟨(fn.bound_l ha).1,ha⟩,fun a _ x _ ax y _ => (graph.2 a x ax).2.2 y⟩
  have iso := map.iso_l hE ext
  exact_pack ⟨e,inj,full,ground,A,q,C,L,U,f,quot,iso,
    fe_collapse_models_l hZFC hω above regular strong rank carrier order generic quot iso hB nB modelB⟩

end YesMetaZFC.SetTheory.Stationary
