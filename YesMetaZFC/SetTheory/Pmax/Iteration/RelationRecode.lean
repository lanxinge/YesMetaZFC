import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessor
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationCopyPull

/-! # 给定小行的实际坐标换码及超幂同构 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 源同构把给定坐标送到目标的全部成员码。一个原成员码可以有多个坐标。 -/
theorem il_coordinate_map_l {ω c X R d Y S π κ ζ E D t : M.Domain}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (my : Smdl_d I d Y S)
    (πe : Smap_d I ω c d X Y π) (πb : M.IsSetBijectionFromTo I π X Y) (k : Rd_entry_d κ ζ π)
    (ft : M.IsSetFunctionFromTo I t E X) (bound : ∀ s x, Rd_entry_d s x t → Rd_entry_d x κ R)
    (onto : ∀ x, Rd_entry_d x κ R → ∃ s, Rd_entry_d s x t)
    (coords : ∀ y, M.mem y D ↔ Rd_entry_d y ζ S) :
    ∃ b, M.IsSetFunctionFromTo I b E D ∧ (∀ y, M.mem y D → ∃ s, M.mem s E ∧ Rd_entry_d s y b) ∧
      ∀ s x y, Rd_entry_d s x t → Rd_entry_d s y b → Rd_entry_d x y π := by
  obtain_dep ⟨b,fn,spec⟩ := ZF.exists_compositionFunction Z I ft πb.1.1
  have small : M.IsSetFunctionFromTo I b E D := ⟨fn.1,fn.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x hx
    obtain_dep ⟨_,a,xa,ay⟩ := (spec x y).mp xy
    exact ⟨y,(coords y).mpr ((πe.relation_l I Z hw mx my ay k).mp (bound x a xa)),xy⟩⟩
  refine ⟨b,small,?_,?_⟩
  · intro y hy
    obtain_dep ⟨x,_,xy⟩ := πb.2 y ((my.2.2.2 y ζ ((coords y).mp hy)).1)
    obtain_dep ⟨s,sx⟩ := onto x ((πe.relation_l I Z hw mx my xy k).mpr ((coords y).mp hy))
    exact ⟨s,ft.input_mem_of_pairMember sx,(spec s y).mpr ⟨ft.input_mem_of_pairMember sx,x,sx,xy⟩⟩
  · intro s x y sx sy
    obtain_dep ⟨_,x',sx',xy⟩ := (spec s y).mp sy
    exact ft.1.2 s x' x sx' sx ▸ xy

/-- 同一滤子的成员迹沿实际坐标图逐点对应。双向覆盖只量化滤子成员。 -/
noncomputable def Il_filter_recode_d (b U V : M.Domain) : Prop :=
  (∀ A, M.mem A U → ∃ B, M.mem B V ∧ ∀ s t, Rd_entry_d s t b → (M.mem s A ↔ M.mem t B)) ∧
  ∀ B, M.mem B V → ∃ A, M.mem A U ∧ ∀ s t, Rd_entry_d s t b → (M.mem s A ↔ M.mem t B)

/-- 在精确的坐标与滤子换码下，两个实际原关系商同构，并交换给定的常值箭头。 -/
theorem il_rel_ult_iso_l
    {ω c X R d Y S π κ ζ E D t u b U V a F p B T j a' F' p' B' T' j' : M.Domain}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (my : Smdl_d I d Y S)
    (πe : Smap_d I ω c d X Y π) (πb : M.IsSetBijectionFromTo I π X Y)
    (k : Rd_entry_d κ ζ π) (ext : Rf_ext_d I X R)
    (ft : Fn0_d E X t) (fu : Fn0_d D Y u)
    (dt : ∀ s x, Rd_entry_d s x t → Rd_entry_d x κ R)
    (du : ∀ s x, Rd_entry_d s x u → Rd_entry_d x ζ S)
    (ot : ∀ x, Rd_entry_d x κ R → ∃ s, Rd_entry_d s x t)
    (ou : ∀ x, Rd_entry_d x ζ S → ∃ s, Rd_entry_d s x u)
    (cb : M.IsSetFunctionFromTo I b E D) (cbOn : ∀ y, M.mem y D → ∃ s, M.mem s E ∧ Rd_entry_d s y b)
    (chart : ∀ s s' x x', Rd_entry_d s s' b → Rd_entry_d s x t → Rd_entry_d s' x' u → Rd_entry_d x x' π)
    (base : FilterZF.Base_d E U) (base' : FilterZF.Base_d D V) (measure : Il_filter_recode_d b U V)
    (small : Il_rel_ult_d Z ω E t U mx (πb.1.1.input_mem_of_pairMember k) a F p B T j)
    (large : Il_rel_ult_d Z ω D u V my (πb.1.1.output_mem_of_pairMember k) a' F' p' B' T' j') :
    ∃ K q, M.IsSetBijectionFromTo I K F F' ∧ M.IsSetBijectionFromTo I q B B' ∧ Smap_d I ω a a' B B' q ∧
      Rp_lift_d I K p p' q ∧
      (∀ f g, Rd_entry_d f g K ↔ M.mem f F ∧ M.mem g F' ∧ Rc_copy_d I X R κ t Y S u π f g) ∧
      ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j → Rd_entry_d x' y' j' → Rd_entry_d y y' q := by
  have ext' : Rf_ext_d I Y S := πe.extensional_l Z hw mx my ext
  have rf := (rc_family_native_l I mx.2.1 (ext.native_l I mx.2.1) ⟨κ,πb.1.1.input_mem_of_pairMember k⟩ ft).mpr
    (fun g => (small.family g).trans (and_congr_right fun fg => exists_congr fun L => exists_congr fun f =>
      and_congr_right fun _ => rc_graph_native_l I mx.2.1 (ext.native_l I mx.2.1) ft fg f))
  have rg := (rc_family_native_l I my.2.1 (ext'.native_l I my.2.1) ⟨ζ,πb.1.1.output_mem_of_pairMember k⟩ fu).mpr
    (fun g => (large.family g).trans (and_congr_right fun fg => exists_congr fun L => exists_congr fun f =>
      and_congr_right fun _ => rc_graph_native_l I my.2.1 (ext'.native_l I my.2.1) fu fg f))
  obtain_dep ⟨K,bK,ks⟩ := rc_copy_family_iso_l Z hw mx my πe πb ext k ft fu dt du ot ou rf rg
  have line {f g s s' y y' : M.Domain} (fg : Rd_entry_d f g K) (ss : Rd_entry_d s s' b) (yy : Rd_entry_d y y' π) :
      Rd_entry_d s y f ↔ Rd_entry_d s' y' g := by
    obtain_dep ⟨_,_,a,a',_,af,aa,ag⟩ := (ks f g).mp fg
    obtain_dep ⟨x,_,sx⟩ := ft.2.1 s (cb.input_mem_of_pairMember ss)
    obtain_dep ⟨x',_,sx'⟩ := fu.2.1 s' (cb.output_mem_of_pairMember ss)
    have xx := chart s s' x x' ss sx sx'
    have value : Rf_val_d I X R x y a ↔ Rf_val_d I Y S x' y' a' :=
      ⟨fun h => h.map_l I Z hw mx my πe xx yy aa,fun h => h.pull_l I Z hw mx my πe xx yy aa⟩
    exact (af s x y sx).trans (value.trans (ag s' x' y' sx').symm)
  have pairAtom {f g f' g' s s' : M.Domain} (a : Rd_entry_d f f' K) (b₀ : Rd_entry_d g g' K)
      (ss : Rd_entry_d s s' b) (ε : Bool) :
      Rp_atom_d I ε X R f g s ↔ Rp_atom_d I ε Y S f' g' s' := by
    have at₀ {x y x' y'} (xx : Rd_entry_d x x' π) (yy : Rd_entry_d y y' π) :
        (if ε then x = y else Rd_entry_d x y R) ↔ (if ε then x' = y' else Rd_entry_d x' y' S) := by
      cases ε
      · exact πe.relation_l I Z hw mx my xx yy
      · exact ⟨fun e => πb.1.1.1.2 y x' y' (e ▸ xx) yy,fun e => πb.1.2 x y y' (e ▸ xx) yy⟩
    constructor
    · rintro ⟨x,hx,y,hy,fx,gy,rel⟩
      obtain_dep ⟨x',hx',xx⟩ := πb.1.1.2.2 x hx
      obtain_dep ⟨y',hy',yy⟩ := πb.1.1.2.2 y hy
      exact_pack ⟨x',hx',y',hy',(line a ss xx).mp fx,(line b₀ ss yy).mp gy,(at₀ xx yy).mp rel⟩
    · rintro ⟨x',hx',y',hy',fx,gy,rel⟩
      obtain_dep ⟨x,hx,xx⟩ := πb.2 x' hx'
      obtain_dep ⟨y,hy,yy⟩ := πb.2 y' hy'
      exact_pack ⟨x,hx,y,hy,(line a ss xx).mpr fx,(line b₀ ss yy).mpr gy,(at₀ xx yy).mpr rel⟩
  have measured {f g f' g'} (a : Rd_entry_d f f' K) (b₀ : Rd_entry_d g g' K) (ε : Bool) :
      (∃ A, M.mem A U ∧ ∀ s, M.mem s A → Rp_atom_d I ε X R f g s) ↔
      ∃ B, M.mem B V ∧ ∀ s', M.mem s' B → Rp_atom_d I ε Y S f' g' s' := by
    constructor
    · rintro ⟨A,ha,h⟩
      obtain_dep ⟨B,hb,read⟩ := measure.1 A ha
      refine ⟨B,hb,fun s' hs' => ?_⟩
      obtain_dep ⟨s,_,ss⟩ := cbOn s' (base'.bounds B hb s' hs')
      exact (pairAtom a b₀ ss ε).mp (h s ((read s s' ss).mpr hs'))
    · rintro ⟨B,hb,h⟩
      obtain_dep ⟨A,ha,read⟩ := measure.2 B hb
      refine ⟨A,ha,fun s hs => ?_⟩
      obtain_dep ⟨s',_,ss⟩ := cb.2.2 s (base.bounds A ha s hs)
      exact (pairAtom a b₀ ss ε).mpr (h s' ((read s s' ss).mp hs))
  obtain_dep ⟨q,eq,lift⟩ := rp_lift_exists_l I Z base base' small.model.map large.model.map bK.1.1
    (fun f g f' g' a b₀ => (rp_atom_eq_l I (R := R)).symm.trans ((measured a b₀ true).trans (rp_atom_eq_l I (R := S))))
  have bij : M.IsSetBijectionFromTo I q B B' := ⟨eq,fun y hy => by
    obtain_dep ⟨g,gy⟩ := (large.model.map.range y).mp hy
    obtain_dep ⟨f,hf,fg⟩ := bK.2 g (large.model.map.projection.input_mem_of_pairMember gy)
    obtain_dep ⟨x,hx,fx⟩ := small.model.map.projection.2.2 f hf
    exact ⟨x,hx,lift f g x y fg fx gy⟩⟩
  have repr x y (xy : Rd_entry_d x y q) : ∃ f g, Rd_entry_d f g K ∧ Rd_entry_d f x p ∧ Rd_entry_d g y p' := by
    obtain_dep ⟨f,fx⟩ := (small.model.map.range x).mp (eq.1.input_mem_of_pairMember xy)
    obtain_dep ⟨g,hg,fg⟩ := bK.1.1.2.2 f (small.model.map.projection.input_mem_of_pairMember fx)
    obtain_dep ⟨z,_,gz⟩ := large.model.map.projection.2.2 g hg
    exact ⟨f,g,fg,fx,eq.1.1.2 x z y (lift f g x z fg fx gz) xy ▸ gz⟩
  have iso := smap_of_iso_l I Z hw small.model.code large.model.code bij (fun x y z w xz yw => by
    obtain_dep ⟨f,f',a,fx,fz⟩ := repr x z xz
    obtain_dep ⟨g,g',b₀,gy,gw⟩ := repr y w yw
    exact (small.model.relation f g x y fx gy).trans ((measured a b₀ false).trans
      (large.model.relation f' g' z w fz gw).symm))
  refine_pack ⟨K,q,bK,bij,iso,lift,ks,?_⟩
  intro x x' y y' xx xy xy'
  obtain_dep ⟨_,f,hf,cf,fy⟩ := (small.rows x y).mp xy
  obtain_dep ⟨_,g,hg,cg,gy⟩ := (large.rows x' y').mp xy'
  obtain_dep ⟨g',hg',fg⟩ := bK.1.1.2.2 f hf
  have cg' : Rs_const_d D x' g' := fun s' hs' => by
    obtain_dep ⟨s,hs,ss⟩ := cbOn s' hs'
    exact (line fg ss xx).mp (cf s hs)
  have ee := rs_const_unique_l Z.1 ((large.family g').mp hg').1 ((large.family g).mp hg).1 cg' cg
  exact lift f g' y y' fg fy (ee.symm ▸ gy)

end YesMetaZFC.SetTheory.Pmax
