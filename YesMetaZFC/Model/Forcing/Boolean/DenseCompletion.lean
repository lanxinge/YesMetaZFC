import YesMetaZFC.Model.Forcing.Boolean.DenseMap
import YesMetaZFC.Model.Forcing.Boolean.RegularSet
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Boolean.RegularAlgebra
import YesMetaZFC.SetTheory.Boolean.OrderIsomorphism

section _merged_0_DenseRegular
/-! # 稠密映射沿实际集合图回拉正则开集 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Rpull_d / rpull_m (P z F U V) in M :=
  ⟪∀ p, p ∈ V ↔ (p ∈ P ∧ (¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧ (∃ x, entry_sat_l(p, x, F) ∧ x ∈ U))⟫


variable (hZF : M.Models ZF)
include hZF

theorem rpull_exists_l (P z F U : M.Domain) : ∃ V, Rpull_d P z F U V := by
  let ρ : Env M 3 := ⟨fun i => [z,F,U].get i,fun _ => P⟩
  let φ : UnarySchema 3 := { code := closedₛ set[4] ⟪⌜(.newest : Term 4)⌝ₛ ≠ ⌜(.bound 1 : Term 4)⌝ₛ ∧
    (∃ x, ⌜entry_m⌝ₚ(⌜(.newest : Term 4)⌝ₛ,x,⌜(.bound 2 : Term 4)⌝ₛ) ∧ x ∈ ⌜(.bound 3 : Term 4)⌝ₛ)⟫ }
  obtain_dep ⟨V,members⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨V,fun p => (members p).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ,Formula.satisfies_conj_iff,Formula.extensionalNe,Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1,Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,
    entry_sat_l M hZF.1,Definitional.Term.eval_weaken]
  rfl

omit hZF in
theorem Rpull_d.read_l {P R z Q S w F U V p x : M.Domain} (h : Dmap_d P R z Q S w F)
    (pull : Rpull_d P z F U V) (px : Entry_d M p x F) : M.mem p V ↔ M.mem x U :=
  (pull p).trans ⟨fun ⟨_,_,y,py,hy⟩ => (h.functional p y x py px) ▸ hy,
    fun hx => ⟨(h.domain p x px).1.1,(h.domain p x px).1.2,x,px,hx⟩⟩

omit hZF in
theorem Rpull_d.regular_l {P R z Q S w F U V : M.Domain} (h : Dmap_d P R z Q S w F)
    (L : Cond_order_d M Q S w) (pull : Rpull_d P z F U V)
    (regular : Ropen_d Q S w U) : Ropen_d P R z V := by
  refine ⟨fun p hp => ⟨((pull p).mp hp).1,((pull p).mp hp).2.1⟩,?_,?_⟩
  · intro p q _ hq hp
    obtain_dep ⟨_,_,x,px,hx⟩ := (pull p).mp hp
    obtain_dep ⟨y,qy⟩ := h.total q hq.1 hq.2.1
    have hy := (h.domain q y qy).2
    exact (pull.read_l h qy).mpr (regular.2.1 x y (h.domain p x px).2.1
      ⟨hy.1,hy.2,h.mono q p y x qy px hq.2.2⟩ hx)
  · intro p hp hz dense
    obtain_dep ⟨x,px⟩ := h.total p hp hz
    have hx := (h.domain p x px).2
    apply (pull.read_l h px).mpr
    apply regular.2.2 x hx.1 hx.2
    intro q hq
    obtain_dep ⟨r,y,rp,ry,yq⟩ := h.lower_l L px hq
    obtain_dep ⟨s,sr,sv⟩ := dense r rp
    obtain_dep ⟨t,st⟩ := h.total s sr.1 sr.2.1
    have ht := (h.domain s t st).2
    exact ⟨t,⟨ht.1,ht.2,L.trans t y q ht.1 yq.1 hq.1 (h.mono s r t y st ry sr.2.2) yq.2.2⟩,
      (pull.read_l h st).mp sv⟩

omit hZF in
theorem Rpull_d.order_l {P R z Q S w F U V X Y : M.Domain} (h : Dmap_d P R z Q S w F)
    (L : Cond_order_d M Q S w) (first : Rpull_d P z F U X) (second : Rpull_d P z F V Y)
    (left : Ropen_d Q S w U) (right : Ropen_d Q S w V) : M.MemberSubset X Y ↔ M.MemberSubset U V := by
  constructor
  · intro sub x hx
    have pos := left.1 x hx
    apply right.2.2 x pos.1 pos.2
    intro q hq
    obtain_dep ⟨p,y,py,yq⟩ := h.dense q hq.1 hq.2.1
    have hy := (h.domain p y py).2
    have yu := left.2.1 x y pos.1 ⟨hy.1,hy.2,L.trans y q x hy.1 hq.1 pos.1 yq hq.2.2⟩ hx
    exact ⟨y,⟨hy.1,hy.2,yq⟩,(second.read_l h py).mp (sub p ((first.read_l h py).mpr yu))⟩
  · intro sub p hp
    obtain_dep ⟨hb,hz,x,px,hx⟩ := (first p).mp hp
    exact (second p).mpr ⟨hb,hz,x,px,sub x hx⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_DenseRegular

section _merged_1_DenseImage
/-! # 稠密回拉的满射性

对源正则开集，先在目标中取其像的向下闭包，再正则化。
不相容性反射证明回拉恰好恢复原集。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
include hZF

theorem Dmap_d.ropen_image_l {P R z Q S w F V : M.Domain} (h : Dmap_d P R z Q S w F)
    (L : Cond_order_d M Q S w) (regular : Ropen_d P R z V) : ∃ U, Ropen_d Q S w U ∧ Rpull_d P z F U V := by
  let ρ : Env M 4 := ⟨fun i => [S,w,F,V].get i,fun _ => Q⟩
  let φ : UnarySchema 4 := { code := closedₛ set[5] ⟪⌜(.newest : Term 5)⌝ₛ ≠ ⌜(.bound 2 : Term 5)⌝ₛ ∧
    (∃ p ∈ ⌜(.bound 4 : Term 5)⌝ₛ, ∃ y, ⌜entry_m⌝ₚ(p,y,⌜(.bound 3 : Term 5)⌝ₛ) ∧
      ⌜entry_m⌝ₚ(⌜(.newest : Term 5)⌝ₛ,y,⌜(.bound 1 : Term 5)⌝ₛ))⟫ }
  obtain_dep ⟨D,members⟩ := ZF.separation_exists_d hZF φ ρ Q
  have member x : M.mem x D ↔ M.mem x Q ∧ x ≠ w ∧ ∃ p y, M.mem p V ∧ Entry_d M p y F ∧ Entry_d M x y S := by
    apply (members x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_conj_iff,Formula.extensionalNe,Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,
      entry_sat_l M hZF.1,Definitional.Term.eval_weaken]
    exact and_congr_right fun _ => ⟨fun ⟨p,hp,y,py,xy⟩ => ⟨p,y,hp,py,xy⟩,
      fun ⟨p,y,hp,py,xy⟩ => ⟨p,hp,y,py,xy⟩⟩
  have lower : Lower_d M Q S w (fun x => M.mem x D) := by
    intro x y hx hy hd
    obtain_dep ⟨_,_,p,v,hp,pv,xv⟩ := (member x).mp hd
    exact (member y).mpr ⟨hy.1,hy.2.1,p,v,hp,pv,L.trans y x v hy.1 hx (h.domain p v pv).2.1 hy.2.2 xv⟩
  obtain_dep ⟨U,closed,values⟩ := ropen_closure_l hZF L D
  refine ⟨U,closed,fun p => ⟨?_,?_⟩⟩
  · intro hp
    have pos := regular.1 p hp
    obtain_dep ⟨x,px⟩ := h.total p pos.1 pos.2
    have hx := (h.domain p x px).2
    have xd := (member x).mpr ⟨hx.1,hx.2,p,x,hp,px,L.refl x hx.1⟩
    exact ⟨pos.1,pos.2,x,px,(values x).mpr ⟨hx.1,hx.2,dense_intro_l L lower hx.1 xd⟩⟩
  · rintro ⟨hp,hz,x,px,hx⟩
    apply regular.2.2 p hp hz
    intro r hr
    obtain_dep ⟨y,ry⟩ := h.total r hr.1 hr.2.1
    have hy := (h.domain r y ry).2
    have yu := closed.2.1 x y (h.domain p x px).2.1 ⟨hy.1,hy.2,h.mono r p y x ry px hr.2.2⟩ hx
    obtain_dep ⟨t,ty,td⟩ := ((values y).mp yu).2.2 y (below_refl_l L hy.1 hy.2)
    obtain_dep ⟨_,_,s,v,sv,sv',tv⟩ := (member t).mp td
    obtain_dep ⟨u,ur,us⟩ := h.compat r s y v ry sv' ⟨t,ty,tv⟩
    exact ⟨u,ur,regular.2.1 s u (regular.1 s sv).1 ⟨ur.1,ur.2.1,us⟩ sv⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_DenseImage

section _merged_2_DenseCompletion
/-! # 内部稠密映射诱导实际完备布尔同构 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem Dmap_d.completion_l {P R z Q S w F : M.Domain} (h : Dmap_d P R z Q S w F)
    (O : Cond_order_d M P R z) (L : Cond_order_d M Q S w) : ∃ A T e C V d G,
      (∀ U, M.mem U A ↔ Ropen_d P R z U) ∧
      (∀ U W, Entry_d M U W T ↔ M.mem U A ∧ M.mem W A ∧ M.MemberSubset U W) ∧ BooleanZF.Cba_d I A T e ∧
      (∀ U, M.mem U C ↔ Ropen_d Q S w U) ∧
      (∀ U W, Entry_d M U W V ↔ M.mem U C ∧ M.mem W C ∧ M.MemberSubset U W) ∧ BooleanZF.Cba_d I C V d ∧
      M.IsSetBijectionFromTo I G C A ∧ BooleanZF.Cbh_d I C V d A T e G ∧
      ∀ U W, Entry_d M U W G ↔ M.mem U C ∧ Rpull_d P z F U W := by
  obtain_dep ⟨A,T,e,source,_,sourceOrder,sourceAlgebra⟩ := ropen_completion_l hZF O
  obtain_dep ⟨C,V,d,target,_,targetOrder,targetAlgebra⟩ := ropen_completion_l hZF L
  let ρ : Env M 3 := ⟨fun i => [P,z,F].get i,fun _ => P⟩
  let φ : BinarySchema 3 := { code := closedₛ rpull_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat U W : φ.denote ρ U W ↔ Rpull_d P z F U W := readₛ rpull_sat_l hZF.1 ..
  obtain_dep ⟨G,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := C) (target := A)
    (fun U _ => (rpull_exists_l hZF P z F U).imp fun W hw => (sat U W).mpr hw)
    (fun U _ X Y hx hy => hZF.1.eq_of_same_members X Y (fun p =>
      (((sat U X).mp hx) p).trans (((sat U Y).mp hy) p).symm))
    (fun U W hu hw => (source W).mpr (((sat U W).mp hw).regular_l h L ((target U).mp hu)))
  have graph U W : Entry_d M U W G ↔ M.mem U C ∧ Rpull_d P z F U W :=
    (values U W).trans (and_congr_right fun _ => sat U W)
  have reflect U W X Y (ux : Entry_d M U X G) (wy : Entry_d M W Y G) :
      Entry_d M X Y T ↔ Entry_d M U W V := by
    have hu := fn.input_mem_of_pairMember ux
    have hw := fn.input_mem_of_pairMember wy
    have hx := fn.output_mem_of_pairMember ux
    have hy := fn.output_mem_of_pairMember wy
    have order := (((graph U X).mp ux).2).order_l h L ((graph W Y).mp wy).2 ((target U).mp hu) ((target W).mp hw)
    exact ((sourceOrder X Y).trans (and_iff_right hx |>.trans (and_iff_right hy))).trans
      (order.trans ((targetOrder U W).trans (and_iff_right hu |>.trans (and_iff_right hw))).symm)
  have bij : M.IsSetBijectionFromTo I G C A := by
    refine ⟨⟨fn,fun U W X ux wx => ?_⟩,fun X hx => ?_⟩
    · have hu := fn.input_mem_of_pairMember ux
      have hw := fn.input_mem_of_pairMember wx
      have xx := sourceAlgebra.order.refl X (fn.output_mem_of_pairMember ux)
      exact targetAlgebra.order.antisymm U W hu hw ((reflect U W X X ux wx).mp xx) ((reflect W U X X wx ux).mp xx)
    · obtain_dep ⟨U,hu,pull⟩ := h.ropen_image_l hZF L ((source X).mp hx)
      exact ⟨U,(target U).mpr hu,(graph U X).mpr ⟨(target U).mpr hu,pull⟩⟩
  exact_pack ⟨A,T,e,C,V,d,G,source,sourceOrder,sourceAlgebra,target,targetOrder,targetAlgebra,bij,
    targetAlgebra.order_iso_l I sourceAlgebra.toBoolean_d bij reflect,graph⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_DenseCompletion
