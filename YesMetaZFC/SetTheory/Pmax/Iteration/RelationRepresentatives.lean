import YesMetaZFC.SetTheory.Pmax.Iteration.RelationPair
import YesMetaZFC.Model.SetTheory.Relations.Ultrafilter
import YesMetaZFC.Model.SetTheory.Relations.FunctionFamily

/-! # 原关系大小模型的同一子集迹与函数代表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u v w
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section Image
variable {L : Structure.{v}} {K : Structure.{w}} (e : L.Domain → K.Domain) (ei : Function.Injective e)
variable (full : ∀ a y, K.mem y (e a) ↔ ∃ x, L.mem x a ∧ e x = y)
include ei full

private theorem il_fn_image_l (l : Extensional L) (k : Extensional K) (a b f : L.Domain) :
    Fn0_d a b f ↔ Fn0_d (e a) (e b) (e f) := by
  let ρ : Env L 3 := ⟨fun i => [a,b,f].get i,fun _ => f⟩
  exact (fn0_sat_l l ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e ei full (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).trans
    (fn0_sat_l k _ (.bound 0) (.bound 1) (.bound 2)))

private theorem il_entry_image_l (l : Extensional L) (k : Extensional K) (a b f : L.Domain) :
    Rd_entry_d a b f ↔ Rd_entry_d (e a) (e b) (e f) := by
  let ρ : Env L 3 := ⟨fun i => [a,b,f].get i,fun _ => f⟩
  exact (rd_entry0_sat_l l ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e ei full (rd_entry0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).trans
    (rd_entry0_sat_l k _ (.bound 0) (.bound 1) (.bound 2)))

private theorem il_union_image_l (l : L.Models KP) (k : K.Models KP) (a b : L.Domain) :
    L.IsUnionOf b a ↔ K.IsUnionOf (e b) (e a) := by
  let ρ : Env L 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  let p : Term 2 := .bound 0
  let q : Term 2 := .bound 1
  exact (rd_graph_sat_l l ρ .union p p p q).symm.trans
    ((delta0_image_l e ei full (rd_graph_delta_l .union p p p q) ρ).trans
    (rd_graph_sat_l k _ .union p p p q))

end Image

/-- 源模型自己拥有的全部函数码及其实际坐标图。 -/
noncomputable def Il_rel_family_d {c X R E t κ : M.Domain} (src : Smdl_d I c X R) (k : M.mem κ X) (G : M.Domain) : Prop :=
  let L := smdl_structure_l I (R := R) src.2.1
  ∀ g, M.mem g G ↔ Fn0_d E X g ∧
    ∃ B f : L.Domain, Fn0_d (⟨κ,k⟩ : L.Domain) B f ∧ Rc_graph_d I X R t f.val g

section Pair
variable {c N R d D S m κ P E t : M.Domain}
variable (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d N R D S)
variable (mN : M.mem m N) (κD : M.mem κ D) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
variable (kpD : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1).Models KP) (kpN : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).Models KP)
variable (tr : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).TransitiveSet ⟨m,mN⟩)
variable (coords : ∀ x, M.mem x E ↔ Rd_entry_d x κ R)
variable (rows : ∀ x y, Rd_entry_d x y t ↔ M.mem x E ∧ x = y)

include Z sub mN κD cut tr coords rows in
/-- κ 的每个坐标都已经在小模型中。恒等坐标图也可以作为小模型的图。 -/
theorem il_cut_coordinates_l (fn : Fn0_d E N t) : Fn0_d E D t ∧
    ∀ x, M.mem x E → Rd_entry_d x κ S := by
  have small x (xe : M.mem x E) : M.mem x D :=
    (cut x).mpr (tr ⟨κ,sub.subset κ κD⟩ ((cut κ).mp κD) ⟨x,(sub.source.2.2.2 x κ ((coords x).mp xe)).1⟩
      ((coords x).mp xe))
  exact ⟨fn.retarget_l (fun x y xy => ((rows x y).mp xy).2 ▸ small x ((rows x y).mp xy).1),
    fun x h => (sub.relation x κ).mpr ⟨small x h,κD,(coords x).mp h⟩⟩

include Z sub cut kpN tr coords rows in
/-- 把大模型的子集迹先截到 κ。原生子集闭性使这个集合属于同一个小截面。 -/
theorem il_cut_trace_l {B : M.Domain}
    (pD : M.mem P D)
    (budget : Il_budget_d (M := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1) ⟨κ,sub.subset κ κD⟩ ⟨m,mN⟩ ⟨P,sub.subset P pD⟩)
    (source : Rt_source_d (kp_pair_l (ZF.modelsKP Z)) N R E t B) : Rt_source_d (kp_pair_l (ZF.modelsKP Z)) D S E t B := by
  intro A
  constructor
  · intro h
    obtain_dep ⟨Q,qN,trace⟩ := (source A).mp h
    let a : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).Domain := ⟨Q,qN⟩
    let k : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).Domain := ⟨κ,sub.subset κ κD⟩
    obtain_dep ⟨F,inter⟩ := KP.intersection_exists_d kpN a k
    have fk : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).MemberSubset F k := fun x h => ((inter x).mp h).2
    have fD : M.mem F.val D := (cut F.val).mpr (budget.2.2.2.2.1 k ((cut κ).mp κD) F fk)
    refine ⟨F.val,fD,fun x => (trace x).trans (and_congr_right fun xe => ?_)⟩
    have kx := (coords x).mp xe
    have xN := (sub.source.2.2.2 x κ kx).1
    have xd := (cut x).mpr (tr k ((cut κ).mp κD) ⟨x,xN⟩ kx)
    have val : Rd_entry_d x Q R ↔ Rd_entry_d x F.val S :=
      ((inter ⟨x,xN⟩).trans (and_iff_left kx)).symm.trans
        ((sub.relation x F.val).trans ((and_iff_right xd).trans (and_iff_right fD))).symm
    exact ⟨fun ⟨y,xy,yq⟩ => by
        have e := ((rows x y).mp xy).2
        exact ⟨x,(rows x x).mpr ⟨xe,rfl⟩,val.mp (e.symm ▸ yq)⟩,
      fun ⟨y,xy,yf⟩ => by
        have e := ((rows x y).mp xy).2
        exact ⟨x,(rows x x).mpr ⟨xe,rfl⟩,val.mpr (e.symm ▸ yf)⟩⟩
  · rintro ⟨Q,qD,trace⟩
    apply (source A).mpr
    refine ⟨Q,sub.subset Q qD,fun x => (trace x).trans (and_congr_right fun _ => ?_)⟩
    refine exists_congr fun y => and_congr_right fun xy => ?_
    have xm := tr ⟨κ,sub.subset κ κD⟩ ((cut κ).mp κD) ⟨x,(sub.source.2.2.2 x κ ((coords x).mp ((rows x y).mp xy).1)).1⟩
        ((coords x).mp ((rows x y).mp xy).1)
    have yd := (cut y).mpr (((rows x y).mp xy).2 ▸ xm)
    exact (sub.relation y Q).trans ((and_iff_right yd).trans (and_iff_right qD))

include Z sub mN κD cut kpD kpN tr coords rows in
/-- 小商代表逐图进入大商。反向用由两次并集给出的内部值域界读回小模型中的有界函数。 -/
theorem il_cut_representatives_l (big : Fn0_d E N t) :
    ∃ F G, Il_rel_family_d (E := E) (t := t) Z sub.target κD F ∧
      Il_rel_family_d (E := E) (t := t) Z sub.source (sub.subset κ κD) G ∧
      M.MemberSubset F G ∧
      let K := smdl_structure_l I (R := R) sub.source.2.1
      ∀ g (f : K.Domain), M.mem g G → M.mem f.val D →
        Fn0_d (⟨κ,sub.subset κ κD⟩ : K.Domain) (⟨m,mN⟩ : K.Domain) f →
        Rc_graph_d I N R t f.val g → M.mem g F := by
  let L := smdl_structure_l I (R := S) sub.target.2.1
  let K := smdl_structure_l I (R := R) sub.source.2.1
  let e := il_cut_map_l Z sub
  have ei := il_cut_map_inj_l Z sub
  have full := il_cut_map_full_l Z sub mN cut tr
  let k : L.Domain := ⟨κ,κD⟩
  let h : K.Domain := ⟨m,mN⟩
  obtain_dep ⟨small,cd⟩ := il_cut_coordinates_l Z sub mN κD cut tr coords rows big
  have smallDom s x (sx : Rd_entry_d s x t) : Rd_entry_d x κ S := by
    obtain ⟨se,rfl⟩ := (rows s x).mp sx
    exact cd _ se
  have bigDom s x (sx : Rd_entry_d s x t) : Rd_entry_d x κ R := by
    obtain ⟨se,rfl⟩ := (rows s x).mp sx
    exact (coords s).mp se
  have extL : Rf_ext_d I D S := fun a ha b hb eq => congrArg (fun x : L.Domain => x.val)
    (kpD.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  have extK : Rf_ext_d I N R := fun a ha b hb eq => congrArg (fun x : K.Domain => x.val)
    (kpN.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => eq x.val x.property))
  obtain_dep ⟨F,fs,_⟩ := smdl_function_family_l Z sub.target extL k small smallDom
  obtain_dep ⟨G,gs,_⟩ := smdl_function_family_l Z sub.source extK (e k) big bigDom
  have specF : Il_rel_family_d (E := E) (t := t) Z sub.target κD F := fun g => (fs g).trans
    (and_congr_right fun fn => exists_congr fun B => exists_congr fun f => and_congr_right fun _ =>
      (rc_graph_native_l I sub.target.2.1 kpD.1 small fn f).symm)
  have specG : Il_rel_family_d (E := E) (t := t) Z sub.source (sub.subset κ κD) G := fun g => (gs g).trans
    (and_congr_right fun fn => exists_congr fun B => exists_congr fun f => and_congr_right fun _ =>
      (rc_graph_native_l I sub.source.2.1 kpN.1 big fn f).symm)
  refine_pack ⟨F,G,specF,specG,?_,?_⟩
  · intro g hg
    obtain_dep ⟨fd,B,f,ff,dec⟩ := (specF g).mp hg
    have gn := fd.mono_target_l sub.subset
    have fgn := (il_fn_image_l e ei full kpD.1 kpN.1 k B f).mp ff
    refine (specG g).mpr ⟨gn,e B,e f,fgn,
      (rc_graph_native_l I sub.source.2.1 kpN.1 big gn (e f)).mpr ?_⟩
    intro s x y sx
    have xD := (small.bound_l sx).2
    let x₀ : L.Domain := ⟨x.val,xD⟩
    have xx : e x₀ = x := Subtype.ext rfl
    classical
    by_cases yD : M.mem y.val D
    · let y₀ : L.Domain := ⟨y.val,yD⟩
      have yy : e y₀ = y := Subtype.ext rfl
      exact ((rc_graph_native_l I sub.target.2.1 kpD.1 small fd f).mp dec s x₀ y₀ sx).trans
        (xx ▸ yy ▸ (il_entry_image_l e ei full kpD.1 kpN.1 x₀ y₀ f))
    · exact iff_of_false (fun h => yD (fd.bound_l h).2) (fun h => by
        obtain_dep ⟨z,_,ez⟩ := (full B y).mp (fgn.bound_l h).2
        exact yD (congrArg (fun x : K.Domain => x.val) ez ▸ z.property))
  · dsimp only
    intro g f gg hf ff dec
    have gn := ((specG g).mp gg).1
    let f₀ : L.Domain := ⟨f.val,hf⟩
    have ef : e f₀ = f := Subtype.ext rfl
    obtain_dep ⟨B,ub⟩ := KP.exists_union kpD f₀
    obtain_dep ⟨C,uc⟩ := KP.exists_union kpD B
    have eb := (il_union_image_l e ei full kpD kpN f₀ B).mp ub
    have ec := (il_union_image_l e ei full kpD kpN B C).mp uc
    have base : Fn0_d (e k) h (e f₀) := ef.symm ▸ ff
    have ff' : Fn0_d (e k) (e C) (e f₀) := base.retarget_l (fun x y xy => by
      obtain_dep ⟨p,hp,pf⟩ := xy
      obtain_dep ⟨_,q,_,pair,pp⟩ := hp
      exact (ec y).mpr ⟨q,(eb q).mpr ⟨p,pf,(pp q).mpr (.inr rfl)⟩,(pair y).mpr (.inr rfl)⟩)
    have ff₀ := (il_fn_image_l e ei full kpD.1 kpN.1 k C f₀).mpr ff'
    have bigChart := (rc_graph_native_l I sub.source.2.1 kpN.1 big gn f).mp dec
    have gd : Fn0_d E D g := gn.retarget_l (fun x y xy => by
      have xe := (gn.bound_l xy).1
      let v : K.Domain := ⟨x,(big.bound_l ((rows x x).mpr ⟨xe,rfl⟩)).2⟩
      let w : K.Domain := ⟨y,(gn.bound_l xy).2⟩
      exact (cut y).mpr (ff.bound_l ((bigChart x v w ((rows x x).mpr ⟨xe,rfl⟩)).mp xy)).2)
    refine (specF g).mpr ⟨gd,C,f₀,(ff₀ : Fn0_d k C f₀),
      (rc_graph_native_l I sub.target.2.1 kpD.1 small gd f₀).mpr ?_⟩
    intro s x y sx
    exact (bigChart s (e x) (e y) sx).trans
      (ef ▸ (il_entry_image_l e ei full kpD.1 kpN.1 x y f₀)).symm

end Pair
end YesMetaZFC.SetTheory.Pmax
