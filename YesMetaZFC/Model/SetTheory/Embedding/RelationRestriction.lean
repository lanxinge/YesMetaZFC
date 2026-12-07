import YesMetaZFC.Model.SetTheory.Embedding.Relative
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax

/-! # 原关系模型中的成员截面初等限制 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

section
variable {b B R c X S H : M.Domain} (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) b c B R X S)
local notation "L[" z "," h "]" => smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) (And.left (And.right (Ssub_d.source h)))
local notation "K[" z "," h "]" => smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := S) (And.left (And.right (Ssub_d.target h)))

/-- 截面公式的原值等于母行中量词约束在标记内的公式值。 -/
theorem smdl_cut_formula_l (hm : M.mem H B) (cut : ∀ x, M.mem x X ↔ Rd_entry_d x H R)
    (tr : (L[Z,sub]).TransitiveSet ⟨H,hm⟩) {n d} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (K[Z,sub]) n) (η : Env (L[Z,sub]) d) (T : Term d) (a : Fin n → Term d)
    (ht : T.eval η = ⟨H,hm⟩) (hs : ∀ i, (a i).eval η = ⟨(ρ.bound i).val,sub.subset _ (ρ.bound i).property⟩) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η (lr_rel_m φ T a) := by
  obtain_dep ⟨x,hx⟩ := sub.target.2.1
  let nc : Nonempty {x : (L[Z,sub]).Domain // (L[Z,sub]).mem x ⟨H,hm⟩} :=
    ⟨⟨⟨x,sub.subset x hx⟩,(cut x).mp hx⟩⟩
  let e (x : (K[Z,sub]).Domain) : (rt_model_l (⟨H,hm⟩ : (L[Z,sub]).Domain) nc).Domain := by
    let y : (L[Z,sub]).Domain := ⟨x.val,sub.subset x.val x.property⟩
    change {z : (L[Z,sub]).Domain // (L[Z,sub]).mem z ⟨H,hm⟩}
    refine ⟨y,?_⟩
    change Rd_entry_d x.val H R
    exact (cut x.val).mp x.property
  have onto : Function.Surjective e := by
    intro y
    let x : (K[Z,sub]).Domain := ⟨y.val.val,(cut y.val.val).mpr y.property⟩
    exact ⟨x,Subtype.ext (Subtype.ext rfl)⟩
  have rel (x y : (K[Z,sub]).Domain) : (K[Z,sub]).mem x y ↔
      (rt_model_l (M := (L[Z,sub])) ⟨H,hm⟩ nc).mem (e x) (e y) :=
    (sub.relation x.val y.val).trans ((and_iff_right x.property).trans (and_iff_right y.property))
  exact (formula_image_l e onto rel φ ρ).trans
    (sc_relative_sat_l tr nc φ closed (image_env_l e ρ) η T a ht hs).symm

private theorem smdl_cut_ext_l (hm : M.mem H B) (cut : ∀ x, M.mem x X ↔ Rd_entry_d x H R)
    (tr : (L[Z,sub]).TransitiveSet ⟨H,hm⟩) (ext : Rf_ext_d I B R) : Rf_ext_d I X S := by
  intro x hx y hy eq
  apply ext x (sub.subset x hx) y (sub.subset y hy)
  intro z hz
  have xd : Rd_entry_d z x R → M.mem z X := fun zx =>
    (cut z).mpr (tr ⟨x,sub.subset x hx⟩ ((cut x).mp hx) ⟨z,hz⟩ zx)
  have yd : Rd_entry_d z y R → M.mem z X := fun zy =>
    (cut z).mpr (tr ⟨y,sub.subset y hy⟩ ((cut y).mp hy) ⟨z,hz⟩ zy)
  exact ⟨fun zx => ((sub.relation z y).mp ((eq z (xd zx)).mp ((sub.relation z x).mpr ⟨xd zx,hx,zx⟩))).2.2,
    fun zy => ((sub.relation z x).mp ((eq z (yd zy)).mpr ((sub.relation z y).mpr ⟨yd zy,hy,zy⟩))).2.2⟩

end

/-- 同一标记的两个完整诱导截面具有同一个实际结构码。 -/
theorem Ssub_d.cut_unique_l {b B R H c X T d Y S : M.Domain}
    (left : Ssub_d I b c B R X T) (right : Ssub_d I b d B R Y S)
    (cx : ∀ x, M.mem x X ↔ Rd_entry_d x H R) (cy : ∀ x, M.mem x Y ↔ Rd_entry_d x H R) : c = d := by
  have e := Z.1.eq_of_same_members X Y (fun x => (cx x).trans (cy x).symm)
  subst Y
  have r := left.target.2.2.1.eq_of_pairMember_iff Z.1 right.target.2.2.1
    (fun x y => (left.relation x y).trans (right.relation x y).symm)
  subst S
  exact (kp_pair_l (ZF.modelsKP Z)).unique left.target.1 right.target.1

/-- 母行初等图的原边限制到标记截面。只用外层背景的良基性读取程序，母行无需良基。 -/
theorem Smap_d.cut_restrict_l {ω b B R u U S π H J c X T d Y V : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (left : Ssub_d I b c B R X T) (right : Ssub_d I u d U S Y V) (map : Smap_d I ω b u B U π)
    (hj : Rd_entry_d H J π) (cx : ∀ x, M.mem x X ↔ Rd_entry_d x H R) (cy : ∀ y, M.mem y Y ↔ Rd_entry_d y J S)
    (tx : (smdl_structure_l I (R := R) left.source.2.1).TransitiveSet ⟨H,map.1.1.input_mem_of_pairMember hj⟩)
    (ty : (smdl_structure_l I (R := S) right.source.2.1).TransitiveSet ⟨J,map.1.1.output_mem_of_pairMember hj⟩)
    (ex : Rf_ext_d I B R) (ey : Rf_ext_d I U S) :
    ∃ j, Smap_d I ω c d X Y j ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y π := by
  let ρ : Env M 1 := ⟨fun _ => π,fun _ => π⟩
  let ψ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)}
  have read x y : ψ.denote ρ x y ↔ Rd_entry_d x y π := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨j,fn,jread⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (source := X) (target := Y)
    (fun x hx => by
      obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (left.subset x hx)
      exact ⟨y,(read x y).mpr xy⟩)
    (fun x _ y z hy hz => map.1.1.1.2 x y z ((read x y).mp hy) ((read x z).mp hz))
    (fun x y hx hy => (cy y).mpr ((map.relation_l I Z hw left.source right.source ((read x y).mp hy) hj).mp ((cx x).mp hx)))
  have graph x y := (jread x y).trans (and_congr Iff.rfl (read x y))
  have inj : M.IsSetInjectionFromTo I j X Y := ⟨fn,fun x y z xz yz =>
    map.1.2 x y z ((graph x z).mp xz).2 ((graph y z).mp yz).2⟩
  obtain_dep ⟨C,codes⟩ := scode_exists_l I Z hw
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨D,space'⟩ := ZF.exists_functionSpace Z I ω Y
  refine ⟨j,⟨inj,C,codes,fun a f g ha hf hg assign => ?_⟩,graph⟩
  obtain_dep ⟨n,F,r,code,program,hr⟩ := (codes a).mp ha
  have form : Sformula_d I ω a n F r := ⟨code,program,hr⟩
  rw [satisfies_decode_l I Z.1 left.target form space,satisfies_decode_l I Z.1 right.target form space']
  obtain_dep ⟨m,v,φ,_,vw,closed,decode⟩ := sfm_decompile_l Z wf hw program hr
  have vals i : ∃ x : {x // M.mem x X}, Rd_entry_d (v i) x.val f := by
    obtain_dep ⟨x,hx,vx⟩ := hf.2.2 (v i) (vw i)
    exact ⟨⟨x,hx⟩,vx⟩
  obtain_dep ⟨x,hx⟩ := Classical.axiomOfChoice vals
  have vals' i : ∃ y : {x // M.mem x Y}, Rd_entry_d (x i).val y.val j := by
    obtain_dep ⟨y,hy,xy⟩ := fn.2.2 (x i).val (x i).property
    exact ⟨⟨y,hy⟩,xy⟩
  obtain_dep ⟨y,hy⟩ := Classical.axiomOfChoice vals'
  obtain ⟨x₀,hx₀⟩ := left.target.2.1
  obtain ⟨y₀,hy₀⟩ := right.target.2.1
  let α : Env (smdl_structure_l I (R := T) left.target.2.1) m := ⟨x,fun _ => ⟨x₀,hx₀⟩⟩
  let β : Env (smdl_structure_l I (R := V) right.target.2.1) m := ⟨y,fun _ => ⟨y₀,hy₀⟩⟩
  let a₀ : (smdl_structure_l I (R := R) left.source.2.1).Domain := ⟨H,map.1.1.input_mem_of_pairMember hj⟩
  let b₀ : (smdl_structure_l I (R := S) right.source.2.1).Domain := ⟨J,map.1.1.output_mem_of_pairMember hj⟩
  let ξ := (⟨fun i => ⟨(x i).val,left.subset _ (x i).property⟩,fun _ => a₀⟩ :
    Env (smdl_structure_l I (R := R) left.source.2.1) m).push a₀
  let η := (⟨fun i => ⟨(y i).val,right.subset _ (y i).property⟩,fun _ => b₀⟩ :
    Env (smdl_structure_l I (R := S) right.source.2.1) m).push b₀
  let Φ := lr_rel_m φ (.newest : Term (m+1)) (fun i => .bound i.succ)
  have move := smap_source_l I Z hw left.source right.source map Φ (lr_rel_closed_l φ closed _ _ rfl (fun _ => rfl))
    ξ η (Fin.cases hj (fun i => ((graph _ _).mp (hy i)).2))
  have old := smdl_cut_formula_l Z left a₀.property cx tx φ closed α ξ .newest (fun i => .bound i.succ) rfl (fun _ => rfl)
  have new := smdl_cut_formula_l Z right b₀.property cy ty φ closed β η .newest (fun i => .bound i.succ) rfl (fun _ => rfl)
  exact (decode X T E c f left.target (smdl_cut_ext_l Z left a₀.property cx tx ex) space
    ((space f).mpr hf) α hx).trans (old.trans (move.trans (new.symm.trans
      (decode Y V D d g right.target (smdl_cut_ext_l Z right b₀.property cy ty ey) space'
        ((space' g).mpr hg) β (fun i => assign (v i) (vw i) _ _ (hx i) (hy i))).symm)))

end YesMetaZFC.SetTheory.Internal
