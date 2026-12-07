import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorNormalize
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 同一原滤子确定同一个传递后继及其箭头 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 归一到同一成员截面后，代表族、等价类、商关系和常值映射都逐项相同。
    指定的两个传递目标随后由 Mostowski 唯一性识别。 -/
theorem il_succ_transitive_unique_l {ω c X R κ J H a Y S f b W T g : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (κX : M.mem κ X)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (d₀ : Smem_d I a Y S) (tr₀ : M.TransitiveSet Y) (d₁ : Smem_d I b W T) (tr₁ : M.TransitiveSet W)
    (s₀ : Il_succ_d I ω c X R κ J H a Y S f) (s₁ : Il_succ_d I ω c X R κ J H b W T g) :
    Y = W ∧ a = b ∧ S = T ∧ f = g := by
  obtain_dep ⟨_,D,u,Q,U,c₀,F,p,C,R₀,j,e,cut,id,_,pow,_,eb,em,ef⟩ :=
    il_succ_normalize_l Z hw src κX kp th un s₀
  obtain_dep ⟨_,D',u',Q',U',c₁,F',p',C',R₁,j',e',cut',id',_,pow',_,e'b,e'm,e'g⟩ :=
    il_succ_normalize_l Z hw src κX kp th un s₁
  have de := Z.1.eq_of_same_members D D' fun x => (cut x).trans (cut' x).symm
  subst D'
  obtain_dep ⟨fu,_,_,_,_,ut,ff,cm,jm,jr⟩ := pow
  obtain_dep ⟨fu',_,_,_,_,ut',ff',cm',jm',jr'⟩ := pow'
  have ue := fu.ext_l Z.1 fu' fun i hi => ⟨i,(id i i).mpr ⟨hi,rfl⟩,(id' i i).mpr ⟨hi,rfl⟩⟩
  subst u'
  have ue := Z.1.eq_of_same_members U U' fun x => (ut x).trans (ut' x).symm
  subst U'
  have fe := Z.1.eq_of_same_members F F' fun x => (ff x).trans (ff' x).symm
  subst F'
  have pe := cm.map.projection.1.1.eq_of_pairMember_iff Z.1 cm'.map.projection.1.1
    (fun x y => (cm.map.classes x y).trans (cm'.map.classes x y).symm)
  subst p'
  have ce := Z.1.eq_of_same_members C C' fun x => (cm.map.range x).trans (cm'.map.range x).symm
  subst C'
  have re := cm.code.2.2.1.eq_of_pairMember_iff Z.1 cm'.code.2.2.1 (fun x y => by
    constructor
    · intro xy
      obtain_dep ⟨r,rx⟩ := (cm.map.range x).mp (cm.code.2.2.2 x y xy).1
      obtain_dep ⟨s,sy⟩ := (cm.map.range y).mp (cm.code.2.2.2 x y xy).2
      exact (cm'.relation r s x y rx sy).mpr ((cm.relation r s x y rx sy).mp xy)
    · intro xy
      obtain_dep ⟨r,rx⟩ := (cm'.map.range x).mp (cm'.code.2.2.2 x y xy).1
      obtain_dep ⟨s,sy⟩ := (cm'.map.range y).mp (cm'.code.2.2.2 x y xy).2
      exact (cm.relation r s x y rx sy).mpr ((cm'.relation r s x y rx sy).mp xy))
  subst R₁
  have je := jm.1.1.1.1.eq_of_pairMember_iff Z.1 jm'.1.1.1.1
    (fun x y => (jr x y).trans (jr' x y).symm)
  subst j'
  have iso {c' a' Y' T' e' : M.Domain} (m : Smdl_d I c' C R₀)
      (d : Smem_d I a' Y' T') (tr : M.TransitiveSet Y') (eb : M.IsSetBijectionFromTo I e' C Y')
      (em : Smap_d I ω c' a' C Y' e') : Wc_iso_d C R₀ Y' e' := by
    refine ⟨tr,fn0_of_function_l k eb.1.1,eb.2,fun x _ y _ z _ => eb.1.2 x y z,?_⟩
    intro x _ y _ v vY w wY xv yw
    exact (em.relation_l I Z hw m d.1 xv yw).trans
      ((d.2 v w).trans ((and_iff_right vY).trans (and_iff_right wY)))
  have h := iso cm.code d₀ tr₀ eb em
  have h' := iso cm'.code d₁ tr₁ e'b e'm
  have yw := h.unique_l Z h'
  have ee := h.graph_unique_l Z h'
  subst W e'
  obtain_dep ⟨ab,st⟩ := smem_unique_l I Z.1 d₀ d₁
  exact ⟨rfl,ab,st,It_comp_d.unique_l Z.1 ef e'g⟩

end YesMetaZFC.SetTheory.Pmax
