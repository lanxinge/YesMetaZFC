import YesMetaZFC.Model.Forcing.Boolean.QuotientTrace
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.SetTheory.Card.Basic

section _merged_0_QuotientBasis
/-! # 中间商的旧条件表示及其大小界

载体为主正则开像仍属于商的旧条件。它在中间模型内从 j(C) 分离，
大小直接由旧条件域的实际单射限制得到，不对正则开代数本身作大小假设。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

structure Qb_d (j : M.Domain → N.Domain) (C R Γ : M.Domain) (D B S F : N.Domain) : Prop where
  carrier : ∀ x, N.mem x B ↔ ∃ p, M.mem p C ∧ j p = x ∧ ∃ Y, Entry_d M p Y Γ ∧ N.mem (j Y) D
  order : ∀ x y, Entry_d N x y S ↔ N.mem x B ∧ N.mem y B ∧ Entry_d N x y (j R)
  graph : ∀ x y, Entry_d N x y F ↔ N.mem x B ∧ Entry_d N x y (j Γ)

theorem Qb_d.old_l {j : M.Domain → N.Domain} (inj : Function.Injective j) {C R Γ : M.Domain} {D B S F : N.Domain}
    (k : Qb_d j C R Γ D B S F) (p : M.Domain) :
    N.mem (j p) B ↔ M.mem p C ∧ ∃ Y, Entry_d M p Y Γ ∧ N.mem (j Y) D := by
  apply (k.carrier (j p)).trans
  exact ⟨fun ⟨q,hq,eq,rest⟩ => inj eq ▸ ⟨hq,rest⟩,fun h => ⟨p,h.1,rfl,h.2⟩⟩

theorem quotient_basis_l (hM : M.Models ZF) (hN : N.Models ZF)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {C R L Γ : M.Domain} (O : Preord_d M C R)
    (fn : M.IsSetFunctionFromTo (kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))) Γ C L) (D : N.Domain) :
    ∃ B S F, Qb_d j C R Γ D B S F ∧ Cond_order_d N B S B ∧
      N.IsSetFunctionFromTo (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN))) F B D := by
  let I := kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN))
  have entry := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
  have imageFn := image_function_l (hEN := hN.1) (hPN := KP.exists_pair (ZF.modelsKP hN)) j inj full fn
  let ρ : Env N 2 := ⟨Fin.cases (j Γ) (fun _ => D),fun _ => D⟩
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj (entry_m (.bound 1) .newest (.bound 2)) (.mem .newest (.bound 3))) }
  obtain_dep ⟨B,members⟩ := ZF.separation_exists_d hN φ ρ (j C)
  have read x : N.mem x B ↔ N.mem x (j C) ∧ ∃ y, Entry_d N x y (j Γ) ∧ N.mem y D := by
    apply (members x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,entry_sat_l N hN.1,Formula.satisfies_mem_iff]
    rfl
  have carrier x : N.mem x B ↔ ∃ p, M.mem p C ∧ j p = x ∧ ∃ Y, Entry_d M p Y Γ ∧ N.mem (j Y) D := by
    apply (read x).trans
    constructor
    · rintro ⟨hx,y,xy,yd⟩
      obtain ⟨p,hp,rfl⟩ := (full C x).mp hx
      obtain ⟨Y,_,rfl⟩ := (full L y).mp (imageFn.output_mem_of_pairMember xy)
      exact_pack ⟨p,hp,rfl,Y,(entry p Y Γ).mpr xy,yd⟩
    · rintro ⟨p,hp,rfl,Y,pY,YD⟩
      exact ⟨(image_member_l j inj full).mpr hp,j Y,(entry p Y Γ).mp pY,YD⟩
  have preord : Preord_d N B (j R) := by
    constructor
    · intro x hx
      obtain_dep ⟨p,hp,rfl,_⟩ := (carrier x).mp hx
      exact (entry p p R).mp (O.1 p hp)
    · intro x y z hx hy hz xy yz
      obtain_dep ⟨p,hp,rfl,_⟩ := (carrier x).mp hx
      obtain_dep ⟨q,hq,rfl,_⟩ := (carrier y).mp hy
      obtain_dep ⟨r,hr,rfl,_⟩ := (carrier z).mp hz
      exact (entry p r R).mp (O.2 p q r hp hq hr ((entry p q R).mpr xy) ((entry q r R).mpr yz))
  obtain_dep ⟨S,order,OS,_,_⟩ := preord_order_l hN preord
  obtain_dep ⟨F,cut⟩ := ZF.exists_restriction hN I (j Γ) B
  have restricted := cut.isSetFunctionFromTo imageFn (fun x hx => ((read x).mp hx).1)
  have function : N.IsSetFunctionFromTo I F B D := ⟨restricted.1,restricted.2.1,fun x hx => by
    obtain_dep ⟨_,y,xy,yd⟩ := (read x).mp hx
    exact ⟨y,yd,(cut.2 x y).mpr ⟨hx,xy⟩⟩⟩
  exact_pack ⟨B,S,F,⟨carrier,order,cut.2⟩,OS,function⟩

theorem Qb_d.size_l (hM : M.Models ZF) (hN : N.Models ZF) {j : M.Domain → N.Domain}
    (inj : Function.Injective j) (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {C R Γ X κ : M.Domain} {D B S F : N.Domain} (k : Qb_d j C R Γ D B S F)
    (sub : M.MemberSubset C X)
    (size : M.CardinalLessOrEqual (kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))) X κ) :
    N.CardinalLessOrEqual (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN))) B (j κ) := by
  let I := kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN))
  obtain_dep ⟨f,hf⟩ := size
  have image := image_injection_l (hEN := hN.1) (hPN := KP.exists_pair (ZF.modelsKP hN)) j inj full hf
  have bound : N.MemberSubset B (j X) := by
    intro x hx
    obtain_dep ⟨p,hp,rfl,_⟩ := (k.carrier x).mp hx
    exact (image_member_l j inj full).mpr (sub p hp)
  obtain_dep ⟨g,cut⟩ := ZF.exists_restriction hN I (j f) B
  exact ⟨g,cut.isSetFunctionFromTo image.1 bound,fun x y z xz yz =>
    image.2 x y z ((cut.2 x z).mp xz).2 ((cut.2 y z).mp yz).2⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_QuotientBasis

section _merged_1_QuotientBasisDense
/-! # 旧稠密集在商的旧条件表示上仍稠密 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
variable {j : M.Domain → N.Domain} (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
variable {P R z C Γ E : M.Domain} {D B S F : N.Domain}
include hM hN inj full

theorem Qb_d.dense_set_l (k : Qb_d j C R Γ D B S F) (O : Cond_order_d M P R z)
    (cone : Ropen_d P R z C) (graph : ∀ p Y, Entry_d M p Y Γ → Rpr_d P R z p Y)
    (trace : Qtrace_d j P R z Γ D)
    (dense : ∀ p, M.mem p C → ∃ q, Below_d M P R z q p ∧ M.mem q E) :
    ∀ p, N.mem p B → Dense_d N B S B (fun q => N.mem q (j E)) p := by
  have entry := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
  intro p _ r hr
  obtain_dep ⟨q,hq,rfl,Y,qY,YD⟩ := (k.carrier r).mp hr.1
  let ρ : Env M 3 := ⟨fun i => [E,R,q].get i,fun _ => E⟩
  let φ : UnarySchema 3 := { code := closedₛ .conj (.mem .newest (.bound 1)) (entry_m .newest (.bound 3) (.bound 2)) }
  obtain ⟨E₀,members⟩ := ZF.separation_exists_d hM φ ρ C
  have read s : M.mem s E₀ ↔ M.mem s C ∧ M.mem s E ∧ Entry_d M s q R := by
    apply (members s).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,entry_sat_l M hM.1]
    rfl
  obtain_dep ⟨s,Z,sE,_,sZ,ZD⟩ := trace E₀ Y YD (by
    intro t tY
    have pos := (graph q Y qY).1.1 t tY
    obtain_dep ⟨v,vt,vq⟩ := (graph q Y qY).dense_l hM O tY t (below_refl_l O pos.1 pos.2)
    have vc := cone.2.1 q v (cone.1 q hq).1 ⟨vt.1,vt.2.1,vq⟩ hq
    obtain_dep ⟨s,sv,sE⟩ := dense v vc
    have sc := cone.2.1 v s vt.1 sv vc
    exact ⟨s,below_trans_l O pos.1 sv vt,(read s).mpr ⟨sc,sE,O.trans s v q sv.1 vt.1 (cone.1 q hq).1 sv.2.2 vq⟩⟩)
  obtain_dep ⟨sc,se,sq⟩ := (read s).mp sE
  have sb := (k.old_l inj s).mpr ⟨sc,Z,sZ,ZD⟩
  exact ⟨j s,⟨sb,fun eq => KP.mem_irrefl_d (ZF.modelsKP hN) B (eq ▸ sb),
    (k.order (j s) (j q)).mpr ⟨sb,hr.1,(entry s q R).mp sq⟩⟩,(image_member_l j inj full).mpr se⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientBasisDense
