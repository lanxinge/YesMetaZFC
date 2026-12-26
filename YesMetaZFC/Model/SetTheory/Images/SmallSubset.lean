import YesMetaZFC.Model.SetTheory.Images.RealSurjection
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
open scoped YesMetaZFC.Tactic.Slim

/-! # 实数可满射的无限基数界与子集下传

先在下方模型中选一个共同无限基数界。位于界内的有限串集、
积以及这些集合之间的函数图都可以用同一条序数子集下传引理。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (hM : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)

theoremₛ Ao_onto_d.restrict_l {B μ p ν a} (onto : Ao_onto_d I B μ p)
    (sub : M.MemberSubset ν μ) (ha : M.mem a ν) : ∃ q, Ao_onto_d I B ν q := by
  obtainₛ (point) q,fq,edge := ⟪x ∈ B ↦ v ∈ ν |
    ∃ u, Rd_entry_d(x,u,p) ∧ ((u ∈ ν ∧ v = u) ∨ (u ∉ ν ∧ v = a))⟫ using I
  case value =>
    intro x hx
    obtain ⟨u,_,xu⟩ := onto.1.2.2 x hx
    by_cases hu : M.mem u ν
    · refine ⟨u,hu,⟨u,xu,Or.inl ⟨hu,rfl⟩⟩,?_⟩
      rintro v ⟨t,xt,h⟩
      have eq := onto.1.1.2 x t u xt xu
      subst t
      exact h.elim (fun k => k.2.symm) (fun k => (k.1 hu).elim)
    · refine ⟨a,ha,⟨u,xu,Or.inr ⟨hu,rfl⟩⟩,?_⟩
      rintro v ⟨t,xt,h⟩
      have eq := onto.1.1.2 x t u xt xu
      subst t
      exact h.elim (fun k => (hu k.1).elim) (fun k => k.2.symm)
  refine ⟨q,fq,fun i hi => ?_⟩
  obtain ⟨x,hx,xi⟩ := onto.2 i (sub i hi)
  exact ⟨x,hx,(edge x i).mpr ⟨hx,i,xi,Or.inl ⟨hi,rfl⟩⟩⟩

structure Ao_bound_d (J : kpair_convention_l.Interpretation M) (ω B κ : M.Domain) : Prop where
  base : Baire_d J ω B
  card : M.IsInfiniteCardinal J ω κ
  real : ∃ q, Ao_onto_d J B κ q

theoremₛ ao_bound_l {ω B γ p} (base : Baire_d I ω B) (ord : M.IsOrdinal γ) (onto : Ao_onto_d I B γ p) :
    ∃ κ, Ao_bound_d I ω B κ ∧ M.CardinalLessOrEqual I γ κ := by
  have kp := ZF.modelsKP hM
  have ow := base.1.isOrdinal kp
  have limit (μ) (om : M.IsOrdinal μ) (wm : M.MemberSubset ω μ) (gm : M.MemberSubset γ μ)
      (q) (surj : Ao_onto_d I B μ q) :
      ∃ κ, Ao_bound_d I ω B κ ∧ M.CardinalLessOrEqual I γ κ := by
    obtain ⟨δ,od,sm⟩ := KP.ordinal_successor_l kp om
    have step {x} (ox : M.IsOrdinal x) (sub : M.MemberSubset x μ) :=
      ordinal_down_l kp ox od sub sm.predecessor_mem
    obtain ⟨κ,hκ,card,bound,_⟩ := ZF.common_cardinal_l I hM od (step ow wm) (step ord gm) sm.predecessor_mem
    have km : M.MemberSubset κ μ :=
      ((sm κ).mp hκ).elim (om.transitive κ) (fun eq x hx => (eq x).mp hx)
    obtain ⟨z,_,hz⟩ := base.1.1.1
    obtain ⟨f,hf⟩ := card.2
    obtain ⟨v,hv,_⟩ := hf.1.2.2 z hz
    exact ⟨κ,⟨base,card,surj.restrict_l hM km hv⟩,bound⟩
  rcases KP.ordinal_trichotomy_l kp ow ord with eq | wg | gw
  · exact limit γ ord (eq ▸ fun _ h => h) (fun _ h => h) p onto
  · exact limit γ ord (ord.transitive ω wg) (fun _ h => h) p onto
  · obtain ⟨q,surj⟩ := ao_omega_l hM base
    exact limit ω ow (fun _ h => h) (ow.transitive γ gw) q surj

theoremₛ Ao_bound_d.product_l {ω B κ X Y W} (b : Ao_bound_d I ω B κ)
    (a : M.CardinalLessOrEqual I X κ) (c : M.CardinalLessOrEqual I Y κ)
    (prod : M.IsCartesianProduct I W X Y) : M.CardinalLessOrEqual I W κ :=
  ZF.infinite_product_l I hM b.base.1 b.card a c prod

theoremₛ Ao_bound_d.finite_l {ω B κ X F} (b : Ao_bound_d I ω B κ)
    (a : M.CardinalLessOrEqual I X κ) (space : Fseq_space_d I ω X F) : M.CardinalLessOrEqual I F κ :=
  ZF.fseq_bound_l I hM b.base.1 b.card a space

variable {N : Structure.{v}} (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include ei ef

theoremₛ Ao_bound_d.subset_l {ω B κ} (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    (b : Ao_bound_d I ω B κ) {A} (size : M.CardinalLessOrEqual I A κ)
    {X} (sub : N.MemberSubset X (e A)) : ∃ Y, e Y = X := by
  obtain ⟨g,inj⟩ := size
  obtain ⟨p,onto⟩ := b.real
  let f := e g
  let κ' := e κ
  have fn : N.IsSetInjectionFromTo J f (e A) κ' := image_injection_l e ei ef inj
  letₛ T := ⟪i ∈ κ' | ∃ x ∈ X, Rd_entry_d(x,i,f)⟫
  obtain ⟨D,hD⟩ := ad_ordinal_subset_l hM hN e ei ef b.base space ad b.card.1.1 onto
    (X := T) (fun i hi => ((hT i).mp hi).1)
  letₛ Y := ⟪x ∈ A | ∃ i ∈ D, Rd_entry_d(x,i,g)⟫
  have entries := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  refine ⟨Y,hN.1.eq_of_same_members _ _ fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (ef Y x).mp hx
    obtain ⟨_,i,hi,ai⟩ := (hY a).mp ha
    obtain ⟨y,hy,yi⟩ := ((hT (e i)).mp (hD ▸ (image_member_l e ei ef).mpr hi)).2
    exact fn.2 y (e a) (e i) yi ((entries a i g).mp ai) ▸ hy
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (ef A x).mp (sub x hx)
    obtain ⟨i,hi,ai⟩ := inj.1.2.2 a ha
    have it := (hT (e i)).mpr ⟨(image_member_l e ei ef).mpr hi,e a,hx,(entries a i g).mp ai⟩
    exact (image_member_l e ei ef).mpr ((hY a).mpr
      ⟨ha,i,(image_member_l e ei ef).mp (hD.symm ▸ it),ai⟩)

end YesMetaZFC.SetTheory.Descriptive
