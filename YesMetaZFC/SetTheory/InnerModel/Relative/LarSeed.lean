import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffLayer
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthImage
open scoped YesMetaZFC.Tactic.Slim

/-! # L(A, ℝ) 的二元传递种子与规范载体

任意 A 与 B 取共同的最小传递容器。若 A 是实数族 B 的子集，
只需在原种子中添入 A 本身。此时种子有适用于弱见证的有界刻画。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

set_predicate Lar_tc_d / lar_tc_m (A B S) in M :=
  ⟪Formula.satisfies_isTransitive_iff(S) ∧ A ∈ S ∧ B ∈ S ∧ ∀ T, Formula.satisfies_isTransitive_iff(T) → A ∈ T → B ∈ T → S ⊆ T⟫

/-- 两个参数相同时，种子退化为单参数的传递闭包。 -/
theoremₛ lar_tc_self_iff_l {B S : M.Domain} : Lar_tc_d B B S ↔ Tc_d B S :=
  ⟨fun h => ⟨h.1,h.2.1,fun T t b => h.2.2.2 T t b b⟩,
   fun h => ⟨h.1,h.2.1,h.2.1,fun T t _ b => h.2.2 T t b⟩⟩

theoremₛ lar_tc_unique_l (hE : Extensional M) {A B S T : M.Domain} (h : Lar_tc_d A B S) (k : Lar_tc_d A B T) :
    S = T := hE.eq_of_same_members S T fun y =>
  ⟨h.2.2.2 T k.1 k.2.1 k.2.2.1 y,k.2.2.2 S h.1 h.2.1 h.2.2.1 y⟩

theoremₛ lar_tc_union_l {A B S T : M.Domain} (sub : M.MemberSubset A B)
    (tc : Tc_d B T) (un : ∀ x, M.mem x S ↔ M.mem x T ∨ x = A) : Lar_tc_d A B S := by
  refine ⟨?_,(un A).mpr (.inr rfl),(un B).mpr (.inl tc.2.1),?_⟩
  · intro x hx y hy
    apply (un y).mpr
    apply Or.inl
    rcases (un x).mp hx with h | rfl
    · exact tc.1 x h y hy
    · exact tc.1 B tc.2.1 y (sub y hy)
  · intro U hu au bu x hx
    rcases (un x).mp hx with h | rfl
    · exact tc.2.2 U hu bu x h
    · exact au

theoremₛ Lar_tc_d.members_l (hKP : M.Models KP) {A B S T}
    (tc : Lar_tc_d A B S) (sub : M.MemberSubset A B) (base : Tc_d B T) (x : M.Domain) :
    M.mem x S ↔ M.mem x T ∨ x = A := by
  obtainₛ U, un := ⟪T ∪ {A}⟫
  exact lar_tc_unique_l hKP.1 (lar_tc_union_l sub base un) tc ▸ un x

theoremₛ lar_tc_empty_iff_l (hE : Extensional M) {ω A B S : M.Domain}
    (hw : M.IsOmega ω) (reals : ∀ x, M.mem x B → Fn0_d ω ω x)
    (ne : ∃ x, M.mem x B) (empty : ∀ u, ¬ M.mem u A) :
    Lar_tc_d A B S ↔ Tc_d B S := by
  have inside T (t : M.TransitiveSet T) (b : M.mem B T) : M.mem A T := by
    obtain ⟨r,hr⟩ := ne
    obtain ⟨_,_,p,pair,pr⟩ := (reals r hr).2.1 A (hw.empty_mem_l hE empty)
    obtain ⟨v,vp,av⟩ := (kpair_union_l M pair A).mpr (.inl rfl)
    exact t v (t p (t r (t B b r hr) p pr) v vp) A av
  exact ⟨fun h => ⟨h.1,h.2.2.1,fun T t b => h.2.2.2 T t (inside T t b) b⟩,
    fun h => ⟨h.1,inside S h.1 h.2.1,h.2.1,fun T t _ b => h.2.2 T t b⟩⟩

set_predicate Rf_lar_seed0_d / rf_lar_seed0_m (ω A B S) in M :=
  ⟪Formula.satisfies_isTransitive_iff(S) ∧ A ∈ S ∧ B ∈ S ∧ ∀ x ∈ S,
    Formula.satisfies_extensionalEq_iff_eq(x, A) ∨ Formula.satisfies_extensionalEq_iff_eq(x, B) ∨ x ∈ B ∨
    (∃ r ∈ B, x ∈ r) ∨ (∃ r ∈ B, ∃ p ∈ r, x ∈ p) ∨ x ∈ ω⟫

theoremₛ rf_lar_seed0_delta_l {d} (ω A B S : Term d) : (rf_lar_seed0_m ω A B S).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.conj (.mem ..)
    (.forallMem _ (.disj (.atom ..) (.disj (.atom ..) (.disj (.mem ..)
      (.disj (.existsMem _ (.mem ..)) (.disj (.existsMem _ (.existsMem _ (.mem ..))) (.mem ..)))))))))

theoremₛ rf_lar_seed0_iff_l (hKP : M.Models KP) {ω A B S}
    (trans : M.TransitiveSet ω) (reals : ∀ x, M.mem x B → Fn0_d ω ω x)
    (ne : ∃ x, M.mem x B) (sub : M.MemberSubset A B) :
    Rf_lar_seed0_d ω A B S ↔ Lar_tc_d A B S := by
  obtain ⟨_,_,T,u,v,shape⟩ := rf_seed_exists_l hKP ω B
  have tc := rf_seed_l trans reals ne u v shape
  have mem := (rf_seed0_iff_l hKP trans reals ne).mpr tc
  constructor
  · rintro ⟨t,a,b,h⟩
    refine ⟨t,a,b,fun U tu au bu x hx => ?_⟩
    rcases h x hx with rfl | hx
    · exact au
    · exact tc.2.2 U tu bu x ((mem x).mpr hx)
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,fun x hx => ((h.members_l hKP sub tc x).mp hx).elim
      (fun ht => .inr ((mem x).mp ht)) Or.inl⟩

theoremₛ Lar_tc_d.image_l (hKP : M.Models KP) (hN : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω A B S} (trans : M.TransitiveSet ω) (reals : ∀ x, M.mem x B → Fn0_d ω ω x)
    (ne : ∃ x, M.mem x B) (sub : M.MemberSubset A B) (tc : Lar_tc_d A B S) :
    Lar_tc_d (e A) (e B) (e S) := by
  obtain ⟨_,_,T,u,v,shape⟩ := rf_seed_exists_l hKP ω B
  have base := rf_seed_l trans reals ne u v shape
  apply lar_tc_union_l ((image_subset_iff_l e ei ef).mpr sub) (real_tc_image_l hKP hN e ei ef trans reals ne base)
  intro y
  rw [ef S y,ef T y]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((tc.members_l hKP sub base x).mp hx).elim (fun h => .inl ⟨x,h,rfl⟩) (fun h => .inr (congrArg e h))
  · rintro (⟨x,hx,rfl⟩ | rfl)
    · exact ⟨x,(tc.members_l hKP sub base x).mpr (.inl hx),rfl⟩
    · exact ⟨A,tc.2.1,rfl⟩

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

include hZF in
theoremₛ lar_tc_exists_l (A B : M.Domain) : ∃ S, Lar_tc_d A B S := by
  obtain ⟨U,u⟩ := ZF.tc_exists_l I hZF A
  obtain ⟨V,v⟩ := ZF.tc_exists_l I hZF B
  letₛ S := ⟪U ∪ V⟫
  refine ⟨S,?_,(hS A).mpr (.inl u.2.1),(hS B).mpr (.inr v.2.1),?_⟩
  · intro x hx y hy
    exact (hS y).mpr (((hS x).mp hx).imp (fun xu => u.1 x xu y hy) (fun xv => v.1 x xv y hy))
  · exact fun T t a b x hx => ((hS x).mp hx).elim (u.2.2 T t a x) (v.2.2 T t b x)

noncomputable def Lar_seed_d (ω A B S : M.Domain) : Prop := Baire_d I ω B ∧ Lar_tc_d A B S

theoremₛ lar_seed_exists_l (A : M.Domain) : ∃ ω B S, Lar_seed_d hZF ω A B S := by
  obtain ⟨ω,B,_,space,_⟩ := lr_seed_exists_l hZF
  obtain ⟨S,tc⟩ := lar_tc_exists_l hZF A B
  exact ⟨ω,B,S,space,tc⟩

noncomputable def Lar_d (A x : M.Domain) : Prop := ∃ ω B S, Lar_seed_d hZF ω A B S ∧ La_d S x

theoremₛ lar_iff_l {ω A B S} (seed : Lar_seed_d hZF ω A B S) (x : M.Domain) :
    Lar_d hZF A x ↔ La_d S x := by
  refine ⟨?_,fun h => ⟨ω,B,S,seed,h⟩⟩
  rintro ⟨w,C,T,⟨space,tc⟩,hx⟩
  have ew := space.1.eq_l hZF.1 seed.1.1
  subst w
  have eq := baire_unique_l I hZF.1 space seed.1
  subst C
  exact lar_tc_unique_l hZF.1 tc seed.2 ▸ hx

/-- 以存在量词给出成员类，不选择实数族、传递闭包或层号。 -/
noncomputable def lar_model_l (A : M.Domain) : Structure.{u} where
  Domain := {x : M.Domain // Lar_d hZF A x}
  nonempty := (lar_seed_exists_l hZF A).elim fun ω h => h.elim fun B h => h.elim fun S h =>
    ⟨⟨S,ω,B,S,h,la_seed_l S (ZF.models_kpi_l hZF)⟩⟩
  mem x y := M.mem x.val y.val

theoremₛ lar_model_eq_l {ω A B S} (seed : Lar_seed_d hZF ω A B S) :
    lar_model_l hZF A = la_model_l S (ZF.models_kpi_l hZF) := by
  have eq : Lar_d hZF A = La_d S := funext (fun x => propext (lar_iff_l hZF seed x))
  have lift (P Q : M.Domain → Prop) (hp : Nonempty {x // P x}) (hq : Nonempty {x // Q x}) (e : P = Q) :
      ({ Domain := {x // P x}, nonempty := hp, mem := fun x y => M.mem x.val y.val } : Structure) =
      { Domain := {x // Q x}, nonempty := hq, mem := fun x y => M.mem x.val y.val } := by cases e; rfl
  balance [lift]

theoremₛ lar_model_zf_l (A : M.Domain) : (lar_model_l hZF A).Models ZF := by
  obtain ⟨ω,B,S,seed⟩ := lar_seed_exists_l hZF A
  rw [lar_model_eq_l hZF seed]
  exact la_model_zf_l S hZF seed.2.1

theoremₛ lar_baire_ne_l {ω B} (base : Baire_d I ω B) : ∃ r, M.mem r B := by
  letₛ r := ⟪idₛ(ω)⟫ using I
  exact ⟨r,(base.2 r).mpr hr.1.1⟩

theoremₛ lar_empty_seed_l {ω A B S} (seed : Lr_seed_d hZF ω B S) (empty : ∀ y, ¬ M.mem y A) :
    Lar_seed_d hZF ω A B S :=
  ⟨seed.1,(lar_tc_empty_iff_l hZF.1 seed.1.1 (fun y hy => fn0_of_function_l (ZF.modelsKP hZF)
    ((seed.1.2 y).mp hy)) (lar_baire_ne_l hZF seed.1) empty).mpr seed.2⟩

theoremₛ lar_model_empty_eq_l {A} (empty : ∀ y, ¬ M.mem y A) : lar_model_l hZF A = lr_model_l hZF := by
  obtain ⟨_,_,_,seed⟩ := lr_seed_exists_l hZF
  exact (lar_model_eq_l hZF (lar_empty_seed_l hZF seed empty)).trans (lr_model_eq_l hZF seed).symm

/-- 没有新实数时，派生并类内部的种子及所有相对层仍由原来的集合给出。 -/
theoremₛ lar_self_l {ω A B S} (hw : M.IsOmega ω) (tc : Lar_tc_d A B S)
    (reals : ∀ x, La_d S x → (Fn0_d ω ω x ↔ M.mem x B)) :
    let D := la_model_l S (ZF.models_kpi_l hZF)
    let hD := la_model_zf_l S hZF tc.1
    ∃ w u b s : D.Domain, w.val = ω ∧ u.val = A ∧ b.val = B ∧ s.val = S ∧
      Lar_seed_d hD w u b s ∧ ∀ x : D.Domain, La_d s x := by
  let K := ZF.models_kpi_l hZF
  let D := la_model_l S K
  let w : D.Domain := ⟨ω,la_ordinal_l S K tc.1 (hw.isOrdinal (ZF.modelsKP hZF))⟩
  let s : D.Domain := ⟨S,la_seed_l S K⟩
  let u : D.Domain := ⟨A,la_transitive_l S K tc.1 s.property tc.2.1⟩
  let b : D.Domain := ⟨B,la_transitive_l S K tc.1 s.property tc.2.2.1⟩
  have base : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF tc.1))) w b :=
    ⟨la_omega_l S hZF tc.1 hw,fun f => (reals f.val f.property).symm.trans
      ((Iff.intro (fn0_function_l (ZF.modelsKP hZF)) (fn0_of_function_l (ZF.modelsKP hZF))).trans
        (la_function_l S hZF tc.1 w w f).symm)⟩
  have seed : Lar_tc_d u b s := by
    refine ⟨fun x hx y hy => tc.1 x.val hx y.val hy,tc.2.1,tc.2.2.1,?_⟩
    intro T t a h x hx
    exact tc.2.2.2 T.val (image_transitive_l (M := D) (N := M) Subtype.val (la_full_l S K tc.1) t) a h x.val hx
  exact ⟨w,u,b,s,rfl,rfl,rfl,rfl,⟨base,seed⟩,fun x => la0_inner_of_outer_l hZF tc.1 x.property⟩

theoremₛ lar_native_l {ω A B S} (seed : Lar_seed_d hZF ω A B S) :
    let D := la_model_l S (ZF.models_kpi_l hZF)
    let hD := la_model_zf_l S hZF seed.2.1
    ∃ w u b s : D.Domain, w.val = ω ∧ u.val = A ∧ b.val = B ∧ s.val = S ∧
      Lar_seed_d hD w u b s ∧ ∀ x : D.Domain, La_d s x :=
  lar_self_l hZF seed.1.1 seed.2 (fun x _ =>
    (Iff.intro (fn0_function_l (ZF.modelsKP hZF)) (fn0_of_function_l (ZF.modelsKP hZF))).trans
      (seed.1.2 x).symm)

end YesMetaZFC.SetTheory.InnerModel.Relative
