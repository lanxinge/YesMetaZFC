import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensationBound

/-! # 同一壳上的凝聚选择及语言扩张 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d g P x a b V h H D F p : M.Domain}
variable {E B T G N C z y : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (ext : Extensional M) in
/-- 在一份指定的壳上实现凝聚选择。 -/
set_predicate Rwc_good_d / rwc_good_m (X Y B H) in M using ext :=
  ⟪∃ V C F, Rwc_iso_d(H,B,V,C,F) ∧
    ((V ∈ X ∧ C ∈ X) ∨ (Formula.satisfies_extensionalEq_iff_eq(V,Y) ∧
      Formula.satisfies_extensionalEq_iff_eq(C,B)))⟫

variable (l : M.Models KP) in
/-- 扩张结构的每个见证壳仍是旧语言的见证壳，且原语言在该壳上
给出的凝聚选择传给扩张。任何包含旧坍塌的层也包含扩张谓词的原像。 -/
set_predicate Rwc_extension_d / rwc_extension_m (ω X Y B c E e) in M using l,l.1 :=
  ⟪∀ H, Rw_hull_d(ω,e,Y,H) → Rw_hull_d(ω,c,Y,H) ∧
    (Rwc_good_d(X,Y,B,H) → Rwc_good_d(X,Y,E,H)) ∧
    ∀ V C F, Rwc_iso_d(H,B,V,C,F) → ∃ P, Rwc_iso_d(H,E,V,P,F) ∧
      ∀ A α T, KP.ord0_sat_l(α) → Ja_value_d(A,α,T) → V ∈ T → C ∈ T → P ∈ T⟫

theoremₛ Rwc_extension_d.refl_l {l : M.Models KP} :
    Rwc_extension_d l ω X Y B c B c :=
  fun _ h => ⟨h,(fun a => a),fun _ C _ iso => ⟨C,iso,fun _ _ _ _ _ _ h => h⟩⟩

theoremₛ Rwc_extension_d.trans_l {l : M.Models KP}
    (first : Rwc_extension_d l ω X Y B c E e) (next : Rwc_extension_d l ω X Y E e P d) :
    Rwc_extension_d l ω X Y B c P d := by
  intro H h
  have ⟨middle,up,b⟩ := next H h
  have ⟨base,go,a⟩ := first H middle
  refine ⟨base,(fun g => up (go g)),?_⟩
  intro V C F iso
  haveₛ⟨D,id',one⟩ := a V C F iso
  haveₛ⟨G,ig,two⟩ := b V D F id'
  exact ⟨G,ig,fun A α T o lt vt ct => two A α T o lt vt (one A α T o lt vt ct)⟩

theoremₛ Rwc_extension_d.cond_l {l : M.Models KP}
    (ext : Rwc_extension_d l ω X Y B c E e) (base : Rw_cond_d l ω X N Y B c p) :
    Rw_cond_d l ω X N Y E e p := by
  intro H h nh ph
  have ⟨old,lift,_⟩ := ext _ h
  exact lift (base H old nh ph)

include Z in
theoremₛ Rwc_iso_d.unique_l (first : Rwc_iso_d H B V C F) (second : Rwc_iso_d H B T D G) :
    V = T ∧ C = D ∧ F = G := by
  haveₛ⟨tv,m,a⟩ := rwc_iso_iff_l.mp first
  haveₛ⟨tt,n,b⟩ := rwc_iso_iff_l.mp second
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l K m.toMc_map_d n.toMc_map_d tv tt
  exact ⟨rfl,Z.1.eq_of_same_members C D fun z => (a z).trans (b z).symm,rfl⟩

include Z in
/-- 给定实际坍塌时，选择条件不依赖采用了哪份见证。 -/
theoremₛ Rwc_good_d.read_l (good : Rwc_good_d X Y B H) (iso : Rwc_iso_d H B V C F) :
    (M.mem V X ∧ M.mem C X) ∨ (V = Y ∧ C = B) := by
  haveₛ⟨T,D,G,image,alt⟩ := good
  obtain ⟨rfl,rfl,rfl⟩ := iso.unique_l Z image
  exact alt

/-- 整个载体作种子时选择条件自动成立。用于先取得语言扩张，
此处没有把这个种子放进更早层。 -/
theoremₛ rw_cond_self_l (hw : M.IsOmega ω) (ty : M.TransitiveSet Y)
    (hs : Spred_d I c Y B R) (p : M.Domain) : Rw_cond_d k ω X Y Y B c p := by
  intro H h yh ph
  haveₛ⟨V,C,F,j,d,S,tv,iso,_,inv,read,_,_⟩ := h.collapse_l Z hw ty hs ph
  have fix := rw_fixed_l K ty yh tv iso inv
  have same : V = Y := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xv
      haveₛ⟨y,yx⟩ := iso.onto _ xv
      have yy := h.1 _ (iso.function.bound_l yx).1
      exact (fn0_function_l k iso.function).1.2 _ _ _ ((inv _ _).mp (fix y yy)) yx ▸ yy
    · intro xy
      exact (iso.function.bound_l ((inv _ _).mp (fix x xy))).2
  refine ⟨V,C,F,rwc_iso_iff_l.mpr ⟨tv,iso,read⟩,.inr ⟨same,?_⟩⟩
  apply Z.1.eq_of_same_members
  intro x
  refine (read x).trans ⟨?_,fun xb => ⟨x,xb,(inv _ _).mp (fix _ (hs.2.1 _ xb))⟩⟩
  rintro ⟨y,yb,yx⟩
  exact (fn0_function_l k iso.function).1.2 _ _ _ ((inv _ _).mp (fix _ (hs.2.1 _ yb))) yx ▸ yb

end YesMetaZFC.SetTheory.InnerModel
