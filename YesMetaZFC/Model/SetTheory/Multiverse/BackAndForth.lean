import YesMetaZFC.Model.SetTheory.Multiverse.StandardSystem

/-! # 同一标准系统中的往返同构

用完整型延长任意已匹配的有限参数列。每一步各覆盖一个模型的一个枚举元，
原子公式保证所有阶段的匹配并起来是隶属同构。这是 Gitman–Hamkins 的关键引理 6。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project.FirstOrderSemantics
open Logic FirstOrder
universe u v
local_alias "s" => SetSort.set
attribute [local implicit_reducible] SetTheory.signature

variable {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}

noncomputable def Gh_agree_d {Δ : SortContext ℒ} (a : FirstOrder.Env (model_l M) [] Δ)
    (b : FirstOrder.Env (model_l N) [] Δ) : Prop :=
  ∀ φ : OpenFormula ℒ Δ, φ.satisfies a ↔ φ.satisfies b

theorem Gh_agree_d.symm_l {Δ : SortContext ℒ} {a : FirstOrder.Env (model_l M) [] Δ}
    {b : FirstOrder.Env (model_l N) [] Δ} (h : Gh_agree_d a b) : Gh_agree_d b a := fun φ => (h φ).symm

private theorem list_conj_l {Δ : SortContext ℒ} (l : List (OpenFormula ℒ Δ))
    (η : FirstOrder.Env (model_l M) [] Δ) :
    (l.foldr FirstOrder.Formula.conj .truth).satisfies η ↔ ∀ φ ∈ l, φ.satisfies η := by
  induction l with
  | nil => simp [FirstOrder.Formula.satisfies]
  | cons a l ih =>
    change (a.satisfies η ∧ (l.foldr FirstOrder.Formula.conj .truth).satisfies η) ↔ _
    rw [ih, List.forall_mem_cons]

private theorem agree_extend_l (K : M.Models KP) (L : N.Models KP) {w : M.Domain} {z : N.Domain}
    (hw : M.IsOmega w) (hz : N.IsOmega z)
    (S : Mv_saturated_d (model_l M)) (T : Mv_saturated_d (model_l N))
    (tr : ∀ P, Mv_ssy_d M P → Mv_ssy_d N P) {Δ : SortContext ℒ}
    {a : FirstOrder.Env (model_l M) [] Δ} {b : FirstOrder.Env (model_l N) [] Δ}
    (h : Gh_agree_d a b) (x : M.Domain) :
    ∃ y : N.Domain, Gh_agree_d (a.pushFree (sort := s) x) (b.pushFree (sort := s) y) := by
  obtain_dep ⟨y, realize⟩ := gh_ssy_realize_l L hz T b (fun φ => φ.satisfies (a.pushFree x))
    (tr _ (gh_type_ssy_l K hw S (a.pushFree x))) (by
      intro l member
      let φ := l.foldr FirstOrder.Formula.conj .truth
      have witness := (Formula.satisfies_existsFreeTop a φ).mpr ⟨x, (list_conj_l l _).mpr member⟩
      obtain_dep ⟨y, hy⟩ := (Formula.satisfies_existsFreeTop b φ).mp ((h (φ.existsFreeTop s)).mp witness)
      exact ⟨y, (list_conj_l l _).mp hy⟩)
  refine ⟨y, fun φ => ⟨realize φ, ?_⟩⟩
  intro hy
  exact Classical.byContradiction fun hx => realize (.neg φ) hx hy

noncomputable def gh_env_m {A : Type v} (f : A → M.Domain) : (l : List A) →
    FirstOrder.Env (model_l M) [] (List.replicate l.length s)
  | [] => FirstOrder.Env.empty
  | x :: l => (gh_env_m f l).pushFree (f x)

private theorem matched_l (l : List (M.Domain × N.Domain)) (p : M.Domain × N.Domain) (h : p ∈ l) :
    ∃ i : Variable (List.replicate l.length s) s, (gh_env_m Prod.fst l).freeVal i = p.1 ∧
      (gh_env_m Prod.snd l).freeVal i = p.2 := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.here, rfl, rfl⟩
    · obtain_dep ⟨i, il, ir⟩ := ih h
      exact ⟨.there i, il, ir⟩

private theorem agree_atoms_l {l : List (M.Domain × N.Domain)}
    (h : Gh_agree_d (gh_env_m Prod.fst l) (gh_env_m Prod.snd l))
    {a b : M.Domain × N.Domain} (ha : a ∈ l) (hb : b ∈ l) :
    (a.1 = b.1 ↔ a.2 = b.2) ∧ (M.mem a.1 b.1 ↔ N.mem a.2 b.2) := by
  obtain_dep ⟨i, im, jn⟩ := matched_l l a ha
  obtain_dep ⟨j, jm, kn⟩ := matched_l l b hb
  have e := h (.equal (.fvar i) (.fvar j))
  have r := h (gh_mem_m (.fvar i) (.fvar j))
  change ((gh_env_m Prod.fst l).freeVal i = (gh_env_m Prod.fst l).freeVal j ↔
    (gh_env_m Prod.snd l).freeVal i = (gh_env_m Prod.snd l).freeVal j) at e
  change (M.mem ((gh_env_m Prod.fst l).freeVal i) ((gh_env_m Prod.fst l).freeVal j) ↔
    N.mem ((gh_env_m Prod.snd l).freeVal i) ((gh_env_m Prod.snd l).freeVal j)) at r
  rw [im,jm,jn,kn] at e r
  exact ⟨e,r⟩

/-- 从指定的初等有限匹配出发，构造带参数的隶属同构。 -/
theorem gh_pointed_iso_l (K : M.Models KP) (L : N.Models KP) {w : M.Domain} {z : N.Domain}
    (hw : M.IsOmega w) (hz : N.IsOmega z)
    (S : Mv_saturated_d (model_l M)) (T : Mv_saturated_d (model_l N))
    (sys : ∀ P, Mv_ssy_d M P ↔ Mv_ssy_d N P)
    (a : Nat → M.Domain) (b : Nat → N.Domain) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (l : List (M.Domain × N.Domain))
    (h : Gh_agree_d (gh_env_m Prod.fst l) (gh_env_m Prod.snd l)) :
    ∃ e : M.Domain → N.Domain, (Function.Injective e ∧ Function.Surjective e) ∧
      (∀ x y, M.mem x y ↔ N.mem (e x) (e y)) ∧
      ∀ p ∈ l, e p.1 = p.2 := by
  let P (p : List (M.Domain × N.Domain)) := Gh_agree_d (gh_env_m Prod.fst p) (gh_env_m Prod.snd p)
  let A := {p // P p}
  have grow (q : Nat × A) : ∃ r : A, (∀ i ∈ q.2.val, i ∈ r.val) ∧
      (∃ y, (a q.1,y) ∈ r.val) ∧ (∃ x, (x,b q.1) ∈ r.val) := by
    obtain_dep ⟨y, f⟩ := agree_extend_l K L hw hz S T (fun U => (sys U).mp) q.2.property (a q.1)
    obtain_dep ⟨x, g⟩ := agree_extend_l L K hz hw T S (fun U => (sys U).mpr) f.symm_l (b q.1)
    exact ⟨⟨(x,b q.1) :: (a q.1,y) :: q.2.val, g.symm_l⟩,
      fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi),
      ⟨y,List.mem_cons_of_mem _ List.mem_cons_self⟩, ⟨x,List.mem_cons_self⟩⟩
  obtain_dep ⟨F, HF⟩ := Classical.axiomOfChoice grow
  let p : Nat → A := Nat.rec ⟨l,h⟩ (fun n p => F (n,p))
  have chain {n m : Nat} (h : n ≤ m) {x : M.Domain × N.Domain} (hx : x ∈ (p n).val) :
      x ∈ (p m).val := by
    induction h with
    | refl => exact hx
    | @step m _ ih => exact (HF (m,p m)).1 x ih
  let G (x : M.Domain) (y : N.Domain) := ∃ n, (x,y) ∈ (p n).val
  have cmp {x x' : M.Domain} {y y' : N.Domain} (h₁ : G x y) (h₂ : G x' y') :
      (x = x' ↔ y = y') ∧ (M.mem x x' ↔ N.mem y y') := by
    obtain_dep ⟨n, hn⟩ := h₁
    obtain_dep ⟨m, hm⟩ := h₂
    exact agree_atoms_l (p (max n m)).property (chain (Nat.le_max_left ..) hn) (chain (Nat.le_max_right ..) hm)
  have total x : ∃ y, G x y := by
    obtain ⟨n, rfl⟩ := ha x
    obtain_dep ⟨y, hy⟩ := (HF (n,p n)).2.1
    exact ⟨y,n+1,hy⟩
  obtain_dep ⟨e, he⟩ := Classical.axiomOfChoice total
  refine ⟨e, ⟨fun _ _ h => (cmp (he _) (he _)).1.mpr h, ?_⟩,
    fun x y => (cmp (he x) (he y)).2, fun q hq => (cmp (he _) ⟨0,hq⟩).1.mp rfl⟩
  intro y
  obtain ⟨n, rfl⟩ := hb y
  obtain_dep ⟨x, hx⟩ := (HF (n,p n)).2.2
  exact ⟨x, (cmp (he x) ⟨n+1,hx⟩).1.mp rfl⟩

/-- 可数可计算饱和模型在理论和标准系统相同时同构。 -/
theorem gh_iso_l (K : M.Models KP) (L : N.Models KP) {w : M.Domain} {z : N.Domain}
    (hw : M.IsOmega w) (hz : N.IsOmega z) (S : Mv_saturated_d (model_l M)) (T : Mv_saturated_d (model_l N))
    (sys : ∀ P, Mv_ssy_d M P ↔ Mv_ssy_d N P)
    (a : ∃ e : Nat → M.Domain, Function.Surjective e) (b : ∃ e : Nat → N.Domain, Function.Surjective e)
    (theory : ∀ φ : Sentence ℒ, φ.TrueIn (model_l M) ↔ φ.TrueIn (model_l N)) :
    ∃ e : M.Domain → N.Domain, (Function.Injective e ∧ Function.Surjective e) ∧
      ∀ x y, M.mem x y ↔ N.mem (e x) (e y) := by
  obtain_dep ⟨a,ha⟩ := a
  obtain_dep ⟨b,hb⟩ := b
  obtain_dep ⟨e,bij,mem,_⟩ := gh_pointed_iso_l K L hw hz S T sys a b ha hb [] theory
  exact ⟨e,bij,mem⟩

end YesMetaZFC.SetTheory.Multiverse
