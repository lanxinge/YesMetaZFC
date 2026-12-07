import YesMetaZFC.Model.SetTheory.Relations.NumericGateRule
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 数字公式的原子和联结词规则 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Nr_same_d / nr_same_m (X p q r) in M using ext :=
  ⟪p ∈ X ∧ Formula.satisfies_extensionalEq_iff_eq(q,p) ∧ Formula.satisfies_extensionalEq_iff_eq(r,p)⟫

private noncomputable def nr_same_task_m : Formula 1 4 := nr_same_m (.bound 3) (.bound 0) (.bound 1) (.bound 2)

private theorem nr_same_task_closed_l : nr_same_task_m.FreeClosed :=
  nr_same_m_freeClosed _ _ _ _ rfl rfl rfl rfl

private theorem nr_same_task_delta_l : nr_same_task_m.IsDelta0 :=
  .conj (.mem ..) (.conj (.atom ..) (.atom ..))

noncomputable def nr_same_rule_m (A k one X : M.Domain) (tags : Fin 3 → M.Domain) (g : Nr_gate) : Af_rule M :=
  nr_gate_rule_m A k one tags (fun _ : Fin 1 => X) g nr_same_task_m nr_same_task_closed_l nr_same_task_delta_l

/-- 常值、否定和二元联结词都只比较同一赋值行。 -/
theorem nr_same_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k f one X : M.Domain} (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (ωA : M.MemberSubset ω A) (XA : M.MemberSubset X A) (ff : Fn0_d ω ω f)
    (tags : Fin 3 → M.Domain) (g : Nr_gate)
    (keys : ∀ i p r, M.mem p X → KPair_d M r (tags i) p → M.mem r A) :
    ¬ (nr_same_rule_m A k one X tags g).reject_d f ↔
      ∀ p, M.mem p X → (Nr_tag_value_d A k f (tags 0) p one ↔
        g.denote (Nr_tag_value_d A k f (tags 1) p one) (Nr_tag_value_d A k f (tags 2) p one)) := by
  have same (u : Fin 3 → M.Domain) :
      Nr_gate_task_d A (fun _ : Fin 1 => X) nr_same_task_m u ↔
        M.mem (u 0) X ∧ u 1 = u 0 ∧ u 2 = u 0 := by
    let ρ : Env M 4 := ⟨@Fin.addCases 3 1 (fun _ => M.Domain) u (fun _ => X),fun _ => A⟩
    have h : Formula.satisfies ρ nr_same_task_m ↔ Nr_same_d X (u 0) (u 1) (u 2) := by
      exact nr_same_sat_l ext ρ (.bound 3) (.bound 0) (.bound 1) (.bound 2)
    exact ⟨fun a => h.mp a.2,fun a => ⟨fun i => Fin.cases (XA _ a.1)
      (Fin.cases (a.2.1.symm ▸ XA _ a.1) (Fin.cases (a.2.2.symm ▸ XA _ a.1) (fun j => Fin.elim0 j))) i,h.mpr a⟩⟩
  have row (u : Fin 3 → M.Domain) (h : M.mem (u 0) X ∧ u 1 = u 0 ∧ u 2 = u 0) :
      ∀ (i : Fin 3), u i = u 0 := fun i =>
    Fin.cases rfl (Fin.cases h.2.1 (Fin.cases h.2.2 (fun j => Fin.elim0 j))) i
  refine (nr_gate_rule_l ext pair ew ref ωA ff tags (fun _ : Fin 1 => X) g nr_same_task_m
    nr_same_task_closed_l nr_same_task_delta_l (fun u hu i p hp => ?_)).trans ?_
  · have h := (same u).mp hu
    exact keys i _ p h.1 (row u h i ▸ hp)
  · constructor
    · intro h p hp
      exact h (fun _ => p) ((same _).mpr ⟨hp,rfl,rfl⟩)
    · intro h u hu
      have a := (same u).mp hu
      simpa only [a.2.1,a.2.2] using h (u 0) a.1

inductive Nr_atom (n : Nat) where
  | dom (i : Fin n)
  | edge (i j : Fin n)

noncomputable def Nr_atom.key_d {n} (b : Nr_atom n) (v : Fin (n+1) → M.Domain) (q : M.Domain) : Prop :=
  match b with
  | .dom i => q = v i.castSucc
  | .edge i j => KPair_d M q (v i.castSucc) (v j.castSucc)

private noncomputable def Nr_atom.key_m {n d} (b : Nr_atom n) (v : Fin (n+1) → Term d) (q : Term d) : Formula 1 d :=
  match b with
  | .dom i => Formula.extensionalEq q (v i.castSucc)
  | .edge i j => kpair0_m q (v i.castSucc) (v j.castSucc)

private theorem Nr_atom.key_sat_l (ext : Extensional M) {n d} (b : Nr_atom n)
    (ρ : Env M d) (v : Fin (n+1) → Term d) (q : Term d) :
    Formula.satisfies ρ (b.key_m v q) ↔ b.key_d (fun i => (v i).eval ρ) (q.eval ρ) := by
  cases b with
  | dom i => exact Formula.satisfies_extensionalEq_iff_eq ext ..
  | edge i j => exact kpair0_sat_l ext ..

private noncomputable def nr_atom_task_m {n} (b : Nr_atom n) : Formula 1 5 :=
  let v (i : Fin (n+1)) : Term (5+(n+1)) := .bound ⟨i.val,by omega⟩
  .conj (.mem (.bound 0) (.bound 4)) (.conj (Formula.extensionalEq (.bound 2) (.bound 1))
    (rt_bexists_m (n+1) (.bound 3)
      (.conj (rt_tuple0_m v (rt_lift_m (n+1) (.bound 0)))
        (b.key_m v (rt_lift_m (n+1) (.bound 1))))))

private theorem nr_atom_task_closed_l {n} (b : Nr_atom n) : (nr_atom_task_m b).FreeClosed := by
  refine ⟨⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,?_⟩
  apply rt_bexists_closed_l _ _ rfl
  refine ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,?_⟩
  cases b with
  | dom i => exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  | edge i j => exact kpair0_m_freeClosed _ _ _ rfl rfl rfl

private theorem nr_atom_task_delta_l {n} (b : Nr_atom n) : (nr_atom_task_m b).IsDelta0 := by
  refine .conj (.mem ..) (.conj (.atom ..) (rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) ?_)))
  cases b with
  | dom => exact .atom ..
  | edge => exact kpair0_delta_l ..

noncomputable def nr_atom_rule_m {n} (ω A k one X t s : M.Domain) (b : Nr_atom n) : Af_rule M :=
  nr_gate_rule_m A k one (fun i => [t,s,s].get i) (fun (i : Fin 2) => [ω,X].get i)
    .copy (nr_atom_task_m b) (nr_atom_task_closed_l b) (nr_atom_task_delta_l b)

private theorem nr_atom_task_sat_l {n} (ext : Extensional M) (b : Nr_atom n) (ρ : Env M 5)
    {ω X p q r : M.Domain} (h₀ : ρ.bound 0 = p) (h₁ : ρ.bound 1 = q) (h₂ : ρ.bound 2 = r)
    (h₃ : ρ.bound 3 = ω) (h₄ : ρ.bound 4 = X) :
    Formula.satisfies ρ (nr_atom_task_m b) ↔ M.mem p X ∧ r = q ∧
      ∃ e : Rt_env ω n, Rt_tuple_d (fun i => (e i).val) p ∧ b.key_d (fun i => (e i).val) q := by
  simp only [nr_atom_task_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq ext,Term.eval_bound,h₀,h₁,h₂,h₄]
  refine and_congr_right fun _ => and_congr_right fun _ => (rt_bexists_sat_l ρ (.bound 3) _).trans ?_
  have row (v : Fin (n+1) → M.Domain) :
      ∀ i : Fin (n+1), (rt_push_d ρ (n+1) v).bound ⟨i.val,by omega⟩ = v i :=
    rt_push_new_l ρ v
  constructor
  · rintro ⟨v,hv,h⟩
    have h' := (Formula.satisfies_conj_iff ..).mp h
    have tuple := (rt_tuple0_sat_l ext ..).mp h'.1
    have key := (b.key_sat_l ext ..).mp h'.2
    simp only [rt_lift_eval_l,Term.eval_bound,row,h₀] at tuple
    simp only [rt_lift_eval_l,Term.eval_bound,row,h₁] at key
    exact ⟨fun i => ⟨v i,h₃ ▸ hv i⟩,tuple,key⟩
  · rintro ⟨e,tuple,key⟩
    let v : Fin (n+1) → M.Domain := fun i => (e i).val
    refine ⟨v,fun i => show M.mem (v i) (ρ.bound 3) from h₃.symm ▸ (e i).property,
      (Formula.satisfies_conj_iff ..).mpr ⟨?_,?_⟩⟩
    · apply (rt_tuple0_sat_l ext ..).mpr
      simpa only [rt_lift_eval_l,Term.eval_bound,row,h₀] using tuple
    · apply (b.key_sat_l ext ..).mpr
      simpa only [rt_lift_eval_l,Term.eval_bound,row,h₁] using key

/-- 原子把赋值行接到载体列或边列的实际键。 -/
theorem nr_atom_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k f one X t s : M.Domain} (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (ωA : M.MemberSubset ω A) (XA : M.MemberSubset X A) (ff : Fn0_d ω ω f)
    {n} (b : Nr_atom n) (space : Rt_table_d (n := n) ω (fun _ => True) X)
    (kt : ∀ p r, M.mem p X → KPair_d M r t p → M.mem r A)
    (ks : ∀ (e : Rt_env ω n) q, b.key_d (fun i => (e i).val) q → M.mem q A ∧
      ∀ r, KPair_d M r s q → M.mem r A) :
    ¬ (nr_atom_rule_m ω A k one X t s b).reject_d f ↔
      ∀ (e : Rt_env ω n) p q, Rt_tuple_d (fun i => (e i).val) p → b.key_d (fun i => (e i).val) q →
        (Nr_tag_value_d A k f t p one ↔ Nr_tag_value_d A k f s q one) := by
  let a (i : Fin 2) : M.Domain := [ω,X].get i
  let tags (i : Fin 3) : M.Domain := [t,s,s].get i
  have task (u : Fin 3 → M.Domain) : Nr_gate_task_d A a (nr_atom_task_m b) u ↔
      M.mem (u 0) X ∧ u 2 = u 1 ∧
        ∃ e : Rt_env ω n, Rt_tuple_d (fun i => (e i).val) (u 0) ∧ b.key_d (fun i => (e i).val) (u 1) := by
    let ρ : Env M 5 := ⟨@Fin.addCases 3 2 (fun _ => M.Domain) u a,fun _ => A⟩
    have h := nr_atom_task_sat_l ext b ρ (ω := ω) (X := X) (p := u 0) (q := u 1) (r := u 2)
      rfl rfl rfl rfl rfl
    refine ⟨fun hu => h.mp hu.2,fun hu => ⟨?_,h.mpr hu⟩⟩
    obtain_dep ⟨hp,eq,e,_,key⟩ := hu
    have qA := (ks e (u 1) key).1
    exact Fin.cases (XA _ hp) (Fin.cases qA (Fin.cases (eq.symm ▸ qA) (fun j => Fin.elim0 j)))
  refine (nr_gate_rule_l ext pair ew ref ωA ff tags a .copy (nr_atom_task_m b)
    (nr_atom_task_closed_l b) (nr_atom_task_delta_l b) ?_).trans ?_
  · intro u hu i
    obtain_dep ⟨hp,eq,e,_,key⟩ := (task u).mp hu
    have q := (ks e (u 1) key).2
    refine Fin.cases (fun r hr => kt _ r hp hr) (Fin.cases q (Fin.cases ?_ (fun j => Fin.elim0 j))) i
    exact fun r hr => q r (eq ▸ hr)
  · constructor
    · intro h e p q ep eq
      let u : Fin 3 → M.Domain := fun j => [p,q,q].get j
      have pX := (space p).mpr ⟨e,ep,trivial⟩
      exact h u ((task u).mpr ⟨pX,rfl,e,ep,eq⟩)
    · intro h u hu
      obtain_dep ⟨_,_,e,ep,eq⟩ := (task u).mp hu
      exact h e (u 0) (u 1) ep eq

end YesMetaZFC.SetTheory.Internal
