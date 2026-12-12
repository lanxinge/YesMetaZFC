import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 层内函数图的逐点赋值

对有限多个代表函数依次读取同一坐标。所有取值量词都界在同一个层内
传递集合，因此逐点真值可以用原层的有界分离收集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private def dj_shift_l {d : Nat} (t : Term d) : (n : Nat) → Term (d+n)
  | 0 => t
  | n+1 => (dj_shift_l t n).weaken

private def dj_push_l {d : Nat} (ρ : Env M d) : {n : Nat} → (Fin n → M.Domain) → Env M (d+n)
  | 0, _ => ρ
  | n+1, e => (dj_push_l ρ (fun i : Fin n => e i.succ)).push (e 0)

@[simp] private theorem dj_shift_eval_l {d n} (ρ : Env M d) (e : Fin n → M.Domain) (t : Term d) :
    (dj_shift_l t n).eval (dj_push_l ρ e) = t.eval ρ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Definitional.Term.eval_weaken ..).trans (ih _)

@[simp] private theorem dj_shift_closed_l {d} (t : Term d) (n : Nat) :
    (dj_shift_l t n).freeSupport = t.freeSupport := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Definitional.Term.freeSupport_weaken _).trans ih

private def dj_slot_l {d n} (i : Fin n) : Fin (d+n) := ⟨i.val, by omega⟩

@[simp] private theorem dj_slot_eval_l {d n} (ρ : Env M d) (e : Fin n → M.Domain) (i : Fin n) :
    (dj_push_l ρ e).bound (dj_slot_l i) = e i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have eq : dj_slot_l (d := d) j.succ = (dj_slot_l (d := d) j).succ := Fin.ext rfl
      rw [eq]
      exact ih (fun j => e j.succ) j

private noncomputable def dj_enumerate_m {d : Nat} (B i : Term d) :
    (n : Nat) → (Fin n → Term d) → Formula 1 (d+n) → Formula 1 d
  | 0, _, p => p
  | n+1, f, p => dj_enumerate_m B i n (fun j => f j.succ)
      (Formula.existsMem (dj_shift_l B n)
        (.conj (rd_entry0_m (dj_shift_l i (n+1)) .newest (dj_shift_l (f 0) (n+1))) p))

private theorem dj_enumerate_delta_l {d n} (B i : Term d) (f : Fin n → Term d) (p : Formula 1 (d+n))
    (hp : p.IsDelta0) : (dj_enumerate_m B i n f p).IsDelta0 := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih (fun j => f j.succ) _ (.existsMem _ (.conj (rd_entry0_delta_l ..) hp))

private theorem dj_enumerate_closed_l {d n} (B i : Term d) (f : Fin n → Term d) (p : Formula 1 (d+n))
    (hB : B.freeSupport = []) (hi : i.freeSupport = []) (hf : ∀ j, (f j).freeSupport = [])
    (hp : p.FreeClosed) : (dj_enumerate_m B i n f p).FreeClosed := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    apply ih (fun j => f j.succ) _ (fun j => hf j.succ)
    exact ⟨⟨rfl, (Definitional.Term.freeSupport_weaken _).trans ((dj_shift_closed_l B n).trans hB)⟩,
      rd_entry0_m_freeClosed _ _ _ ((dj_shift_closed_l i (n+1)).trans hi) rfl
        ((dj_shift_closed_l (f 0) (n+1)).trans (hf 0)), hp⟩

private theorem dj_enumerate_sat_l (k : M.Models KP) {d n} (ρ : Env M d)
    (B i : Term d) (f : Fin n → Term d) (p : Formula 1 (d+n)) :
    Formula.satisfies ρ (dj_enumerate_m B i n f p) ↔
      ∃ e : Fin n → M.Domain, (∀ j, M.mem (e j) (B.eval ρ) ∧ Rd_entry_d (i.eval ρ) (e j) ((f j).eval ρ)) ∧
        Formula.satisfies (dj_push_l ρ e) p := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨Fin.elim0, fun j => j.elim0, h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ n ih =>
    rw [dj_enumerate_m, ih]
    constructor
    · rintro ⟨e, he, hr⟩
      simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l k.1,
        dj_shift_eval_l, Definitional.Term.eval_newest, dj_shift_l, Definitional.Term.eval_weaken] at hr
      obtain_dep ⟨v, hv, hval, sat⟩ := hr
      let g : Fin (n+1) → M.Domain := Fin.cases v e
      refine ⟨g, ?_, ?_⟩
      · intro j
        induction j using Fin.cases with
        | zero => simpa only [g, Fin.cases_zero] using And.intro hv hval
        | succ j => simpa only [g, Fin.cases_succ] using he j
      · change Formula.satisfies ((dj_push_l ρ (fun j : Fin n => g j.succ)).push (g 0)) p
        simpa only [g, Fin.cases_succ, Fin.cases_zero] using sat
    · rintro ⟨e, he, h⟩
      refine ⟨fun j => e j.succ, fun j => he j.succ, ?_⟩
      simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l k.1,
        dj_shift_eval_l, Definitional.Term.eval_newest, dj_shift_l, Definitional.Term.eval_weaken]
      exact ⟨e 0, (he 0).1, (he 0).2, h⟩

def Dj_point_d {n : Nat} (f : Fin n → M.Domain) (φ : Formula 1 n) (i : M.Domain) : Prop :=
  ∃ e : Fin n → M.Domain, (∀ j, Rd_entry_d i (e j) (f j)) ∧ Formula.satisfies ⟨e, fun _ => i⟩ φ

theorem dj_coord_enclosure_l (Z : M.Models ZF) {A a X D : M.Domain} (oa : M.IsOrdinal a)
    (h : Ja_value_d A a X) (hD : M.mem D X) {n} (f : Fin n → M.Domain) (hf : ∀ j, M.mem (f j) X) :
    ∃ B, M.mem B X ∧ M.TransitiveSet B ∧ M.mem D B ∧ (∀ j, M.mem (f j) B) ∧
      ∀ i v j, Rd_entry_d i v (f j) → M.mem v B := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨C, hC, tc, hDC⟩ := ja_transitive_enclosure_l Z h hD
  obtain_dep ⟨B, hB, tb, sub, put⟩ := rd_finite_enclosed_l k (ja_value_closed_l (ZF.models_kpi_l Z) oa h).1
    hC tc (List.ofFn f) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ja_transitive_enclosure_l Z h (hf i))
  have hfB j := put _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact ⟨B,hB,tb,sub D hDC,hfB,fun _ _ j h => (rd_entry_transitive_l tb (hfB j) h).2⟩

/-- 同一个有界矩阵在每个共同值域界内读取全部逐点赋值。 -/
theorem dj_point_schema_l (k : M.Models KP) {n}
    (φ : Formula 1 n) (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    ∃ ψ : Delta0UnarySchema (n+1), ∀ (ρ : Env M (n+1)) i,
      (∀ (j : Fin n) v, Rd_entry_d i v (ρ.bound j.succ) → M.mem v (ρ.bound 0)) →
      (ψ.toUnarySchema.denote ρ i ↔ Dj_point_d (fun j => ρ.bound j.succ) φ i) := by
  let ψ : Formula 1 (n+1+1) := dj_enumerate_m (.bound 1) .newest n
    (fun j => .bound j.succ.succ) (φ.rename (dj_slot_l (d := n+1+1)))
  have closed : ψ.FreeClosed := dj_enumerate_closed_l _ _ _ _ rfl rfl (fun _ => rfl)
    ((Definitional.Formula.freeClosed_rename _ _).mpr hc)
  let schema : Delta0UnarySchema (n+1) := {
    code := Definitional.ClosedFormula.of_open ψ closed
    delta0 := (dj_enumerate_delta_l _ _ _ _ (hd.rename_l _)).of_open_l closed }
  refine ⟨schema,fun ρ i val => ?_⟩
  simp only [schema_read, schema, ψ, dj_enumerate_sat_l k]
  refine exists_congr fun e => ?_
  have eval : Formula.satisfies (dj_push_l (ρ.push i) e) (φ.rename (dj_slot_l (d := n+1+1))) ↔
      Formula.satisfies (⟨e, fun _ => i⟩ : Env M n) φ := by
    rw [Formula.satisfies_rename]
    exact Formula.closed_env_l _ hc (funext (dj_slot_eval_l (ρ.push i) e))
  exact and_congr ⟨fun h j => (h j).2, fun h j => ⟨val j (e j) (h j),h j⟩⟩ eval

/-- 逐点真值的逆像是源层的实际子集。 -/
theorem dj_trace_l (Z : M.Models ZF) {A a X D : M.Domain} (oa : M.IsOrdinal a)
    (hX : Ja_value_d A a X) (hD : M.mem D X) {n} (f : Fin n → M.Domain) (hf : ∀ j, M.mem (f j) X)
    (φ : Formula 1 n) (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    ∃ T, M.mem T X ∧ ∀ i, M.mem i T ↔ M.mem i D ∧ Dj_point_d f φ i := by
  obtain_dep ⟨B,hB,_,_,_,val⟩ := dj_coord_enclosure_l Z oa hX hD f hf
  let ρ : Env M (n+1) := ⟨Fin.cases B f,fun _ => D⟩
  obtain_dep ⟨schema,read⟩ := dj_point_schema_l (ZF.modelsKP Z) φ hd hc
  obtain_dep ⟨T, hT, ht⟩ := ja_separation_l Z oa hX hD schema ρ (Fin.cases hB hf)
  exact ⟨T,hT,fun i => (ht i).trans (and_congr_right fun _ => read ρ i (fun j v => val i v j))⟩

/-- 在原层统一选择有界存在式的见证，所得函数图在整个原指标集上有定义。 -/
theorem dj_choose_witness_l (Z : M.Models ZF) {A a X D S : M.Domain} (oa : M.IsOrdinal a)
    (hX : Ja_value_d A a X) (hD : M.mem D X) (hS : M.mem S X) (sub : M.MemberSubset S D)
    {n} (f : Fin n → M.Domain) (hf : ∀ j, M.mem (f j) X) (t : Term n) (ht : t.freeSupport = [])
    (φ : Formula 1 (n+1)) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (point : ∀ i, M.mem i S → Dj_point_d f (Formula.existsMem t φ) i) :
    ∃ g, M.mem g X ∧ Fn0_d D X g ∧ ∀ i, M.mem i S →
      Dj_point_d (Fin.cases g f) (.conj (.mem .newest t.weaken) φ) i := by
  let k := ZF.modelsKP Z
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) hX
  obtain_dep ⟨B, hB, tb, hDB, _, val⟩ := dj_coord_enclosure_l Z oa hX hD f hf
  let ρ : Env M (n+3) := ⟨Fin.cases S (Fin.cases D (Fin.cases B f)), fun _ => D⟩
  let θ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
  have θd : θ.IsDelta0 := .conj (.mem ..) hd
  have θc : θ.FreeClosed := ⟨⟨rfl, (Definitional.Term.freeSupport_weaken _).trans ht⟩, hc⟩
  let σ : Fin (n+1) → Term (n+3+2+n) :=
    Fin.cases (dj_shift_l (.bound 1) n) (fun j => .bound (dj_slot_l j))
  have σc : ∀ j, (σ j).freeSupport = [] :=
    Fin.cases ((dj_shift_closed_l _ n).trans rfl) (fun _ => rfl)
  let eval := dj_enumerate_m (.bound 4) .newest n (fun j => .bound j.succ.succ.succ.succ.succ) (θ.bind σ)
  have evClosed : eval.FreeClosed := dj_enumerate_closed_l _ _ _ _ rfl rfl (fun _ => rfl)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed σ σc θ).mpr θc)
  have evDelta : eval.IsDelta0 := dj_enumerate_delta_l _ _ _ _ (θd.bind_l σ)
  let ψ : Delta0BinarySchema (n+3) := {
    code := closedₛ[by exact ⟨⟨⟨rfl, rfl⟩, evClosed⟩, ⟨⟨rfl, rfl⟩, (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩⟩⟩] .disj
      (.conj (.mem .newest (.bound 2)) eval)
      (.conj (.neg (.mem .newest (.bound 2))) (Formula.extensionalEq (.bound 1) (.bound 3)))
    delta0 := deltaₛ .disj (.conj (.mem ..) evDelta) (.conj (.neg (.mem ..)) (.atom ..)) }
  have sat v i : ψ.toBinarySchema.denote ρ v i ↔
      (M.mem i S ∧ ∃ e : Fin n → M.Domain, (∀ j, Rd_entry_d i (e j) (f j)) ∧
        Formula.satisfies ((⟨e, fun _ => i⟩ : Env M n).push v) θ) ∨ (¬ M.mem i S ∧ v = D) := by
    simp only [schema_read, ψ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq k.1, eval, dj_enumerate_sat_l k]
    apply or_congr_left
    refine and_congr_right fun _ => exists_congr fun e => ?_
    let ξ := dj_push_l ((ρ.push v).push i) e
    have same : (Definitional.Env.substitute ξ σ).bound = ((⟨e, fun _ => i⟩ : Env M n).push v).bound := by
      apply funext
      intro j
      induction j using Fin.cases with
      | zero =>
        change (σ 0).eval ξ = v
        simp only [σ, Fin.cases_zero, ξ, dj_shift_eval_l, Term.eval_bound_one_push, Term.eval_bound_zero_push]
      | succ j =>
        change (σ j.succ).eval ξ = e j
        simp only [σ, Fin.cases_succ, ξ, Term.eval_bound, dj_slot_eval_l]
    have ev : Formula.satisfies ξ (θ.bind σ) ↔ Formula.satisfies ((⟨e, fun _ => i⟩ : Env M n).push v) θ :=
      (Formula.satisfies_bind ξ σ θ).trans (Formula.closed_env_l θ θc same)
    exact and_congr ⟨fun h j => (h j).2, fun h j => ⟨val i (e j) j (h j), h j⟩⟩ ev
  have total i (_ : M.mem i D) : ∃ v, M.mem v B ∧ ψ.toBinarySchema.denote ρ v i := by
    classical
    by_cases hi : M.mem i S
    · obtain_dep ⟨e, he, hp⟩ := point i hi
      obtain_dep ⟨v, hv, hs⟩ := (Formula.satisfies_existsMem_iff ..).mp hp
      have hb : M.mem (t.eval (⟨e, fun _ => i⟩ : Env M n)) B := by
        cases t with
        | bound j => balance [val, he]
        | free j => cases ht
      have guard : Formula.satisfies ((⟨e, fun _ => i⟩ : Env M n).push v) (.mem .newest t.weaken) := by
        simpa only [Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using hv
      exact ⟨v, tb _ hb v hv, (sat v i).mpr (Or.inl ⟨hi, e, he, (Formula.satisfies_conj_iff ..).mpr ⟨guard, hs⟩⟩)⟩
    · exact ⟨D, hDB, (sat D i).mpr (Or.inr ⟨hi, rfl⟩)⟩
  obtain_dep ⟨g, hg, hn, read⟩ := ja_uniform_l Z oa hX hD hB ψ ρ
    (Fin.cases hS (Fin.cases hD (Fin.cases hB hf))) total
  refine ⟨g, hg, hn.mono_target_l (fun v hv => tx B hB v hv), fun i hi => ?_⟩
  obtain_dep ⟨v, _, hiv⟩ := hn.2.1 i (sub i hi)
  rcases (sat v i).mp (read i v hiv) with ⟨_, e, he, hs⟩ | ⟨hn, _⟩
  · let q : Fin (n+1) → M.Domain := Fin.cases v e
    refine ⟨q, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero => simpa only [q, Fin.cases_zero] using hiv
      | succ j => simpa only [q, Fin.cases_succ] using he j
    · exact (Formula.closed_env_l θ θc (funext (Fin.cases rfl (fun _ => rfl)))).mp hs
  · exact (hn hi).elim

end YesMetaZFC.SetTheory.InnerModel
