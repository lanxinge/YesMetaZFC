import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitFormula

/-! # 直极限的带谓词 Σ₁ 初等性

原子式逐点读取。存在量词用同一后续阶段中的实际见证，带界的全称量词
用同一阶段检查任意反例。定义原子仍按仓库的原公式展开。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {I : kpair_convention_l.Interpretation M}
variable {Q G P Y V d W : M.Domain} {dst : Spred_d I d Y V W}

namespace Dj_lim_read_d

private theorem neg_l {n} {p : Formula 1 n} (a : Dj_lim_read_d (Q := Q) (P := P) dst p) :
    Dj_lim_read_d (Q := Q) (P := P) dst (.neg p) := by
  intro s ρ η rep
  simpa only [Formula.satisfies_neg_iff] using not_congr (a s ρ η rep)

private theorem conj_l {n} {p q : Formula 1 n} (a : Dj_lim_read_d (Q := Q) (P := P) dst p)
    (b : Dj_lim_read_d (Q := Q) (P := P) dst q) : Dj_lim_read_d (Q := Q) (P := P) dst (.conj p q) := by
  intro s ρ η rep
  simpa only [Formula.satisfies_conj_iff] using and_congr (a s ρ η rep) (b s ρ η rep)

private theorem disj_l {n} {p q : Formula 1 n} (a : Dj_lim_read_d (Q := Q) (P := P) dst p)
    (b : Dj_lim_read_d (Q := Q) (P := P) dst q) : Dj_lim_read_d (Q := Q) (P := P) dst (.disj p q) := by
  intro s ρ η rep
  simpa only [Formula.satisfies_disj_iff] using or_congr (a s ρ η rep) (b s ρ η rep)

private theorem imp_l {n} {p q : Formula 1 n} (a : Dj_lim_read_d (Q := Q) (P := P) dst p)
    (b : Dj_lim_read_d (Q := Q) (P := P) dst q) : Dj_lim_read_d (Q := Q) (P := P) dst (.imp p q) := by
  intro s ρ η rep
  simpa only [Formula.satisfies_imp_iff] using imp_congr (a s ρ η rep) (b s ρ η rep)

private theorem iff_l {n} {p q : Formula 1 n} (a : Dj_lim_read_d (Q := Q) (P := P) dst p)
    (b : Dj_lim_read_d (Q := Q) (P := P) dst q) : Dj_lim_read_d (Q := Q) (P := P) dst (.iff p q) := by
  intro s ρ η rep
  simpa only [Formula.satisfies_iff_iff] using iff_congr (a s ρ η rep) (b s ρ η rep)

end Dj_lim_read_d

private theorem dj_lim_mem_l (k : M.Models KP) (h : Dj_lim_access_d I Q G P Y V)
    {n} {x y : Term n} (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    Dj_lim_read_d (Q := Q) (P := P) dst (pr_mem_m x y) := by
  obtain ⟨i, rfl⟩ := rt_term_l x hx
  obtain ⟨j, rfl⟩ := rt_term_l y hy
  intro s ρ η rep
  rw [pr_mem_sat_l I k s.stage, pr_mem_sat_l I k dst]
  exact (h.atoms s _ _ _ _ (rep i) (rep j)).1

private theorem dj_lim_mark_l (k : M.Models KP) (h : Dj_lim_access_d I Q G P Y V)
    {n} {x : Term n} (hx : x.freeSupport = []) :
    Dj_lim_read_d (Q := Q) (P := P) dst (.mem x x) := by
  obtain ⟨i, rfl⟩ := rt_term_l x hx
  intro s ρ η rep
  rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff]
  exact ((spred_read_l I k s.stage (ρ.bound i).val (ρ.bound i).val).1).trans
    ((h.atoms s _ _ _ _ (rep i) (rep i)).2.trans (spred_read_l I k dst (η.bound i).val (η.bound i).val).1.symm)

private theorem dj_pr_base_eq_l {n} (hs : coreSignature.stage CoreAtom.extensionalEq < 1)
    (a : Definitional.TermVector 2 n) :
    pr_base_m (.atom .extensionalEq hs a) =
      .forallE (.iff (pr_mem_m .newest (a 0).weaken) (pr_mem_m .newest (a 1).weaken)) := by
  simp only [pr_base_m, source_core_l, definitions, Definitional.Formula.bind, Definitional.Term.bind,
    Definitional.Term.liftSubstitution, spred_core_l, pr_mem_m]
  rfl

private theorem dj_pr_base_subset_l {n} (hs : coreSignature.stage CoreAtom.subset < 1)
    (a : Definitional.TermVector 2 n) :
    pr_base_m (.atom .subset hs a) = pr_all_m (a 0) (pr_mem_m .newest (a 1).weaken) := by
  simp only [pr_base_m, source_core_l, definitions, Definitional.Formula.bind, Definitional.Term.bind,
    Definitional.Term.liftSubstitution, spred_core_l, pr_all_m, pr_mem_m]
  rfl

def Dj_lim_support_read_d (M : Structure.{u}) {n} (p : Formula 1 n) (A : List (Σ n, Formula 1 n)) : Prop :=
  ∀ {I : kpair_convention_l.Interpretation M} {Q G P Y V d W : M.Domain}
    (_k : M.Models KP) (_h : Dj_lim_access_d I Q G P Y V) (dst : Spred_d I d Y V W),
    (∀ a ∈ A, Dj_lim_transport_d I Q G P a.2) → Dj_lim_read_d (Q := Q) (P := P) dst p

/-- 只记录量词运输需要在旧箭头上检查的有限公式，所列公式自身也只依赖此列。 -/
structure Dj_lim_support_d (M : Structure.{u}) {n} (p : Formula 1 n)
    (A : List (Σ n, Formula 1 n)) : Prop where
  form : ∀ a ∈ A, a.2.FreeClosed ∧ Pr_sigma1_d a.2
  read : Dj_lim_support_read_d M p A
  stable : ∀ a ∈ A, Dj_lim_support_read_d M a.2 A

namespace Dj_lim_support_d

private theorem atom_l {n} {p : Formula 1 n}
    (a : ∀ {I : kpair_convention_l.Interpretation M} {Q G P Y V d W : M.Domain}
      (_k : M.Models KP) (_h : Dj_lim_access_d I Q G P Y V) (dst : Spred_d I d Y V W),
      Dj_lim_read_d (Q := Q) (P := P) dst p) : Dj_lim_support_d M p [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, (fun k h dst _ => a k h dst), fun _ h => (List.not_mem_nil h).elim⟩

private theorem unary_l {n} {p q : Formula 1 n} {A : List (Σ n, Formula 1 n)} (pA : Dj_lim_support_d M p A)
    (f : ∀ {J : kpair_convention_l.Interpretation M} {Q P Y V d W : M.Domain} {dst : Spred_d J d Y V W},
      Dj_lim_read_d (Q := Q) (P := P) dst p → Dj_lim_read_d (Q := Q) (P := P) dst q) : Dj_lim_support_d M q A :=
  ⟨pA.form, (fun k h dst tr => f (pA.read k h dst tr)), pA.stable⟩

private theorem binary_l {n} {p q r : Formula 1 n} {A B : List (Σ n, Formula 1 n)}
    (pA : Dj_lim_support_d M p A) (qB : Dj_lim_support_d M q B)
    (f : ∀ {J : kpair_convention_l.Interpretation M} {Q P Y V d W : M.Domain} {dst : Spred_d J d Y V W},
      Dj_lim_read_d (Q := Q) (P := P) dst p → Dj_lim_read_d (Q := Q) (P := P) dst q →
        Dj_lim_read_d (Q := Q) (P := P) dst r) : Dj_lim_support_d M r (A ++ B) := by
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (pA.form a) (qB.form a), ?_, ?_⟩
  · exact fun k h dst tr => f (pA.read k h dst fun a ha => tr a (List.mem_append_left B ha))
      (qB.read k h dst fun a ha => tr a (List.mem_append_right A ha))
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact fun k h dst tr => pA.stable a ha k h dst fun b hb => tr b (List.mem_append_left B hb)
    · exact fun k h dst tr => qB.stable a ha k h dst fun b hb => tr b (List.mem_append_right A hb)

private theorem quant_l {m n} {p : Formula 1 m} {q : Formula 1 n} {A : List (Σ n, Formula 1 n)}
    (pA : Dj_lim_support_d M p A) (cq : q.FreeClosed) (dq : Pr_sigma1_d q)
    (f : ∀ {J : kpair_convention_l.Interpretation M} {Q G P Y V d W : M.Domain}
      (_h : Dj_lim_access_d J Q G P Y V) (dst : Spred_d J d Y V W),
      Dj_lim_read_d (Q := Q) (P := P) dst p → Dj_lim_transport_d J Q G P q →
        Dj_lim_read_d (Q := Q) (P := P) dst q) : Dj_lim_support_d M q (⟨n, q⟩ :: A) := by
  have read : Dj_lim_support_read_d M q (⟨n, q⟩ :: A) := fun k h dst tr =>
    f h dst (pA.read k h dst fun a ha => tr a (List.mem_cons_of_mem _ ha)) (tr ⟨n, q⟩ (List.mem_cons_self ..))
  refine ⟨fun a ha => ?_, read, fun a ha => ?_⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨cq, dq⟩
    · exact pA.form a ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact read
    · exact fun k h dst tr => pA.stable a ha k h dst fun b hb => tr b (List.mem_cons_of_mem _ hb)

private theorem mem_l {n} {x y : Term n} (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    Dj_lim_support_d M (pr_mem_m x y) [] :=
  atom_l fun k h _ => dj_lim_mem_l k h hx hy

end Dj_lim_support_d

open Dj_lim_support_d in
set_option backward.isDefEq.respectTransparency false in
private theorem dj_lim_pure_support_l {n} {p : Formula 1 n} (dp : p.IsDelta0) :
    (pr_base_m p).FreeClosed → ∃ A, Dj_lim_support_d M (pr_base_m p) A := by
  induction dp with
  | falsum =>
    exact fun _ => ⟨[] , atom_l fun _ _ _ _ _ _ _ => by
      simp only [pr_base_m, source_core_l, spred_core_l, Formula.satisfies_falsum_iff]⟩
  | truth =>
    exact fun _ => ⟨[] , atom_l fun _ _ _ _ _ _ _ => by
      simp only [pr_base_m, source_core_l, spred_core_l, Formula.satisfies_truth_iff]⟩
  | mem x y =>
    intro hc
    simp only [pr_base_m, source_core_l, spred_core_l] at hc ⊢
    change (pr_mem_m x y).FreeClosed at hc
    exact ⟨[] , mem_l hc.1.1 hc.1.2⟩
  | atom r hr a =>
    intro hc
    have hp : Pr_sigma1_d (pr_base_m (.atom r hr a)) := .bounded (.pure (.atom r hr a))
    cases r with
    | extensionalEq =>
      rw [dj_pr_base_eq_l] at hc hp ⊢
      exact ⟨_, ((mem_l (x := .newest) rfl hc.1.1.2).binary_l
        (mem_l (x := .newest) rfl hc.2.1.2) Dj_lim_read_d.iff_l).quant_l hc hp
        (fun h dst dp' tr => dj_lim_forall_l dst h dp' tr)⟩
    | subset =>
      rw [dj_pr_base_subset_l] at hc hp ⊢
      exact ⟨_, ((mem_l (x := .newest) rfl hc.1.1.2).binary_l
        (mem_l (x := .newest) rfl hc.2.1.2) Dj_lim_read_d.imp_l).quant_l hc hp
        (fun h dst dp' tr => dj_lim_forall_l dst h dp' tr)⟩
  | @neg _ p _ ih =>
    intro hc
    simp only [pr_base_m, source_core_l, spred_core_l] at hc ⊢
    change (pr_base_m p).FreeClosed at hc
    exact (ih hc).imp fun _ a => a.unary_l Dj_lim_read_d.neg_l
  | @conj _ p q _ _ ih jh =>
    intro hc
    simp only [pr_base_m, source_core_l, spred_core_l] at hc ⊢
    change (pr_base_m p).FreeClosed ∧ (pr_base_m q).FreeClosed at hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.conj_l⟩
  | @disj _ p q _ _ ih jh =>
    intro hc
    simp only [pr_base_m, source_core_l, spred_core_l] at hc ⊢
    change (pr_base_m p).FreeClosed ∧ (pr_base_m q).FreeClosed at hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.disj_l⟩
  | @imp _ p q _ _ ih jh =>
    intro hc
    simp only [pr_base_m, source_core_l, spred_core_l] at hc ⊢
    change (pr_base_m p).FreeClosed ∧ (pr_base_m q).FreeClosed at hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.imp_l⟩
  | @iff _ p q _ _ ih jh =>
    intro hc
    simp only [pr_base_m, source_core_l, spred_core_l] at hc ⊢
    change (pr_base_m p).FreeClosed ∧ (pr_base_m q).FreeClosed at hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.iff_l⟩
  | @forallMem _ t p dt ih =>
    intro hc
    simp only [pr_base_m, Formula.forallMem, source_core_l, spred_core_l] at hc ⊢
    change (pr_all_m t (pr_base_m p)).FreeClosed at hc
    obtain ⟨A, a⟩ := ih hc.2
    exact ⟨_, ((mem_l (x := .newest) rfl hc.1.1.2).binary_l a Dj_lim_read_d.imp_l).quant_l hc
      (.bounded (.all t (.pure dt))) (fun h dst dp' tr => dj_lim_forall_l dst h dp' tr)⟩
  | @existsMem _ t p dt ih =>
    intro hc
    simp only [pr_base_m, Formula.existsMem, source_core_l, spred_core_l] at hc ⊢
    change (pr_some_m t (pr_base_m p)).FreeClosed at hc
    obtain ⟨A, a⟩ := ih hc.2
    exact ⟨_, ((mem_l (x := .newest) rfl hc.1.1.2).binary_l a Dj_lim_read_d.conj_l).quant_l hc
      (.bounded (.some t (.pure dt))) (fun h dst dp' tr => dj_lim_exists_l dst h dp' tr)⟩

open Dj_lim_support_d in
private theorem dj_lim_delta_support_l {n} {p : Formula 1 n} (dp : Pr_delta_d p) :
    p.FreeClosed → ∃ A, Dj_lim_support_d M p A := by
  induction dp with
  | pure dp => exact dj_lim_pure_support_l dp
  | predicate _ => exact fun hc => ⟨[] , atom_l fun k h _ => dj_lim_mark_l k h hc.1⟩
  | member _ _ => exact fun hc => ⟨[] , mem_l hc.1.1 hc.1.2⟩
  | neg _ ih => exact fun hc => (ih hc).imp fun _ a => a.unary_l Dj_lim_read_d.neg_l
  | conj _ _ ih jh =>
    intro hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.conj_l⟩
  | disj _ _ ih jh =>
    intro hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.disj_l⟩
  | imp _ _ ih jh =>
    intro hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.imp_l⟩
  | iff _ _ ih jh =>
    intro hc
    obtain ⟨A, a⟩ := ih hc.1
    obtain ⟨B, b⟩ := jh hc.2
    exact ⟨A ++ B, a.binary_l b Dj_lim_read_d.iff_l⟩
  | all t dt ih =>
    intro hc
    obtain ⟨A, a⟩ := ih hc.2
    exact ⟨_, ((mem_l (x := .newest) rfl hc.1.1.2).binary_l a Dj_lim_read_d.imp_l).quant_l hc (.bounded (.all t dt))
      (fun h dst dp' tr => dj_lim_forall_l dst h dp' tr)⟩
  | some t dt ih =>
    intro hc
    obtain ⟨A, a⟩ := ih hc.2
    exact ⟨_, ((mem_l (x := .newest) rfl hc.1.1.2).binary_l a Dj_lim_read_d.conj_l).quant_l hc (.bounded (.some t dt))
      (fun h dst dp' tr => dj_lim_exists_l dst h dp' tr)⟩

open Dj_lim_support_d in
theorem dj_lim_sigma_support_l {n} {p : Formula 1 n} (dp : Pr_sigma1_d p) :
    p.FreeClosed → ∃ A, Dj_lim_support_d M p A := by
  induction dp with
  | bounded dp => exact dj_lim_delta_support_l dp
  | existsE dp ih =>
    intro hc
    obtain ⟨A, a⟩ := ih hc
    exact ⟨_, a.quant_l hc (.existsE dp) (fun h dst dr tr => dj_lim_exists_l dst h dr tr)⟩

variable (k : M.Models KP) (h : Dj_lim_access_d I Q G P Y V) (tr : Dj_lim_s1transport_d I Q G P)
include k h tr

theorem dj_lim_sigma_l {n} {p : Formula 1 n} (dp : Pr_sigma1_d p) (cp : p.FreeClosed) :
    Dj_lim_read_d (Q := Q) (P := P) dst p := by
  obtain ⟨A, a⟩ := dj_lim_sigma_support_l (M := M) dp cp
  exact a.read k h dst fun q hq => tr q.2 (a.form q hq).1 (a.form q hq).2

theorem dj_lim_s1map_l (s : Dj_lim_node_m I Q P) : Spred_s1map_d I s.code s.rel d W s.map s.stage.1 dst.1 :=
  ⟨h.inject s, fun _ hc ds ρ η rep => dj_lim_sigma_l (dst := dst) k h tr ds hc s ρ η rep⟩

theorem dj_lim_plain_l {n} {p : Formula 1 n} (s : Dj_lim_node_m I Q P)
    (tx : M.TransitiveSet s.carrier) (ty : M.TransitiveSet Y) (dp : p.IsDelta0) (cp : p.FreeClosed)
    (ρ : s.env_m n) (η : Env (smdl_structure_l I (R := W) dst.1.2.1) n)
    (rep : ∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val s.map) :
    Formula.satisfies (pr_env_l I (hs := s.stage) ρ) p ↔ Formula.satisfies (pr_env_l I (hs := dst) η) p :=
  (pr_base_sat_l I k s.stage tx ρ p dp).symm.trans
    ((dj_lim_sigma_l (dst := dst) k h tr (.bounded (.pure dp)) (pr_base_closed_l p cp) s ρ η rep).trans
      (pr_base_sat_l I k dst ty η p dp))

include dst in
theorem dj_lim_cut_l (s : Dj_lim_node_m I Q P) (tx : M.TransitiveSet s.carrier) (ty : M.TransitiveSet Y)
    {a b x y : M.Domain} (ax : M.PairMember I a x s.map) (by' : M.PairMember I b y s.map) :
    Ra_cut_d s.pred a b ↔ Ra_cut_d V x y := by
  have fn := (h.inject s).1
  let ρ : s.env_m 2 := ⟨Fin.cases ⟨a, fn.input_mem_of_pairMember ax⟩ (fun _ => ⟨b, fn.input_mem_of_pairMember by'⟩),
    fun _ => ⟨a, fn.input_mem_of_pairMember ax⟩⟩
  let η : Env (smdl_structure_l I (R := W) dst.1.2.1) 2 :=
    ⟨Fin.cases ⟨x, fn.output_mem_of_pairMember ax⟩ (fun _ => ⟨y, fn.output_mem_of_pairMember by'⟩),
      fun _ => ⟨x, fn.output_mem_of_pairMember ax⟩⟩
  have t := dj_lim_sigma_l (dst := dst) k h tr (.bounded (.cut (.bound 0) (.bound 1)))
    (pr_cut_closed_l _ _ rfl rfl) s ρ η (Fin.cases ax (fun _ => by'))
  exact (pr_cut_term_sat_l I k s.stage tx ρ (.bound 0) (.bound 1)).symm.trans
    (t.trans (pr_cut_term_sat_l I k dst ty η (.bound 0) (.bound 1)))

end YesMetaZFC.SetTheory.InnerModel
