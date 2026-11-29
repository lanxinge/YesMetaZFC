import YesMetaZFC.Model.Forcing.Applications.Cohen.RowDefinition
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters
import YesMetaZFC.Model.SetTheory.Internal.Quotient

/-! # 标准自然数域上的有限 HOD 参数
把内部有限参数列展开成逐项公式。序数码仍留在对象域，由原 OD 求值公式读取。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}}

private theorem num_members_l (hE : Extensional M) {k : Nat} {d x : M.Domain}
    (hd : Num_d k d) : M.mem x d ↔ ∃ i : Fin k, Num_d i.val x := by
  induction k generalizing d with
  | zero => exact ⟨fun hx => (hd x hx).elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a, ha, hs⟩ := hd
    rw [hs x, ih ha]
    constructor
    · rintro (⟨i, hi⟩ | he)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, (hE.eq_of_same_members x a he).symm ▸ ha⟩
    · rintro ⟨i, hi⟩
      by_cases e : i.val = k
      · exact Or.inr (fun v => (congrArg (M.mem v) (num_unique_l hE (e ▸ hi) ha)).to_iff)
      · exact Or.inl ⟨⟨i.val, by omega⟩, hi⟩

private theorem cr_conj_closed_l {d} (L : List (Formula 1 d))
    (h : ∀ f ∈ L, f.FreeClosed) : (Formula.conjunction L).FreeClosed := by
  induction L with
  | nil => exact trivial
  | cons f L ih =>
    cases L with
    | nil => exact h f (List.mem_cons_self ..)
    | cons g L =>
      exact ⟨h f (List.mem_cons_self ..), ih (fun f hf => h f (List.mem_cons_of_mem _ hf))⟩

private theorem cr_conj_sat_l {d} (ρ : Env M d) (L : List (Formula 1 d)) :
    Formula.satisfies ρ (Formula.conjunction L) ↔ ∀ f ∈ L, Formula.satisfies ρ f := by
  induction L with
  | nil => simp [Formula.conjunction, Formula.satisfies_truth_iff]
  | cons f L ih =>
    cases L with
    | nil => simp [Formula.conjunction]
    | cons g L =>
      change (Formula.satisfies ρ (.conj f (Formula.conjunction (g :: L)))) ↔ _
      simp only [Formula.satisfies_conj_iff, ih, List.forall_mem_cons]

private def cr_seq_m {d k} (v : Fin k → Term d) (A s : Term d) : Formula 1 d :=
  .conj (.existsE (.conj (num_m k .newest) (fn0_m .newest A.weaken s.weaken)))
    (Formula.conjunction (List.ofFn fun i : Fin k =>
      .existsE (.conj (num_m i.val .newest) (entry_m .newest (v i).weaken s.weaken))))

private theorem cr_seq_closed_l {d k} (v : Fin k → Term d) (A s : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hA : A.freeSupport = []) (hs : s.freeSupport = []) :
    (cr_seq_m v A s).FreeClosed := by
  refine ⟨⟨num_closed_l _ _ rfl, fn0_m_freeClosed _ _ _ rfl (by simpa using hA) (by simpa using hs)⟩, ?_⟩
  apply cr_conj_closed_l
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨num_closed_l _ _ rfl, entry_m_freeClosed _ _ _ rfl (by simpa using hv i) (by simpa using hs)⟩

private theorem cr_seq_sat_l (Z : M.Models ZF) {d k} (ρ : Env M d)
    (v : Fin k → Term d) (A s : Term d) :
    Formula.satisfies ρ (cr_seq_m v A s) ↔
      (∃ a, Num_d k a ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (s.eval ρ) a (A.eval ρ)) ∧
      ∀ i, ∃ b, Num_d i.val b ∧ Entry_d M b ((v i).eval ρ) (s.eval ρ) := by
  simp only [cr_seq_m, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff, num_sat_l,
    fn0_sat_l Z.1, Definitional.Term.eval_newest, Definitional.Term.eval_weaken, cr_conj_sat_l]
  constructor
  · rintro ⟨⟨a, na, f⟩, rows⟩
    refine ⟨⟨a, na, fn0_function_l (ZF.modelsKP Z) f⟩, fun i => ?_⟩
    have row := rows _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, num_sat_l, entry_sat_l M Z.1,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using row
  · rintro ⟨⟨a, na, f⟩, rows⟩
    refine ⟨⟨a, na, fn0_of_function_l (ZF.modelsKP Z) f⟩, fun φ hφ => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
    simpa only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, num_sat_l, entry_sat_l M Z.1,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using rows i

def cr_read_s (k : Nat) : BinarySchema (k+2) where
  body := .existsE (.conj (.existsE (.existsE (.conj
    (cr_seq_m (fun i : Fin k => .bound ⟨i.val+7, by omega⟩) (.bound 4) (.bound 1))
    (.conj (kpair_m .newest (.bound 4) (.bound 1)) (ob_eval_m (.bound 6) .newest (.bound 2))))))
    (entry_m (.bound 3) (.bound 1) .newest))
  freeClosed := by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨⟨cr_seq_closed_l _ _ _ (fun _ => rfl) rfl rfl,
      kpair_m_freeClosed _ _ _ rfl rfl rfl, ob_eval_m_freeClosed _ _ _ rfl rfl rfl⟩,
      entry_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem cr_read_sat_l (Z : M.Models ZF) {k}
    (v : Fin k → M.Domain) (q ξ A x : M.Domain) :
    (cr_read_s k).denote ((⟨v, fun _ => A⟩ : Env M k).push q |>.push ξ) A x ↔
      ∃ f s p, ((∃ a, Num_d k a ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s a A) ∧
        (∀ i, ∃ b, Num_d i.val b ∧ Entry_d M b (v i) s)) ∧
        KPair_d M p A s ∧ Ob_eval_d (kp_pair_l (ZF.modelsKP Z)) q p f ∧ Entry_d M ξ x f := by
  simp only [cr_read_s, BinarySchema.denote, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    cr_seq_sat_l Z, kpair_sat_l M Z.1, ob_eval_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1, entry_sat_l M Z.1]
  simp only [Definitional.Term.eval, Env.push, fin_cases]
  exact exists_congr fun f => ⟨fun ⟨⟨s, p, h⟩, e⟩ => ⟨s, p, h.1, h.2.1, h.2.2, e⟩,
    fun ⟨s, p, h, k, g, e⟩ => ⟨⟨s, p, h, k, g⟩, e⟩⟩

/-- 标准自然数域中，从圆括号相对 OD 函数读出的唯一值只使用两项序数与有限个集合参数。 -/
theorem cr_op_read_l (Z : M.Models ZF) {ω A f : M.Domain}
    (hω : M.IsOmega ω) (standard : ∀ a, M.mem a ω → ∃ k, Num_d k a)
    (hf : Op_d A f) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) f) :
    ∃ k, ∃ v : Fin k → M.Domain, ∃ q, M.IsOrdinal q ∧ (∀ i, M.mem (v i) A) ∧
      ∀ ξ x, Entry_d M ξ x f → ∀ y, (cr_read_s k).denote ((⟨v, fun _ => A⟩ : Env M k).push q |>.push ξ) A y ↔ y = x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨a, s, p, aω, fs, ps, ob⟩ := (op_statement_l Z hω).mp hf
  obtain ⟨k, ka⟩ := standard a aω
  obtain ⟨q, hq⟩ := (ob_code_l I Z).mp ob
  have oq : M.IsOrdinal q := hq.elim fun _ h => od_eval_ordinal_l I Z h.1
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun i : Fin k => show ∃ x, M.mem x A ∧ ∃ b,
      Num_d i.val b ∧ Entry_d M b x s from by
    obtain ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain ⟨x, xA, bx⟩ := fs.2.2 b (num_lt_l Z.1 nb ka i.isLt)
    exact ⟨x, xA, b, nb, bx⟩)
  refine ⟨k, v, q, oq, fun i => (hv i).1, fun ξ x fx y => (cr_read_sat_l Z v q ξ A y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, t, d, ⟨⟨a', ka', ft⟩, rows⟩, pd, og, gy⟩
    have eq := num_unique_l Z.1 ka' ka
    subst a'
    have graph {T} (hT : M.IsSetFunctionFromTo I T a A)
        (hrows : ∀ i, ∃ b, Num_d i.val b ∧ Entry_d M b (v i) T) (b y : M.Domain) :
        Entry_d M b y T ↔ ∃ i, Num_d i.val b ∧ v i = y := by
      constructor
      · intro by'
        obtain ⟨i, bi⟩ := (num_members_l Z.1 ka).mp (hT.input_mem_of_pairMember by')
        obtain ⟨c, ci, cv⟩ := hrows i
        exact ⟨i, bi, hT.1.2 b (v i) y ((num_unique_l Z.1 ci bi) ▸ cv) by'⟩
      · rintro ⟨i, bi, rfl⟩
        obtain ⟨c, ci, cv⟩ := hrows i
        exact (num_unique_l Z.1 ci bi) ▸ cv
    have ts := entry_ext_l M Z.1 ft.1.1 fs.1.1
      (fun b y => (graph ft rows b y).trans (graph fs (fun i => (hv i).2) b y).symm)
    subst t
    have eq := kpair_unique_l M Z.1 pd ps
    subst d
    exact fn.2 ξ y x ((ob_eval_unique_l I Z og hq) ▸ gy) fx
  · rintro rfl
    exact ⟨f, s, p, ⟨⟨a, ka, fs⟩, fun i => (hv i).2⟩, ps, hq, fx⟩

end YesMetaZFC.Model.Forcing.Internal
