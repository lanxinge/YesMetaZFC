import YesMetaZFC.Model.Forcing.Applications.Cohen.RowNames
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.SetTheory.InnerModel.OD.Graph
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

section _merged_0_RowDefinition
/-! # 有限行参数下的唯一可定义性
保留有限参数行，交换被定义的行和一条新行。原条件及其像的共同加强让两个唯一值在同一泛型下相遇。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "ZZ" => ZFC.models_zf_l Z
local_alias "I" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP ZZ))
variable {ω X Y o l B R A : M.Domain}

/-- 任一只使用地参数、整个行族及有限条行的唯一值，若为 Cohen 行，就必在参数行中。 -/
theorem cr_unique_row_l (O : Cond_order_d M B R B)
    (hω : M.IsOmega ω) (ho : ∀ a, ¬ M.mem a o) (ol : o ≠ l)
    (hX : M.IsCartesianProduct I X ω ω) (hY : Pair_d M Y o l)
    (hB : ∀ p, M.mem p B ↔ Fn_d I ω X Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nA : Name_d M B A)
    (hA : ∀ t p, Entry_d M t p A ↔ p = o ∧ ∃ i, M.mem i ω ∧ Cr_name_d M B o ω l i t)
    {n} (φ : BinarySchema n) (ρ : Env M n) (L : List M.Domain)
    (params : ∀ k, (∃ a, Check_d M o a (ρ.bound k)) ∨
      ∃ i ∈ L, Cr_name_d M B o ω l i (ρ.bound k))
    {i s p : M.Domain} (hi : M.mem i ω) (hs : Cr_name_d M B o ω l i s) (hp : M.mem p B)
    (h : Forces_d M B R B (od_unique_s φ).code.erase ((ρ.push A).push s) p) : i ∈ L := by
  classical
  apply Classical.byContradiction
  intro ni
  obtain_dep ⟨j, hj, nj, fresh⟩ := cs_fresh_l Z hω ((hB p).mp hp).2 (i :: L)
  have ij : i ≠ j := fun eq => nj (eq ▸ List.mem_cons_self)
  obtain_dep ⟨F, hF, hf⟩ := cohen_row_swap_l ZZ hX hB hR hi hj
  have hoB := (hB o).mpr (ZF.fn_empty_l I ZZ hω ho)
  have oo := (hf o o).mpr ⟨hoB, cs_empty_l ho⟩
  have move p q h := ((hf p q).mp h).2
  obtain_dep ⟨q, pq⟩ := hF.total p hp
  have hq := (hF.domain p q pq).2
  obtain_dep ⟨r, hr, rp, rq⟩ := cs_common_l ZZ hω hB hR hp hq (move p q pq) fresh
  have nz {p} (hp : M.mem p B) : p ≠ B :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP ZZ) B (eq ▸ hp)
  obtain_dep ⟨V, hV, vr⟩ := internal_generic_l O enum onto hr (nz hr)
  have vo := hV.upward r o vr hoB ((hR r o).mpr ⟨hr, hoB, fun x hx => (ho x hx).elim⟩)
  obtain_dep ⟨t, ht⟩ := cr_name_exists_l (ω := ω) (l := l) ZZ hoB j
  have name k : Name_d M B (ρ.bound k) := by
    rcases params k with ⟨a, ha⟩ | ⟨a, _, ha⟩
    · exact check_name_l M (check_range_l M ZZ) hoB ha
    · exact ha.1
  have fix k : Nmap_d M F (ρ.bound k) (ρ.bound k) := by
    rcases params k with ⟨a, ha⟩ | ⟨a, ha, ha'⟩
    · exact aut_check_fixed_l ZZ hF oo ha
    · have ai : a ≠ i := fun e => ni (e ▸ ha)
      have aj : a ≠ j := fun e => nj (List.mem_cons_of_mem i (e ▸ ha))
      exact cr_name_swap_l ZZ hF move oo (Or.inr (Or.inr ⟨ai, aj, rfl⟩)) ha' ha'
  have aA := cr_family_swap_l ZZ hF move oo hi hj nA hA
  have st := cr_name_swap_l ZZ hF move oo (Or.inl ⟨rfl, rfl⟩) hs ht
  let ψ := od_unique_s φ
  have hmap : ∀ k, Nmap_d M F (((ρ.push A).push s).bound k) (((ρ.push A).push t).bound k) :=
    fin_cases st (fin_cases aA fix)
  have hnames : ∀ k, Name_d M B (((ρ.push A).push s).bound k) := fin_cases hs.1 (fin_cases nA name)
  have hq' := (aut_forces_closed_l ZZ hF ψ.code.erase ψ.code.closed _ _ hnames hmap pq).mp h
  let E := extension_l M ZZ B R B V
  obtain_dep ⟨u, hu⟩ := name_value_l (R := R) (z := B) (U := V) nA
  obtain_dep ⟨x, hx⟩ := name_value_l (R := R) (z := B) (U := V) hs.1
  obtain_dep ⟨y, hy⟩ := name_value_l (R := R) (z := B) (U := V) ht.1
  obtain_dep ⟨v, hv⟩ := Classical.axiomOfChoice (fun k => name_value_l (R := R) (z := B) (U := V) (name k))
  let η : Env E n := ⟨v, fun _ => x⟩
  have sat_x : ψ.denote η u x :=
    (BinarySchema.denote_iff ψ η u x).mpr ((forcing_closed_truth_l ZZ O hV ψ.code.erase ψ.code.closed ((ρ.push A).push s)
      ((η.push u).push x) (fin_cases hx (fin_cases hu hv))).mp
        ⟨p, hV.upward r p vr hp rp, h⟩)
  have sat_y : ψ.denote η u y :=
    (BinarySchema.denote_iff ψ η u y).mpr ((forcing_closed_truth_l ZZ O hV ψ.code.erase ψ.code.closed ((ρ.push A).push t)
      ((η.push u).push y) (fin_cases hy (fin_cases hu hv))).mp
        ⟨q, hV.upward r q vr hq rq, hq'⟩)
  have ext := (preserves_zf_l O ZZ hV).1
  have eq := ((od_unique_sat_l ext φ η u x).mp sat_x).2 y ((od_unique_sat_l ext φ η u y).mp sat_y).1
  exact cr_name_ne_l Z O hV hω vo hX hY ol hB hR hi hj ij hs ht hx hy eq.symm

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_RowDefinition

section _merged_1_FiniteParameters
/-! # 标准自然数域上的有限 HOD 参数
把内部有限参数列展开成逐项公式。序数码仍留在对象域，由原 OD 求值公式读取。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}}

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

private noncomputable def cr_seq_m {d k} (v : Fin k → Term d) (A s : Term d) : Formula 1 d :=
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

noncomputable def cr_read_s (k : Nat) : BinarySchema (k+2) where
  code := closedₛ[by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨⟨cr_seq_closed_l _ _ _ (fun _ => rfl) rfl rfl,
      kpair_m_freeClosed _ _ _ rfl rfl rfl, ob_eval_m_freeClosed _ _ _ rfl rfl rfl⟩,
      entry_m_freeClosed _ _ _ rfl rfl rfl⟩] .existsE (.conj (.existsE (.existsE (.conj
    (cr_seq_m (fun i : Fin k => .bound ⟨i.val+7, by omega⟩) (.bound 4) (.bound 1))
    (.conj (kpair_m .newest (.bound 4) (.bound 1)) (ob_eval_m (.bound 6) .newest (.bound 2))))))
    (entry_m (.bound 3) (.bound 1) .newest))

private theorem cr_read_sat_l (Z : M.Models ZF) {k}
    (v : Fin k → M.Domain) (q ξ A x : M.Domain) :
    (cr_read_s k).denote ((⟨v, fun _ => A⟩ : Env M k).push q |>.push ξ) A x ↔
      ∃ f s p, ((∃ a, Num_d k a ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s a A) ∧
        (∀ i, ∃ b, Num_d i.val b ∧ Entry_d M b (v i) s)) ∧
        KPair_d M p A s ∧ Ob_eval_d (kp_pair_l (ZF.modelsKP Z)) q p f ∧ Entry_d M ξ x f := by
  simp only [cr_read_s, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    cr_seq_sat_l Z, kpair_sat_l M Z.1, ob_eval_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1, entry_sat_l M Z.1]
  simp only [Definitional.Term.eval, Env.push, fin_cases]
  exact exists_congr fun f => ⟨fun ⟨⟨s, p, h⟩, e⟩ => ⟨s, p, h.1, h.2.1, h.2.2, e⟩,
    fun ⟨s, p, h, k, g, e⟩ => ⟨⟨s, p, h, k, g⟩, e⟩⟩

/-- 标准自然数域中，从圆括号相对 OD 函数读出的唯一值只使用两项序数与有限个集合参数。 -/
theorem cr_op_read_l (Z : M.Models ZF) {ω A f : M.Domain}
    (hω : M.IsOmega ω) (standard : Omega_std_d ω)
    (hf : Op_d A f) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) f) :
    ∃ k, ∃ v : Fin k → M.Domain, ∃ q, M.IsOrdinal q ∧ (∀ i, M.mem (v i) A) ∧
      ∀ ξ x, Entry_d M ξ x f → ∀ y, (cr_read_s k).denote ((⟨v, fun _ => A⟩ : Env M k).push q |>.push ξ) A y ↔ y = x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨a, s, p, aω, fs, ps, ob⟩ := (op_statement_l Z hω).mp hf
  obtain_dep ⟨k, ka⟩ := standard a aω
  obtain_dep ⟨q, hq⟩ := (ob_code_l I Z).mp ob
  have oq : M.IsOrdinal q := hq.elim fun _ h => od_eval_ordinal_l I Z h.1
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun i : Fin k => show ∃ x, M.mem x A ∧ ∃ b,
      Num_d i.val b ∧ Entry_d M b x s from by
    obtain_dep ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨x, xA, bx⟩ := fs.2.2 b (num_lt_l Z.1 nb ka i.isLt)
    exact ⟨x, xA, b, nb, bx⟩)
  refine_pack ⟨k, v, q, oq, fun i => (hv i).1, fun ξ x fx y => (cr_read_sat_l Z v q ξ A y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, t, d, ⟨⟨a', ka', ft⟩, rows⟩, pd, og, gy⟩
    have eq := num_unique_l Z.1 ka' ka
    subst a'
    have graph {T} (hT : M.IsSetFunctionFromTo I T a A)
        (hrows : ∀ i, ∃ b, Num_d i.val b ∧ Entry_d M b (v i) T) (b y : M.Domain) :
        Entry_d M b y T ↔ ∃ i, Num_d i.val b ∧ v i = y := by
      constructor
      · intro by'
        obtain ⟨i, bi⟩ := (num_members_l Z.1 ka).mp (hT.input_mem_of_pairMember by')
        obtain_dep ⟨c, ci, cv⟩ := hrows i
        exact ⟨i, bi, hT.1.2 b (v i) y ((num_unique_l Z.1 ci bi) ▸ cv) by'⟩
      · rintro ⟨i, bi, rfl⟩
        obtain_dep ⟨c, ci, cv⟩ := hrows i
        exact (num_unique_l Z.1 ci bi) ▸ cv
    have ts := entry_ext_l M Z.1 ft.1.1 fs.1.1
      (fun b y => (graph ft rows b y).trans (graph fs (fun i => (hv i).2) b y).symm)
    subst t
    have eq := kpair_unique_l M Z.1 pd ps
    subst d
    exact fn.2 ξ y x ((ob_eval_unique_l I Z og hq) ▸ gy) fx
  · rintro rfl
    exact_pack ⟨f, s, p, ⟨⟨a, ka, fs⟩, fun i => (hv i).2⟩, ps, hq, fx⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_FiniteParameters
