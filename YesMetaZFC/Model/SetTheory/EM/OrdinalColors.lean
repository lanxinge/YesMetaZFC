import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.CumulativeFinite
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 把全部公式着色放入同一个秩层的子集

在不可达秩层上给任意低秩基集的任务域作小序数编号。把颜色展平成二元关系，
避免要求整个幂集属于该秩层。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω κ c X B u C Q L P T J A F α S N E : M.Domain}

/-- 左坐标是编号，右坐标是递增元组。N 记录每个任务的实际元数。 -/
structure Mc_table_d (k : M.Models KP) (ω κ c X B u α S N E : M.Domain) : Prop where
  length : M.mem α κ
  tuples : ∀ s, M.mem s S ↔ ∃ n, M.mem n ω ∧ Fn0_d n κ s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l k) s n
  arity : Fn0_d α ω N
  low : M.MemberSubset S X ∧ M.MemberSubset N X ∧ M.MemberSubset E X
  read : ∀ a l F r n m p, Sformula_d (kp_pair_l k) ω a l F r → M.mem n ω → M.mem m ω → Fn0_d m B p →
    ∃ i, Rd_entry_d i n N ∧ ∀ s, Fn0_d n κ s →
      (Rd_entry_d i s E ↔ Mc_truth_d (kp_pair_l k) ω c X B u n a p s)

variable (k : M.Models KP) in
private set_predicate Mc_inc_d / mc_inc_m (ω κ s) in M using (kp_pair_l k), k.1 :=
  ⟪∃ n ∈ ω, Fn0_d(n,κ,s) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n)⟫

private set_predicate Mc_row_d / mc_row_m (g F i s) in M :=
  ⟪∃ j D, rd_entry0_sat_l(i,j,g) ∧ rd_entry0_sat_l(j,D,F) ∧ s ∈ D⟫

variable (Z₀ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l Z₀
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Mc_family_d.table_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ)
    (rank : V_d I κ X) (bx : M.mem B X) (fam : Mc_family_d k ω κ c X B u C Q L P T J A F) :
    ∃ α S N E, Mc_table_d k ω κ c X B u α S N E := by
  obtain_dep ⟨δ, dk, _, bd⟩ := ZFC.inaccessible_member_small_l Z₀ hw wk reg strong rank bx
  obtain_dep ⟨μ, mk, inf, ⟨_, dm⟩, _⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wk dk wk
  obtain_dep ⟨_, jm⟩ := fam.bound_l Z hw inf (ZF.exists_compositionInjection Z I bd dm)
  obtain_dep ⟨α, ca, g, bij⟩ := ZFC.cardinal_rep_l I Z₀ J
  have ak := (ca.eq_or_mem_of_cardinalLessOrEqual Z I inf.1 (ZF.exists_compositionInjection Z I bij.1 jm)).elim
    (fun eq => eq.symm ▸ mk) (reg.isCardinal.1.transitive μ mk α)
  obtainₛ N, fn, comp := ⟪A ∘ g⟫ via bij.1.1, (fn0_function_l k fam.arity)
  obtainₛ S, sep := ⟪s ∈ L | Mc_inc_d(ω, κ, s)⟫
  have tuples s : M.mem s S ↔ Mc_inc_d k ω κ s := by
    refine (sep s).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain_dep ⟨n, nw, fs, _⟩ := h
    exact (fam.tuples s).mpr ⟨n, nw, fn0_function_l k fs⟩
  obtainₛ E, rel, read := ⟪i, s ∈ X | Mc_row_d(g, F, i, s)⟫ using I
  have ox {x} (xk : M.mem x κ) := ZF.v_ordinal_mem_l I Z rank xk
  have low {n s} (nw : M.mem n ω) (fs : Fn0_d n κ s) : M.mem s X :=
    (ZF.v_finite_function_l Z hw reg.isLimitOrdinal rank (ox wk) nw
      (fn0_function_l k (fs.mono_target_l (fun _ h => ox h)))).elim fun _ h => h.2.2
  refine ⟨α, S, N, E, ak, tuples, fn0_of_function_l k fn, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s ss
    obtain_dep ⟨_, nw, fs, _⟩ := (tuples s).mp ss
    exact low nw fs
  · intro p pn
    obtain_dep ⟨i, n, pair⟩ := fn.1.1 p pn
    obtain ⟨ia, nw⟩ := (fn0_of_function_l k fn).bound_l (a := i) (b := n) ⟨p, pair, pn⟩
    exact ZF.v_kpair_mem_l Z reg.isLimitOrdinal rank (ox (reg.isCardinal.1.transitive α ak _ ia))
      (ox (reg.isCardinal.1.transitive ω wk _ nw)) pair
  · intro p pe
    obtain_dep ⟨i, s, pair⟩ := rel.1 p pe
    have h := (read i s).mp ⟨p, pair, pe⟩
    exact ZF.v_kpair_mem_l Z reg.isLimitOrdinal rank h.1 h.2.1 pair
  · intro a l G r n m p code nw mw fp
    obtain_dep ⟨j, jj, task, ar⟩ := fam.index_l Z ((fam.codes a).mpr ⟨l, G, r, code⟩) nw
      ((fam.params p).mpr ⟨m, mw, fn0_function_l k fp⟩)
    obtain_dep ⟨i, ia, ij⟩ := bij.2 j jj
    obtain_dep ⟨D, _, jd⟩ := fam.colors.2.1 j jj
    refine ⟨i, (comp i n).mpr ⟨ia, j, ij, ar⟩, fun s fs => (read i s).trans ?_⟩
    apply Iff.trans _ (fam.read_l Z task jd (fn0_function_l k fs))
    constructor
    · rintro ⟨_, _, j', D', ij', jd', sd'⟩
      obtain rfl := bij.1.1.1.2 i j j' ij ij'
      exact (fn0_function_l k fam.colors).1.2 _ _ _ jd' jd ▸ sd'
    · exact fun sd => ⟨ox (reg.isCardinal.1.transitive α ak i ia), low nw fs, j, D, ij, jd, sd⟩

end YesMetaZFC.SetTheory.Internal
