import YesMetaZFC.SetTheory.Topology.NovakBranchLevel
import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 二叉层的内部编号 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Nv_pair_d / nv_pair_m (ω X f L s p) in M using I :=
  ⟪∃ B C D, Formula.satisfies_orderedPairMem_iff(s, B, f) ∧ C ∈ L ∧ D ∈ L ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(C, D) ∧ Nv_child_d(ω, X, B, C) ∧ Nv_child_d(ω, X, B, D) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, C, D)⟫

private set_predicate Nv_label_d / nv_label_m (n z o g t C) in M using I :=
  ⟪∃ s p A B, Formula.satisfies_isRestriction_iff(s, t, n) ∧ Formula.satisfies_orderedPairMem_iff(s, p, g) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, A, B) ∧
    ((Formula.satisfies_orderedPairMem_iff(n, z, t) ∧ Formula.satisfies_extensionalEq_iff_eq(C, A)) ∨
      (Formula.satisfies_orderedPairMem_iff(n, o, t) ∧ Formula.satisfies_extensionalEq_iff_eq(C, B)))⟫

/-- 给每个节点选一对后继，按新坐标的值把两个后继分配给两条延拓。 -/
theorem nv_binary_step_l (Z : M.Models ZFC) {ω κ T X i A D n m S R f z o}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    (mat : Nv_refining_matrix_d I ω κ T) (xi : Sp_inf_d I ω X)
    (ia : M.PairMember I i A T) (sw : M.CardinalLessOrEqual I S ω)
    (nm : M.SuccessorOf m n) (zo : z ≠ o) (letters : ∀ x, M.mem x D ↔ x = z ∨ x = o)
    (sd : M.IsFunctionSpace I S n D) (rd : M.IsFunctionSpace I R m D)
    (ff : M.IsSetInjectionFromTo I f S A) (hits : ∀ s B, M.PairMember I s B f → ¬ Fe_orth_d I ω X B) :
    ∃ j L F, M.mem i j ∧ M.PairMember I j L T ∧ M.IsSetInjectionFromTo I F R L ∧
      (∀ t C, M.PairMember I t C F → ¬ Fe_orth_d I ω X C) ∧
      ∀ s B t C, M.PairMember I s B f → M.PairMember I t C F → M.IsRestrictionOf I s t n →
        Fe_subset_d I ω C B := by
  let h := ZFC.models_zf_l Z
  obtain ⟨j, L, ij, jl, split⟩ := nv_split_level_l I Z hw reg wk mat xi ia sw ff.1 hits
  obtain ⟨Q, qq⟩ := ZF.exists_cartesianProduct h I L L
  let φ : BinarySchema 4 := {code := closedₛ (nv_pair_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push X |>.push f |>.push L
  have sat s p : φ.denote ρ s p ↔ Nv_pair_d I ω X f L s p := readₛ nv_pair_sat_l I h.1 ..
  obtain ⟨g, gg, choice⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := S) (Y := Q) (fun s ss => by
    obtain ⟨B, _, sb⟩ := ff.1.2.2 s ss
    obtain ⟨C, D, cl, dl, ne, c, d⟩ := split s B sb
    obtain ⟨p, pp⟩ := I.total C D
    exact ⟨p, (qq p).mpr ⟨C, cl, D, dl, pp⟩, (sat s p).mpr ⟨B, C, D, sb, cl, dl, ne, c, d, pp⟩⟩)
  let ψ : BinarySchema 4 := {code := closedₛ (nv_label_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => n, fun _ => n⟩ : Env M 1).push z |>.push o |>.push g
  have read t C : ψ.denote η t C ↔ Nv_label_d I n z o g t C := readₛ nv_label_sat_l I h.1 ..
  have restrict (t : M.Domain) (tr : M.mem t R) : ∃ s, M.mem s S ∧ M.IsRestrictionOf I s t n := by
    obtain ⟨s, st⟩ := ZF.exists_restriction h I t n
    exact ⟨s, (sd s).mpr (st.isSetFunctionFromTo ((rd t).mp tr) (fun x hx => (nm x).mpr (Or.inl hx))), st⟩
  have decode {t C} (tc : ψ.denote η t C) : ∃ s B a, M.PairMember I s B f ∧
      M.IsRestrictionOf I s t n ∧ M.PairMember I n a t ∧ M.mem C L ∧ Nv_child_d I ω X B C := by
    obtain ⟨s, p, A', B', st, sp, pp, last⟩ := (read t C).mp tc
    obtain ⟨B, U, V, sb, ul, vl, ne, u, v, uv⟩ := (sat s p).mp (choice s p sp)
    obtain ⟨au, bv⟩ := I.injective pp uv
    rcases last with ⟨tz, e⟩ | ⟨to', e⟩
    · exact ⟨s, B, z, sb, st, tz, (e.trans au).symm ▸ ul, (e.trans au).symm ▸ u⟩
    · exact ⟨s, B, o, sb, st, to', (e.trans bv).symm ▸ vl, (e.trans bv).symm ▸ v⟩
  have total t (tr : M.mem t R) : ∃ C, ψ.denote η t C := by
    obtain ⟨s, ss, st⟩ := restrict t tr
    obtain ⟨p, _, sp⟩ := gg.2.2 s ss
    obtain ⟨_, A', B', _, _, _, _, _, _, pp⟩ := (sat s p).mp (choice s p sp)
    obtain ⟨a, ad, na⟩ := ((rd t).mp tr).2.2 n nm.predecessor_mem
    exact ((letters a).mp ad).elim
      (fun eq => ⟨A', (read t A').mpr ⟨s, p, A', B', st, sp, pp, Or.inl ⟨eq ▸ na, rfl⟩⟩⟩)
      (fun eq => ⟨B', (read t B').mpr ⟨s, p, A', B', st, sp, pp, Or.inr ⟨eq ▸ na, rfl⟩⟩⟩)
  have unique t (tr : M.mem t R) C E (tc : ψ.denote η t C) (te : ψ.denote η t E) : C = E := by
    obtain ⟨s, p, A', B', st, sp, pp, last⟩ := (read t C).mp tc
    obtain ⟨s', p', U, V, st', sp', pp', last'⟩ := (read t E).mp te
    have eq := st.eq h.1 st'
    subst s'
    have eq := gg.1.2 s p p' sp sp'
    subst p'
    obtain ⟨eq, eq'⟩ := I.injective pp pp'
    subst U
    subst V
    rcases last with ⟨tz, eq⟩ | ⟨to', eq⟩ <;> rcases last' with ⟨tz', eq'⟩ | ⟨to'', eq'⟩
    · exact eq.trans eq'.symm
    · exact (zo (((rd t).mp tr).1.2 n z o tz to'')).elim
    · exact (zo (((rd t).mp tr).1.2 n o z to' tz').symm).elim
    · exact eq.trans eq'.symm
  obtain ⟨F, fi, edge⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ η
    (source := R) (target := L) total unique (fun t C _ tc => by
      obtain ⟨_, _, _, _, _, _, cl, _⟩ := decode tc
      exact cl)
  have inj : M.IsSetInjectionFromTo I F R L := ⟨fi, by
      intro t u C tc uc
      obtain ⟨tr, tc⟩ := (edge t C).mp tc
      obtain ⟨ur, uc⟩ := (edge u C).mp uc
      obtain ⟨s, B, a, sb, st, ta, cl, cb⟩ := decode tc
      obtain ⟨s', B', b, sb', su, ub, _, cb'⟩ := decode uc
      have eq := nv_hit_unique_l I h hw (mat.level i A ia).1 (ff.1.output_mem_of_pairMember sb)
        (ff.1.output_mem_of_pairMember sb') cb.1
          (nv_almost_hit_l I h hw ((mat.level j L jl).1.1 C cl) cb'.1)
      subst B'
      have eq := ff.2 s s' B sb sb'
      subst s'
      obtain ⟨r, p, U, V, rt, rp, pp, last⟩ := (read t C).mp tc
      obtain ⟨r', p', U', V', ru, rp', pp', last'⟩ := (read u C).mp uc
      have eq := rt.eq h.1 st
      subst r
      have eq := ru.eq h.1 su
      subst r'
      have eq := gg.1.2 s p p' rp rp'
      subst p'
      obtain ⟨eq, eq'⟩ := I.injective pp pp'
      subst U'
      subst V'
      obtain ⟨_, _, _, _, _, _, ne, _, _, uv⟩ := (sat s p).mp (choice s p rp)
      obtain ⟨eu, ev⟩ := I.injective pp uv
      have diff : U ≠ V := fun eq => ne (eu.symm.trans (eq.trans ev))
      have ab : a = b := by
        rcases last with ⟨tz, e⟩ | ⟨to', e⟩ <;> rcases last' with ⟨uz, e'⟩ | ⟨uo, e'⟩
        · exact (((rd t).mp tr).1.2 n a z ta tz).trans (((rd u).mp ur).1.2 n b z ub uz).symm
        · exact (diff (e.symm.trans e')).elim
        · exact (diff (e'.symm.trans e)).elim
        · exact (((rd t).mp tr).1.2 n a o ta to').trans (((rd u).mp ur).1.2 n b o ub uo).symm
      subst b
      have tf := (rd t).mp tr
      have uf := (rd u).mp ur
      exact tf.1.1.eq_of_pairMember_iff h.1 uf.1.1 (fun k x => by
        have transfer {v w} (vf : M.IsSetFunctionFromTo I v m D)
            (vr : M.IsRestrictionOf I s v n) (wr : M.IsRestrictionOf I s w n)
            (va : M.PairMember I n a v) (wa : M.PairMember I n a w) (vx : M.PairMember I k x v) :
            M.PairMember I k x w := by
          rcases (nm k).mp (vf.input_mem_of_pairMember vx) with kn | ke
          · exact ((wr.2 k x).mp ((vr.2 k x).mpr ⟨kn, vx⟩)).2
          · have eq := h.1.eq_of_same_members k n ke
            subst k
            exact vf.1.2 n a x va vx ▸ wa
        exact ⟨transfer tf st su ta ub, transfer uf su st ub ta⟩)⟩
  refine ⟨j, L, F, ij, jl, inj, fun t C tc => ?_, fun s B t C sb tc st => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, cb⟩ := decode ((edge t C).mp tc).2
    exact cb.2
  · obtain ⟨s', B', _, sb', st', _, _, cb⟩ := decode ((edge t C).mp tc).2
    have eq := st.eq h.1 st'
    subst s'
    exact ff.1.1.2 s B' B sb' sb ▸ cb.1

end YesMetaZFC.SetTheory.Topology
