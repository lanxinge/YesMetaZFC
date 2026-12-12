import YesMetaZFC.SetTheory.Topology.NovakMatching
import YesMetaZFC.SetTheory.Combinatorics.BinaryAlmostDisjoint
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 从细化矩阵取 π-基及其两两正交的子片 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Nv_match_row_d / nv_match_row_m (ω P T i f) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i, A, T) ∧ Nv_match_d(ω, P, A, f)⟫

private set_predicate Nv_assigned_d / nv_assigned_m (F p i X B) in M using I :=
  ⟪OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, X) ∧
    ∃ f, Formula.satisfies_orderedPairMem_iff(i, f, F) ∧ Formula.satisfies_orderedPairMem_iff(X, B, f)⟫

private set_predicate Nv_assigned_exists_d / nv_assigned_exists_m (F p) in M using I :=
  ⟪∃ i X B, Nv_assigned_d(F, p, i, X, B)⟫

private set_predicate Nv_piece_row_d / nv_piece_row_m (ω P ν F p g) in M using I :=
  ⟪∃ i X B, Nv_assigned_d(F, p, i, X, B) ∧ Formula.satisfies_isFunctionFromTo_iff(g, ν, P) ∧
    (∀ a Y, Formula.satisfies_orderedPairMem_iff(a, Y, g) → Sp_inf_d(ω, Y) ∧ Y ⊆ X ∧ Y ⊆ B) ∧
    ∀ a b Y V, Formula.satisfies_orderedPairMem_iff(a, Y, g) → Formula.satisfies_orderedPairMem_iff(b, V, g) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(a, b) → Fe_orth_d(ω, Y, V)⟫

set_predicate Nv_piece_d / nv_piece_m (J i a Y) in M using I :=
  ⟪∃ X p g, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, X) ∧
    Formula.satisfies_orderedPairMem_iff(p, g, J) ∧ Formula.satisfies_orderedPairMem_iff(a, Y, g)⟫

structure Nv_pieces_d (ω κ ν J : M.Domain) : Prop where
  piece : ∀ i a Y, Nv_piece_d I J i a Y → M.mem i κ ∧ M.mem a ν ∧ Sp_inf_d I ω Y
  dense : ∀ X, Sp_inf_d I ω X → ∃ i, ∀ a, M.mem a ν → ∃ Y, Nv_piece_d I J i a Y ∧ M.MemberSubset Y X
  disjoint : ∀ i a b Y V, Nv_piece_d I J i a Y → Nv_piece_d I J i b V → a ≠ b → Fe_orth_d I ω Y V

/-- 取每个已分配节点与其种子的交集。这些片组成 π-基，每层保留原反链的正交性。 -/
theorem nv_pieces_l (Z : M.Models ZFC) {ω κ ν P c T} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    (hP : M.IsPowerSetOf P ω) (pc : M.IsCardinalOf I c P) (size : M.CardinalLessOrEqual I ν P)
    (mat : Nv_refining_matrix_d I ω κ T) : ∃ J, Nv_pieces_d I ω κ ν J := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 3 := {code := closedₛ (nv_match_row_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push P |>.push T
  have sat i f : φ.denote ρ i f ↔ Nv_match_row_d I ω P T i f := readₛ nv_match_row_sat_l I h.1 ..
  obtain ⟨Q, F, ff, fr⟩ := ZFC.collect_choice_l I Z φ ρ κ (fun i ik => by
    obtain ⟨A, ia⟩ := (mat.sequence.2.2 i).mp ik
    obtain ⟨f, fm⟩ := nv_match_l I Z hw hP pc (A := A)
    exact ⟨f, (sat i f).mpr ⟨A, ia, fm⟩⟩)
  obtain ⟨R, rr⟩ := ZF.exists_cartesianProduct h I κ P
  let ψ : UnarySchema 1 := {code := closedₛ (nv_assigned_exists_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have asg p : ψ.denote η p ↔ Nv_assigned_exists_d I F p := readₛ nv_assigned_exists_sat_l I ..
  obtain ⟨D, dd⟩ := ZF.separation_exists_d h ψ η R
  have assigned p : M.mem p D ↔ ∃ i X B, Nv_assigned_d I F p i X B := by
    refine (dd p).trans ⟨fun hp => (asg p).mp hp.2, fun hp => ⟨?_, (asg p).mpr hp⟩⟩
    obtain ⟨i, X, B, pp, f, fi, xb⟩ := hp
    obtain ⟨A, ia, E, er, fe, _⟩ := (sat i f).mp (fr i f fi)
    exact (rr p).mpr ⟨i, ff.input_mem_of_pairMember fi, X, (hP X).mpr
      ((er X).mp (fe.1.input_mem_of_pairMember xb)).1.1, pp⟩
  let χ : BinarySchema 4 := {code := closedₛ (nv_piece_row_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ξ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push P |>.push ν |>.push F
  have view p g : χ.denote ξ p g ↔ Nv_piece_row_d I ω P ν F p g := readₛ nv_piece_row_sat_l I h.1 ..
  obtain ⟨_, J, jf, jr⟩ := ZFC.collect_choice_l I Z χ ξ D (fun p pd => by
    obtain ⟨i, X, B, pp, f, fi, xb⟩ := (assigned p).mp pd
    obtain ⟨A, ia, E, er, fe, hit⟩ := (sat i f).mp (fr i f fi)
    have xi := ((er X).mp (fe.1.input_mem_of_pairMember xb)).1
    obtain ⟨V, vi, vx, vb⟩ := nv_hit_inter_l I h xi (hit X B xb)
    obtain ⟨g, gf, sets, ad⟩ := fe_binary_ad_l I h hw hP vi size
    exact ⟨g, (view p g).mpr ⟨i, X, B, ⟨pp, f, fi, xb⟩, gf, fun a Y ay =>
      ⟨(sets a Y ay).1, fun x xy => vx x ((sets a Y ay).2 x xy), fun x xy => vb x ((sets a Y ay).2 x xy)⟩, ad⟩⟩)
  have read {i a Y} (data : Nv_piece_d I J i a Y) :
      ∃ p g X B f A E, I.Codes p i X ∧ M.PairMember I p g J ∧ M.PairMember I a Y g ∧
        M.PairMember I i f F ∧ M.PairMember I X B f ∧ M.PairMember I i A T ∧
        M.IsSetInjectionFromTo I f E A ∧ M.mem a ν ∧ Sp_inf_d I ω Y ∧ M.MemberSubset Y B ∧
        (∀ b V, M.PairMember I b V g → a ≠ b → Fe_orth_d I ω Y V) := by
    obtain ⟨X, p, g, pp, pg, ay⟩ := data
    obtain ⟨i', X', B, asg, gf, sets, ad⟩ := (view p g).mp (jr p g pg)
    obtain ⟨pp', f, fi, xb⟩ := asg
    obtain ⟨rfl, rfl⟩ := I.injective pp pp'
    obtain ⟨A, ia, E, _, fe, _⟩ := (sat i f).mp (fr i f fi)
    exact ⟨p, g, X, B, f, A, E, pp, pg, ay, fi, xb, ia, fe, gf.input_mem_of_pairMember ay,
      (sets a Y ay).1, (sets a Y ay).2.2, fun b V bv => ad a b Y V ay bv⟩
  refine ⟨J, fun i a Y piece => ?_, fun X xi => ?_, fun i a b Y V y v ne => ?_⟩
  · obtain ⟨_, _, _, _, _, A, _, _, _, _, _, _, ia, _, av, yi, _⟩ := read piece
    exact ⟨(mat.sequence.2.2 i).mpr ⟨A, ia⟩, av, yi⟩
  · obtain ⟨i, A, g, ia, gi, gh⟩ := nv_level_rich_l I Z hw reg wk hP mat xi
    have ik := (mat.sequence.2.2 i).mpr ⟨A, ia⟩
    obtain ⟨f, _, fi⟩ := ff.2.2 i ik
    obtain ⟨A', ia', E, er, fe, _⟩ := (sat i f).mp (fr i f fi)
    have eq := mat.sequence.2.1.2 i A' A ia' ia
    subst A'
    obtain ⟨B, _, xb⟩ := fe.1.2.2 X ((er X).mpr ⟨xi, g, gi, gh⟩)
    obtain ⟨p, pp⟩ := I.total i X
    obtain ⟨k, _, pk⟩ := jf.2.2 p ((assigned p).mpr ⟨i, X, B, pp, f, fi, xb⟩)
    obtain ⟨i', X', _, ⟨pp', _, _, _⟩, kf, sets, _⟩ := (view p k).mp (jr p k pk)
    obtain ⟨rfl, rfl⟩ := I.injective pp pp'
    exact ⟨i, fun a av => by
      obtain ⟨Y, _, ay⟩ := kf.2.2 a av
      exact ⟨Y, ⟨X, p, k, pp, pk, ay⟩, (sets a Y ay).2.1⟩⟩
  · obtain ⟨p, g, X, B, f, A, E, pp, pg, ay, fi, xb, ia, fe, _, yi, yb, ad⟩ := read y
    obtain ⟨q, k, X', B', f', A', E', qq, qk, bv, fi', x'b', ia', fe', _, vi, vb, _⟩ := read v
    have eq := ff.1.2 i f f' fi fi'
    subst f'
    have eq := mat.sequence.2.1.2 i A A' ia ia'
    subst A'
    classical
    by_cases eq : B = B'
    · subst B'
      have eq := fe.2 X X' B xb x'b'
      subst X'
      have eq := I.unique pp qq
      subst q
      exact ad b V (jf.1.2 p k g qk pg ▸ bv) ne
    · have orth := (mat.level i A ia).1.2 B (fe.1.output_mem_of_pairMember xb) B' (fe'.1.output_mem_of_pairMember x'b') eq
      obtain ⟨G, fin, o⟩ := orth
      exact ⟨G, fin, fun x xy xv => o x (yb x xy) (vb x xv)⟩

end YesMetaZFC.SetTheory.Topology
