import YesMetaZFC.SetTheory.Topology.NovakPieces
import YesMetaZFC.SetTheory.Topology.OmegaStarNovakBound
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Balcar–Pelant–Simon 的 Novák 数上界 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Combinatorics FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Nv_seen_d / nv_seen_m (J q a i) in M using I :=
  ⟪∃ Y ∈ q, Nv_piece_d(J, i, a, Y)⟫

private set_predicate Nv_time_d / nv_time_m (J q a) in M using I :=
  ⟪∃ i, Nv_seen_d(J, q, a, i)⟫

private set_predicate Nv_tail_d / nv_tail_m (J a q) in M using I :=
  ⟪∃ b, a ∈ b ∧ Nv_time_d(J, q, b)⟫

private set_predicate Nv_open_d / nv_open_m (S J a U) in M using I :=
  ⟪∀ q, q ∈ U ↔ q ∈ S ∧ Nv_tail_d(J, a, q)⟫

/-- 每个 π-基成员取其编号大于 a 的子片的并。每个点在每层至多见到一个编号。 -/
theorem nv_open_tails_l (Z : M.Models ZFC) {ω κ ν P S τ J} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I ν) (kv : M.mem κ ν)
    (space : Os_space_d I ω P S τ) (data : Nv_pieces_d I ω κ ν J) :
    ¬ Os_novak_gt_d I ν P S τ := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 2 := {code := closedₛ (nv_open_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => S, fun _ => S⟩ : Env M 1).push J
  have sat a U : φ.denote ρ a U ↔ Nv_open_d I S J a U := readₛ nv_open_sat_l I ..
  have opens U a (uu : Nv_open_d I S J a U) : M.mem U τ := by
    refine (space.opens U).mpr ⟨fun q qu => ((uu q).mp qu).1, ?_⟩
    intro q qu
    obtain ⟨qs, b, ab, i, Y, yq, piece⟩ := (uu q).mp qu
    exact ⟨Y, (space.power Y).mpr (data.piece i b Y piece).2.2.1, yq,
      fun p ps yp => (uu p).mpr ⟨ps, b, ab, i, Y, yp, piece⟩⟩
  have dense a (av : M.mem a ν) U (uu : Nv_open_d I S J a U) : Os_dense_d P S U := by
    intro X xp hit
    obtain ⟨p, ps, xq⟩ := hit
    have xi : Sp_inf_d I ω X := ⟨(space.power X).mp xp, ((space.points p).mp ps).2 X xq⟩
    obtain ⟨i, all⟩ := data.dense X xi
    obtain ⟨b, bv, ab⟩ := reg.isLimitOrdinal.2.2 a av
    obtain ⟨Y, piece, yx⟩ := all b bv
    have yi := (data.piece i b Y piece).2.2
    obtain ⟨q, qs, yq⟩ := os_basic_nonempty_l I Z hw space yi.1 yi.2
    exact ⟨q, (uu q).mpr ⟨qs, b, ab, i, Y, yq, piece⟩,
      ((space.points q).mp qs).1.1.2.2.1 Y X yq yx xi.1⟩
  obtain ⟨F, ff, fr⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ ρ (source := ν) (target := τ)
    (fun a av => by
      let ψ : UnarySchema 2 := {code := closedₛ (nv_tail_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
      let η := (⟨fun _ => J, fun _ => J⟩ : Env M 1).push a
      have tail q : ψ.denote η q ↔ Nv_tail_d I J a q := readₛ nv_tail_sat_l I ..
      obtain ⟨U, uu⟩ := ZF.separation_exists_d h ψ η S
      exact ⟨U, (sat a U).mpr (fun q => (uu q).trans (and_congr_right fun _ => tail q))⟩)
    (fun a _ U V u v => h.1.eq_of_same_members U V (fun q =>
      (((sat a U).mp u) q).trans (((sat a V).mp v) q).symm))
    (fun a U _ u => opens U a ((sat a U).mp u))
  obtain ⟨D, dr⟩ := ZF.exists_range_of_setFunction h I ff.1 ff.2.1
  have fD : M.IsSetFunctionFromTo I F ν D := ⟨ff.1, ff.2.1, fun a av =>
    (ff.2.2 a av).imp fun U au => ⟨(dr U).mpr ⟨a, au.2⟩, au.2⟩⟩
  have bound := ZF.ordinal_image_bound_l I h reg.isCardinal.1 (ZF.exists_inclusionInjection h I (fun _ => id)) fD
    (fun U ud => ((dr U).mp ud).imp fun a au => ⟨ff.input_mem_of_pairMember au, au⟩)
  intro enough
  obtain ⟨q, qs, common⟩ := enough D bound (fun U ud => by
    obtain ⟨a, au⟩ := (dr U).mp ud
    exact ⟨ff.output_mem_of_pairMember au, dense a (ff.input_mem_of_pairMember au) U ((sat a U).mp ((fr a U).mp au).2)⟩)
  let ψ : UnarySchema 2 := {code := closedₛ (nv_time_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => J, fun _ => J⟩ : Env M 1).push q
  have read a : ψ.denote η a ↔ Nv_time_d I J q a := readₛ nv_time_sat_l I ..
  obtain ⟨R, rr⟩ := ZF.separation_exists_d h ψ η ν
  have times a : M.mem a R ↔ Nv_time_d I J q a :=
    (rr a).trans ⟨fun ha => (read a).mp ha.2, fun ha => ⟨by
      obtain ⟨i, Y, yq, piece⟩ := ha
      exact (data.piece i a Y piece).2.1, (read a).mpr ha⟩⟩
  let χ : BinarySchema 2 := {code := closedₛ (nv_seen_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have see a i : χ.denote η a i ↔ Nv_seen_d I J q a i := readₛ nv_seen_sat_l I ..
  obtain ⟨g, gf, gr⟩ := ZFC.uniformize_formula_l I Z χ η (X := R) (Y := κ) (fun a ar => by
    obtain ⟨i, Y, yq, piece⟩ := (times a).mp ar
    exact ⟨i, (data.piece i a Y piece).1, (see a i).mpr ⟨Y, yq, piece⟩⟩)
  have gi : M.IsSetInjectionFromTo I g R κ := ⟨gf, fun a b i ai bi => by
    apply Classical.byContradiction
    intro ne
    obtain ⟨Y, yq, yp⟩ := (see a i).mp (gr a i ai)
    obtain ⟨V, vq, vp⟩ := (see b i).mp (gr b i bi)
    obtain ⟨B, bb⟩ := KP.intersection_exists_d K Y V
    have free := (space.points q).mp qs
    exact free.2 B (inter_mem_d free.1.1 yq vq bb)
      ((fe_orth_iff_inter_l I h bb).mp (data.disjoint i a b Y V yp vp ne))⟩
  obtain ⟨a, av, upper⟩ := (ZF.small_subset_bounded_l I h reg (fun b br => ((rr b).mp br).1) kv ⟨g, gi⟩).exists_bound
  obtain ⟨U, _, au⟩ := ff.2.2 a av
  obtain ⟨_, b, ab, seen⟩ := ((sat a U).mp ((fr a U).mp au).2 q).mp (common U ((dr U).mpr ⟨a, au⟩))
  have br := (times b).mpr seen
  have bv := ((rr b).mp br).1
  rcases upper b br with eq | ba
  · exact KP.mem_irrefl_d K a (eq ▸ ab)
  · exact KP.mem_irrefl_d K b ((reg.isCardinal.1.mem bv).transitive a ab b ba)

/-- 当 h=ω₁ 且连续统更大，Novák 数恰为 ω₂。 -/
theorem os_novak_omega2_l (Z : M.Models ZFC) {ω κ ν c P S τ G} (hw : M.IsOmega ω)
    (sc : M.IsCardinalSuccessor I κ ω) (sv : M.IsCardinalSuccessor I ν κ)
    (space : Os_space_d I ω P S τ) (pc : M.IsCardinalOf I c P) (kc : M.mem κ c)
    (gc : M.IsCardinalOf I κ G) (hd : Sp_h_witness_d I ω G) :
    Os_novak_gt_d I κ P S τ ∧ ¬ Os_novak_gt_d I ν P S τ := by
  let h := ZFC.models_zf_l Z
  have wi : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I h hw, ZF.exists_inclusionInjection h I (fun _ => id)⟩
  have ki : M.IsInfiniteCardinal I ω κ := ⟨sc.1, ZF.exists_inclusionInjection h I (sc.1.1.transitive ω sc.2.1)⟩
  have kr := ZFC.cardinal_succ_regular_l I Z hw wi sc
  have vr := ZFC.cardinal_succ_regular_l I Z hw ki sv
  have vc : M.MemberSubset ν c := (sv.2.2 c pc.1 kc).elim
    (fun eq => eq ▸ fun _ => id) (fun vc => pc.1.1.transitive ν vc)
  obtain ⟨e, eb⟩ := pc.2
  obtain ⟨f, fi⟩ := ZF.exists_inclusionInjection h I vc
  obtain ⟨T, mat⟩ := nv_refining_matrix_l I Z hw sc space.power gc hd
  obtain ⟨J, data⟩ := nv_pieces_l I Z hw kr sc.2.1 space.power pc (ZF.exists_compositionInjection h I fi eb.1) mat
  exact ⟨os_novak_omega1_l I Z hw sc space, nv_open_tails_l I Z hw vr sv.2.1 space data⟩

end YesMetaZFC.SetTheory.Topology
