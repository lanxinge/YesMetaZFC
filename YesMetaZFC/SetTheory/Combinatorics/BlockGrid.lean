import YesMetaZFC.SetTheory.Combinatorics.BlockWidth
import YesMetaZFC.SetTheory.Combinatorics.PacketSelection
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.RelationChain

/-! # 正集中的有限方阵包 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Bg_row_d / bg_row_m (ω Q B n b u p) in M using I :=
  ⟪∃ V ∈ B, ∃ f A, OrderedPairConvention.Interpretation.satisfies_code_iff(p, V, f) ∧
    Formula.satisfies_isCartesianProduct_iff(A, n, n) ∧ Formula.satisfies_isInjectionFromTo_iff(f, A, ω) ∧
    (∀ j x, Formula.satisfies_orderedPairMem_iff(j, x, f) → x ∈ Q ∧ x ∈ V ∧ x ∉ b) ∧
    (∃ x ∈ V, x ∈ Q ∧ x ∉ b) ∧ V ⊆ u⟫

private set_predicate Bg_step_d / bg_step_m (ω Q B n b u) in M using I :=
  ⟪b ∈ u ∧ ∃ p, Bg_row_d(ω, Q, B, n, b, u, p)⟫

private set_predicate Bg_read_d / bg_read_m (ω Q B H n p) in M using I :=
  ⟪∃ j b u, Formula.satisfies_isSuccessor_iff(j, n) ∧
    Formula.satisfies_orderedPairMem_iff(n, b, H) ∧ Formula.satisfies_orderedPairMem_iff(j, u, H) ∧
    Bg_row_d(ω, Q, B, n, b, u, p)⟫

set_predicate Bg_block_d / bg_block_m (F n V) in M using I :=
  ⟪∃ p f, Formula.satisfies_orderedPairMem_iff(n, p, F) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, V, f)⟫

set_predicate Bg_point_d / bg_point_m (F n i x) in M using I :=
  ⟪∃ p V f j y, Formula.satisfies_orderedPairMem_iff(n, p, F) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, V, f) ∧ j ∈ n ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(y, i, j) ∧
    Formula.satisfies_orderedPairMem_iff(y, x, f)⟫

structure Bg_layout_d (ω Q B F C : M.Domain) : Prop where
  graph : M.IsSetFunction I F
  blocks : M.IsSetInjectionFromTo I C ω B
  row : ∀ n V, M.PairMember I n V C → ∃ p f A,
    M.PairMember I n p F ∧ I.Codes p V f ∧ M.IsCartesianProduct I A n n ∧
    M.IsSetInjectionFromTo I f A ω ∧
    ∀ j x, M.PairMember I j x f → M.mem x Q ∧ M.mem x V

/-- 第 n 行在一个此前未用的块内放入 n×n 个点。 -/
theorem bg_layout_l (Z : M.Models ZFC) {ω W B Q} (hω : M.IsOmega ω)
    (hB : Bl_family_d I ω W B) (hQ : M.MemberSubset Q W) (wide : ¬ Bl_width_d I ω B Q) :
    ∃ F C, Bg_layout_d I ω Q B F C := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  let o := hω.isOrdinal K
  obtain ⟨J, hJ, hw, fin⟩ := bl_width_ideal_l I z hω W B
  obtain ⟨e, he, heω⟩ := hω.1.1
  have fe := ZF.finite_empty_l I z hω he
  have pos : ¬ Id_fin_extend_d I ω W J e Q := by
    rintro ⟨_, F, _, hf, R, hR, h⟩
    have sub x (hx : M.mem x Q) : M.mem x R :=
      (h x hx).resolve_right (fun ⟨f, hf', _⟩ => he f (hf f hf'))
    exact wide ((hw Q).mp (hJ.2.2.1 R Q hR sub)).2
  let φ : UnarySchema 5 := {code := closedₛ (bg_step_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push Q).push B
  have sat n b u : φ.denote ((ρ.push n).push b) u ↔ Bg_step_d I ω Q B n b u :=
    readₛ bg_step_sat_l I Z.1 ..
  obtain ⟨H, hH, _, next⟩ := ZFC.indexed_choice_l I Z φ ρ hω heω (by
    intro n b hn hb
    obtain ⟨A, hA⟩ := ZF.exists_cartesianProduct z I n n
    have fn : Finite_d I ω n := ⟨n, hn, ZF.exists_inclusionInjection z I (fun _ h => h)⟩
    obtain ⟨m, hm, _, inj⟩ := ZF.finite_product_l I z hω fn fn hA
    obtain ⟨k, hk, hkw⟩ := hω.1.2 m hm
    obtain ⟨R, hR⟩ := KP.intersection_exists_d K W b
    have hRJ := fin R (fun x hx => ((hR x).mp hx).1)
      ⟨b, hb, ZF.exists_inclusionInjection z I (fun x hx => ((hR x).mp hx).2)⟩
    obtain ⟨V, T, hV, eq, hT⟩ := bl_pos_exact_packet_l I z hω hkw hJ hw hB.1 hQ pos fe
      (fun _ h => h) hRJ
    obtain ⟨_, g⟩ := eq
    have sub x (hx : M.mem x T) : M.mem x Q ∧ M.mem x V ∧ ¬ M.mem x b := by
      have h := hT x hx
      exact ⟨h.1, h.2.1, fun hxb => h.2.2.1 ((hR x).mpr ⟨hQ x h.1, hxb⟩)⟩
    obtain ⟨_, mk⟩ := ZF.exists_inclusionInjection z I (fun x hx => (hk x).mpr (Or.inl hx))
    obtain ⟨_, ak⟩ := ZF.exists_compositionInjection z I inj mk
    obtain ⟨f, hAT⟩ := ZF.exists_compositionInjection z I ak g.1
    have into : M.IsSetFunctionFromTo I f A ω := by
      exact ⟨hAT.1.1, hAT.1.2.1, fun j hj => (hAT.1.2.2 j hj).imp fun x hx =>
        ⟨hB.1 x (hQ x (sub x hx.1).1), hx.2⟩⟩
    obtain ⟨x, hx, _⟩ := g.1.1.2.2 m hk.predecessor_mem
    obtain ⟨c, hc, bound⟩ := (fe_fin_iff_bound_l I z hω
      (fun y hy => hB.1 y ((hB.2.2 V hV).1 y hy))).mp (hB.2.2 V hV).2.1
    have max : ∃ t, M.mem t ω ∧ (b = t ∨ M.mem b t) ∧ M.MemberSubset c t := by
      rcases o.compare_eq_l z.1 hb hc with rfl | h | h
      · exact ⟨b, hb, Or.inl rfl, fun _ h => h⟩
      · exact ⟨c, hc, Or.inr h, fun _ h => h⟩
      · exact ⟨b, hb, Or.inl rfl, (o.mem hb).transitive c h⟩
    obtain ⟨t, ht, hbt, hct⟩ := max
    obtain ⟨u, hu, huw⟩ := hω.1.2 t ht
    obtain ⟨p, hp⟩ := I.total V f
    have rows j y (h : M.PairMember I j y f) : M.mem y Q ∧ M.mem y V ∧ ¬ M.mem y b :=
      sub y (hAT.1.output_mem_of_pairMember h)
    exact ⟨u, huw, (sat n b u).mpr ⟨(hu b).mpr (hbt.elim
      (fun h => Or.inr (h ▸ fun _ => Iff.rfl)) Or.inl), p, V, hV, f, A, hp, hA, ⟨into, hAT.2⟩, rows,
      ⟨x, (sub x hx).2.1, (sub x hx).1, (sub x hx).2.2⟩,
      fun y hy => (hu y).mpr (Or.inl (hct y (bound y hy)))⟩⟩)
  have step {n j b u} (hj : M.SuccessorOf j n) (hn : M.PairMember I n b H) (hj' : M.PairMember I j u H) :=
    (sat n b u).mp (next n j b u hj hn hj')
  let ξ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have lt x y : (RelationSchema.membership : BinarySchema 0).denote ξ x y ↔ M.mem x y := by
    simp only [RelationSchema.membership, schema_eval, Formula.satisfies_mem_iff]
    rfl
  have inc := ZF.rel_chain_l I z RelationSchema.membership ξ hω hH
    (fun x y t _ _ ht xy yt => (lt x t).mpr ((o.mem ht).transitive y ((lt y t).mp yt) x ((lt x y).mp xy)))
    (fun n j b u hj hn hu => (lt b u).mpr (step hj hn hu).1)
  let ψ : BinarySchema 4 := {code := closedₛ (bg_read_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat' n p : ψ.denote (ρ.push H) n p ↔ Bg_read_d I ω Q B H n p :=
    readₛ bg_read_sat_l I Z.1 ..
  obtain ⟨_, F, hF, hf⟩ := ZFC.collect_choice_l I Z ψ (ρ.push H) ω (by
    intro n hn
    obtain ⟨j, hj, hjw⟩ := hω.1.2 n hn
    obtain ⟨b, _, hb⟩ := hH.2.2 n hn
    obtain ⟨u, _, hu⟩ := hH.2.2 j hjw
    obtain ⟨p, hp⟩ := (step hj hb hu).2
    exact ⟨p, (sat' n p).mpr ⟨j, b, u, hj, hb, hu, hp⟩⟩)
  have read n p (hp : M.PairMember I n p F) := (sat' n p).mp (hf n p hp)
  let χ : BinarySchema 1 := {code := closedₛ (bg_block_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have block n V : χ.denote η n V ↔ Bg_block_d I F n V := readₛ bg_block_sat_l I ..
  have spec n V (hv : Bg_block_d I F n V) :
      ∃ p f j b u, M.PairMember I n p F ∧ I.Codes p V f ∧ M.SuccessorOf j n ∧
        M.PairMember I n b H ∧ M.PairMember I j u H ∧ Bg_row_d I ω Q B n b u p := by
    obtain ⟨p, f, hp, hpf⟩ := hv
    obtain ⟨j, b, u, hj, hb, hu, h⟩ := read n p hp
    exact ⟨p, f, j, b, u, hp, hpf, hj, hb, hu, h⟩
  obtain ⟨C, hC, hc⟩ := ZFC.uniformize_formula_l I Z χ η (X := ω) (Y := B) (by
    intro n hn
    obtain ⟨p, _, hp⟩ := hF.2.2 n hn
    obtain ⟨_, _, _, _, _, _, V, hV, f, _, hpv, _⟩ := read n p hp
    exact ⟨V, hV, (block n V).mpr ⟨p, f, hp, hpv⟩⟩)
  have chosen n V (hV : M.PairMember I n V C) := spec n V ((block n V).mp (hc n V hV))
  have dis n m V (hnm : M.mem n m) (hn : M.PairMember I n V C) (hm : M.PairMember I m V C) : False := by
    obtain ⟨p, f, j, b, u, hp, hpf, hj, hb, hu, V', _, f', _, hv', _, _, _, _, upper⟩ := chosen n V hn
    obtain ⟨q, g, l, c, v, hq, hqg, hl, hc, hv, U', _, g', _, hU', _, _, _, ⟨x, hx, _, hxc⟩, _⟩ := chosen m V hm
    have hxu : M.mem x u := upper x (((I.injective hU' hqg).1.trans (I.injective hpf hv').1).symm ▸ hx)
    have mj : j = m ∨ M.mem j m := by
      rcases o.compare_eq_l z.1 (hH.input_mem_of_pairMember hu) (hH.input_mem_of_pairMember hc) with he | h | h
      · exact Or.inl he
      · exact Or.inr h
      · exact False.elim (((hj m).mp h).elim
          (fun h => KP.mem_irrefl_d K m ((o.mem (hC.input_mem_of_pairMember hm)).transitive n hnm m h))
          (fun h => KP.mem_irrefl_d K n ((z.1.eq_of_same_members m n h) ▸ hnm)))
    exact hxc (mj.elim (fun e => hH.1.2 m u c (e ▸ hu) hc ▸ hxu)
      (fun h => (o.mem (hH.output_mem_of_pairMember hc)).transitive u
        ((lt u c).mp (inc j m u c h hu hc)) x hxu))
  refine ⟨F, C, hF.1, ⟨hC, fun n m V hn hm => ?_⟩, fun n V hV => ?_⟩
  · rcases o.compare_eq_l z.1 (hC.input_mem_of_pairMember hn) (hC.input_mem_of_pairMember hm) with e | h | h
    · exact e
    · exact (dis n m V h hn hm).elim
    · exact (dis m n V h hm hn).elim
  · obtain ⟨p, f, _, _, _, hp, hpf, _, _, _, V', _, f', A, h, hA, hfit, hf', _⟩ := chosen n V hV
    obtain ⟨rfl, rfl⟩ := I.injective h hpf
    exact ⟨p, _, A, hp, hpf, hA, hfit, fun j x h => ⟨(hf' j x h).1, (hf' j x h).2.1⟩⟩


/-- 同一方阵内，一个点确定它的列指标。 -/
theorem bg_point_read_l {ω Q B F C n V i x} (h : Bg_layout_d I ω Q B F C)
    (hV : M.PairMember I n V C) (hx : Bg_point_d I F n i x) :
    M.mem x Q ∧ M.mem x V ∧ ∀ j, Bg_point_d I F n j x → i = j := by
  obtain ⟨p, f, A, hp, hv, hA, hf, hr⟩ := h.row n V hV
  have read {i} (hx : Bg_point_d I F n i x) :
      ∃ j y, M.mem j n ∧ I.Codes y i j ∧ M.PairMember I y x f := by
    obtain ⟨q, U, g, j, y, hq, hqg, hj, hy, hx⟩ := hx
    have e := h.graph.2 n q p hq hp
    subst q
    obtain ⟨rfl, rfl⟩ := I.injective hqg hv
    exact ⟨j, y, hj, hy, hx⟩
  obtain ⟨j, y, _, hy, hx⟩ := read hx
  exact ⟨(hr y x hx).1, (hr y x hx).2, fun k hk => by
    obtain ⟨l, z, _, hz, hx'⟩ := read hk
    exact (I.injective hy (hf.2 y z x hx hx' ▸ hz)).1⟩

private set_predicate Bg_value_d / bg_value_m (f i j x) in M using I :=
  ⟪∃ y, OrderedPairConvention.Interpretation.satisfies_code_iff(y, i, j) ∧
    Formula.satisfies_orderedPairMem_iff(y, x, f)⟫

/-- 方阵第 n 行第 i 列的实际点集恰有 n 点。 -/
theorem bg_cell_l (Z : M.Models ZF) {ω Q B F C n V i} (h : Bg_layout_d I ω Q B F C)
    (hV : M.PairMember I n V C) (hi : M.mem i n) :
    ∃ T, M.Equinumerous I n T ∧ ∀ x, M.mem x T ↔ Bg_point_d I F n i x := by
  obtain ⟨p, f, A, hp, hv, hA, hf, hr⟩ := h.row n V hV
  let ψ : UnarySchema 3 := {code := closedₛ (bg_point_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push n).push i
  obtain ⟨T, hT⟩ := ZF.separation_exists_d Z ψ ρ ω
  have tt x : M.mem x T ↔ Bg_point_d I F n i x := by
    have read : ψ.denote ρ x ↔ Bg_point_d I F n i x := readₛ bg_point_sat_l I ..
    exact (hT x).trans ⟨fun h => read.mp h.2, fun h => ⟨by
      obtain ⟨q, U, g, j, y, hq, hg, _, _, hx⟩ := h
      have eq := h.graph.2 n q p hq hp
      have e := (I.injective (eq ▸ hg) hv).2
      exact hf.1.output_mem_of_pairMember (e ▸ hx), read.mpr h⟩⟩
  let φ : BinarySchema 2 := {code := closedₛ (bg_value_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let η := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push i
  have sat j x : φ.denote η j x ↔ Bg_value_d I f i j x := readₛ bg_value_sat_l I ..
  obtain ⟨g, hg, read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ η (source := n) (target := T) (by
    intro j hj
    obtain ⟨y, hy⟩ := I.total i j
    obtain ⟨x, _, hx⟩ := hf.1.2.2 y ((hA y).mpr ⟨i, hi, j, hj, hy⟩)
    exact ⟨x, (sat j x).mpr ⟨y, hy, hx⟩⟩) (by
    intro j _ x y hx hy
    obtain ⟨a, ha, hax⟩ := (sat j x).mp hx
    obtain ⟨b, hb, hby⟩ := (sat j y).mp hy
    exact hf.1.1.2 a x y hax (I.unique hb ha ▸ hby))
    (fun j x hj h => by
      obtain ⟨y, hy, hx⟩ := (sat j x).mp h
      exact (tt x).mpr ⟨p, V, f, j, y, hp, hv, hj, hy, hx⟩)
  refine ⟨T, ⟨g, ⟨hg, ?_⟩, ?_⟩, tt⟩
  · intro j k x hj hk
    obtain ⟨a, ha, hax⟩ := (sat j x).mp ((read j x).mp hj).2
    obtain ⟨b, hb, hbx⟩ := (sat k x).mp ((read k x).mp hk).2
    exact (I.injective ha (hf.2 b a x hbx hax ▸ hb)).2
  · intro x hx
    obtain ⟨q, U, g, j, y, hq, hg, hj, hy, hx⟩ := (tt x).mp hx
    have eq := h.graph.2 n q p hq hp
    subst q
    obtain ⟨rfl, rfl⟩ := I.injective hg hv
    exact ⟨j, hj, (read j x).mpr ⟨hj, (sat j x).mpr ⟨y, hy, hx⟩⟩⟩


end YesMetaZFC.SetTheory.Combinatorics

