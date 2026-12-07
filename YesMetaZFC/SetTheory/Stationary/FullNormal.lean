import YesMetaZFC.SetTheory.Stationary.FullSyntax
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 全平稳性的实际回归正规性

若每个回归纤维均不平稳，在真实函数空间中选择其避开函数，再把函数编号作为
参数列末项。对这张统一函数图闭合的点，也对其回归值指定的避开函数闭合，矛盾。
选择只发生在对象层 ZFC；点域始终为完整 P(X)，不附加可数性。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fs_avoids_d / fs_avoids_m (ω A f x F) in M using I :=
  ⟪∀ a, a ∈ A → st_pair_mem(a, x, f) → ¬ Fs_closed_d(ω, F, a)⟫

set_predicate_rule st_empty := Formula.satisfies_isEmpty_iff
set_predicate_rule st_eq := Formula.satisfies_extensionalEq_iff_eq
set_predicate_rule st_end := fseq_end_sat_l

/-- 空列返回指定点；非空列读取末项 x 对应的函数，并作用于前缀。 -/
set_predicate Fs_mux_d / fs_mux_m (ω L u s x) in M using I :=
  ⟪(st_empty(s) ∧ st_eq(x, u)) ∨ (∃ p a F, st_end(ω, s, p, a) ∧ st_pair_mem(a, F, L) ∧ st_pair_mem(p, x, F))⟫

/-- 将 X 索引的实际函数族汇成一张有限元函数图，不把整个 X 当作全局规则集。 -/
theorem fs_mux_exists_l (hZF : M.Models ZF) {ω X S E L u : M.Domain} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω X S) (hE : M.IsFunctionSpace I E S X)
    (hL : M.IsSetFunctionFromTo I L X E) (hu : M.mem u X) :
    ∃ G, M.IsSetFunctionFromTo I G S X ∧
      ∀ s x, M.PairMember I s x G ↔ M.mem s S ∧ Fs_mux_d I ω L u s x := by
  let ρ : Env M 3 := ⟨Fin.cases u (Fin.cases L (fun _ => ω)), fun _ => X⟩
  let φ : BinarySchema 3 := {
    code := closedₛ fs_mux_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat s x : φ.denote ρ s x ↔ Fs_mux_d I ω L u s x := readₛ fs_mux_sat_l I hZF.1 ..
  have nonempty {s p a : M.Domain} (end' : Fseq_end_d I ω s p a) : ∃ z, M.mem z s := by
    obtain_dep ⟨n, m, end'⟩ := end'
    exact end'.last_value.elim (fun z hz => ⟨z, hz.2⟩)
  obtain_dep ⟨G, hG, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := S) (target := X) (by
      intro s hs
      obtain_dep ⟨n, hn, fn⟩ := (hS s).mp hs
      rcases Structure.IsFiniteSequenceLastDecomposition.empty_or_decomposition_exists_unique
          hZF I hω ⟨hn, hω.members_areOrdinals (ZF.modelsKP hZF) n hn, fn.1, fn.2.1⟩ with empty | ⟨m, p, a, end', _⟩
      · refine ⟨u, (sat s u).mpr (Or.inl ⟨?_, rfl⟩)⟩
        intro z hz
        obtain_dep ⟨i, x, code⟩ := fn.1.1 z hz
        exact empty i (fn.input_mem_of_pairMember ⟨z, code, hz⟩)
      · have fp := end'.prefix_restriction.isSetFunctionFromTo fn
          (fun i hi => (end'.length_successor i).mpr (Or.inl hi))
        obtain_dep ⟨F, hFE, haF⟩ := hL.2.2 a (fn.output_mem_of_pairMember end'.last_value)
        obtain_dep ⟨x, _, hpx⟩ := ((hE F).mp hFE).2.2 p
          ((hS p).mpr ⟨m, end'.predecessor_mem_omega, fp⟩)
        exact ⟨x, (sat s x).mpr (Or.inr ⟨p, a, F, ⟨n, m, end'⟩, haF, hpx⟩)⟩) (by
      intro s _ x y hx hy
      rcases (sat s x).mp hx with ⟨empty, rfl⟩ | ⟨p, a, F, ep, haF, hpx⟩
      · rcases (sat s y).mp hy with ⟨_, rfl⟩ | ⟨q, b, H, eq, _, _⟩
        · rfl
        · exact (nonempty eq).elim (fun z hz => (empty z hz).elim)
      · rcases (sat s y).mp hy with ⟨empty, rfl⟩ | ⟨q, b, H, eq, hbH, hqy⟩
        · exact (nonempty ep).elim (fun z hz => (empty z hz).elim)
        · obtain_dep ⟨e, ea⟩ := fseq_end_unique_l I hZF.1 ep eq
          subst q b
          have eF := hL.1.2 a F H haF hbH
          subst H
          exact ((hE F).mp (hL.output_mem_of_pairMember haF)).1.2 p x y hpx hqy)
    (by
      intro s x _ hx
      rcases (sat s x).mp hx with ⟨_, rfl⟩ | ⟨p, a, F, _, haF, hpx⟩
      · exact hu
      · exact ((hE F).mp (hL.output_mem_of_pairMember haF)).output_mem_of_pairMember hpx)
  exact ⟨G, hG, fun s x => (graph s x).trans (and_congr_right fun _ => sat s x)⟩

/-- 编号 x 属于闭点 a 时，统一图的闭性给出 x 所指定函数的闭性。 -/
theorem fs_mux_closed_l (hZF : M.Models ZF) {ω X S L u G a x F : M.Domain}
    (hω : M.IsOmega ω) (hS : Fseq_space_d I ω X S)
    (graph : ∀ s y, M.PairMember I s y G ↔ M.mem s S ∧ Fs_mux_d I ω L u s y)
    (ha : M.MemberSubset a X) (hx : M.mem x a) (lookup : M.PairMember I x F L)
    (closed : Fs_closed_d I ω G a) : Fs_closed_d I ω F a := by
  intro n p y hn hp hpy
  obtain_dep ⟨m, s, hm, hs, end'⟩ := ZF.fseq_end_exists_l I hZF hω hn hp hx
  have hsX : M.IsSetFunctionFromTo I s m X :=
    ⟨hs.1, hs.2.1, fun i hi => (hs.2.2 i hi).imp (fun y hy => ⟨ha y hy.1, hy.2⟩)⟩
  have hsS := (hS s).mpr ⟨m, hm, hsX⟩
  exact closed m s y hm hs ((graph s y).mpr ⟨hsS, Or.inr ⟨p, x, F, end', lookup, hpy⟩⟩)

/-- 完整 P(X) 上的回归正规性，平稳纤维由实际分离构造。 -/
theorem fs_normal_l (hZFC : M.Models ZFC) {ω X S A f : M.Domain} (hω : M.IsOmega ω)
    (hA : Fs_stationary_d I ω X S A) (hf : M.IsSetFunctionFromTo I f A X)
    (regressive : ∀ a x, M.PairMember I a x f → M.mem x a) :
    ∃ x T, M.mem x X ∧ Fs_stationary_d I ω X S T ∧
      ∀ a, M.mem a T ↔ M.mem a A ∧ M.PairMember I a x f := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  apply Classical.byContradiction
  intro no
  obtain ⟨a₀, ha₀⟩ := hA.2.2.1
  obtain_dep ⟨u, hu, _⟩ := hf.2.2 a₀ ha₀
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I S X
  -- 每个非平稳纤维都有实际避开函数，空纤维也由常值函数避开。
  have avoid x (hx : M.mem x X) : ∃ F, M.mem F E ∧ Fs_avoids_d I ω A f x F := by
    apply Classical.byContradiction
    intro none
    have meets F (hF : M.IsSetFunctionFromTo I F S X) :
        ∃ a, M.mem a A ∧ M.PairMember I a x f ∧ Fs_closed_d I ω F a := by
      apply Classical.byContradiction
      intro bad
      exact none ⟨F, (hE F).mpr hF, fun a ha hax closed => bad ⟨a, ha, hax, closed⟩⟩
    obtain_dep ⟨F, hF, _⟩ := ZF.exists_constantFunction hZF I (source := S) hx
    obtain_dep ⟨a, ha, hax, _⟩ := meets F hF
    obtain_dep ⟨T, fiber⟩ := fs_fiber_exists_l I hZF A f x
    apply no
    refine ⟨x, T, hx, ⟨hA.1, fun b hb => hA.2.1 b ((fiber b).mp hb).1,
      ⟨a, (fiber a).mpr ⟨ha, hax⟩⟩, ?_⟩, fiber⟩
    intro G hG
    obtain_dep ⟨b, hb, hbx, closed⟩ := meets G hG
    exact ⟨b, (fiber b).mpr ⟨hb, hbx⟩, closed⟩
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases A (fun _ => ω)), fun _ => X⟩
  let φ : BinarySchema 3 := {
    code := closedₛ fs_avoids_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat x F : φ.denote ρ x F ↔ Fs_avoids_d I ω A f x F := readₛ fs_avoids_sat_l I hZF.1 ..
  obtain_dep ⟨L, hL, select⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := X) (Y := E) (by
    intro x hx
    obtain_dep ⟨F, hFE, hF⟩ := avoid x hx
    exact ⟨F, hFE, (sat x F).mpr hF⟩)
  obtain_dep ⟨G, hG, graph⟩ := fs_mux_exists_l I hZF hω hA.1 hE hL hu
  obtain_dep ⟨a, ha, closed⟩ := hA.2.2.2 G hG
  obtain_dep ⟨x, hx, hax⟩ := hf.2.2 a ha
  obtain_dep ⟨F, _, hxF⟩ := hL.2.2 x hx
  exact ((sat x F).mp (select x F hxF)) a ha hax
    (fs_mux_closed_l I hZF hω hA.1 graph (hA.2.1 a ha) (regressive a x hax) hxF closed)

end YesMetaZFC.SetTheory.Stationary
