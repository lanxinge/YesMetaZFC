import YesMetaZFC.SetTheory.Stationary.ScalarCoding
import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 将可数规则实际压成单一标量闭包函数

空列与单列先强制两个编号点进入闭点，再以实际内部有限码调度全部规则。
单点载体直接使用常值函数；空载体与给定规则图的全定义性矛盾。
所有对象由 ZF 的函数图构造生成，不假设闭包函数已经存在。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule sc_pair := OrderedPairConvention.Interpretation.satisfies_code_iff

set_predicate Sc_value_d / sc_value_m (ω X z c₀ c₁ K t x) in M using I :=
  ⟪(st_end(ω, t, z, c₀) ∧ st_eq(x, c₁)) ∨
    (∃ i s p, Sc_code_d(ω, X, c₀, c₁, i, s, t) ∧ sc_pair(p, i, s) ∧ st_pair_mem(p, x, K)) ∨
    (¬ st_end(ω, t, z, c₀) ∧ ¬ (∃ i s, Sc_code_d(ω, X, c₀, c₁, i, s, t)) ∧ st_eq(x, c₀))⟫

/-- 有两个不同编号点时，规范分支逐点给出真正的标量函数图。 -/
theorem sc_function_exists_l (hZF : M.Models ZF) {ω X S D K z c₀ c₁ : M.Domain}
    (hω : M.IsOmega ω) (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D ω S)
    (hK : M.IsSetFunctionFromTo I K D X) (hz : ∀ p, ¬ M.mem p z)
    (h₀ : M.mem c₀ X) (h₁ : M.mem c₁ X) (ne : c₀ ≠ c₁) :
    ∃ G, M.IsSetFunctionFromTo I G S X ∧
      ∀ t x, M.PairMember I t x G ↔ M.mem t S ∧ Sc_value_d I ω X z c₀ c₁ K t x := by
  classical
  let ρ : Env M 6 := ⟨Fin.cases K (Fin.cases c₁ (Fin.cases c₀ (Fin.cases z
    (Fin.cases X (fun _ => ω))))), fun _ => X⟩
  let φ : BinarySchema 6 := {
    code := closedₛ sc_value_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat t x : φ.denote ρ t x ↔ Sc_value_d I ω X z c₀ c₁ K t x := readₛ sc_value_sat_l I hZF.1 ..
  obtain ⟨G, hG, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := S) (target := X) (by
      intro t _
      by_cases one : Fseq_end_d I ω t z c₀
      · exact ⟨c₁, (sat t c₁).mpr (Or.inl ⟨one, rfl⟩)⟩
      · by_cases code : ∃ i s, Sc_code_d I ω X c₀ c₁ i s t
        · obtain ⟨i, s, code⟩ := code
          obtain ⟨p, hp⟩ := I.total i s
          have source := code.source_l I hS
          obtain ⟨x, _, edge⟩ := hK.2.2 p ((hD p).mpr ⟨i, source.1, s, source.2, hp⟩)
          exact ⟨x, (sat t x).mpr (Or.inr (Or.inl ⟨i, s, p, code, hp, edge⟩))⟩
        · exact ⟨c₀, (sat t c₀).mpr (Or.inr (Or.inr ⟨one, code, rfl⟩))⟩) (by
      intro t _ x y hx hy
      rcases (sat t x).mp hx with ⟨one, rfl⟩ | ⟨i, s, p, code, hp, edge⟩ | ⟨none, nocode, rfl⟩
      · rcases (sat t y).mp hy with ⟨_, rfl⟩ | ⟨i, s, p, code, _, _⟩ | ⟨none, _, _⟩
        · rfl
        · exact (sc_code_not_one_l I hZF.1 hz ne code one).elim
        · exact (none one).elim
      · rcases (sat t y).mp hy with ⟨one, _⟩ | ⟨i', s', p', code', hp', edge'⟩ | ⟨_, nocode, _⟩
        · exact (sc_code_not_one_l I hZF.1 hz ne code one).elim
        · obtain ⟨ei, es⟩ := sc_code_unique_l I hZF hω ne code code'
          subst i' s'
          have eq := I.unique hp hp'
          subst p'
          exact hK.1.2 p x y edge edge'
        · exact (nocode ⟨i, s, code⟩).elim
      · rcases (sat t y).mp hy with ⟨one, _⟩ | ⟨i, s, p, code, _, _⟩ | ⟨_, _, rfl⟩
        · exact (none one).elim
        · exact (nocode ⟨i, s, code⟩).elim
        · rfl)
    (by
      intro t x _ hx
      rcases (sat t x).mp hx with ⟨_, rfl⟩ | ⟨_, _, p, _, _, edge⟩ | ⟨_, _, rfl⟩
      · exact h₁
      · exact hK.output_mem_of_pairMember edge
      · exact h₀)
  exact ⟨G, hG, fun t x => (graph t x).trans (and_congr_right fun _ => sat t x)⟩

/-- 将真实可数规则族压成单一标量函数；不增加任何闭包或选择假设。 -/
theorem fc_scalar_l (hZF : M.Models ZF) {ω X S D K : M.Domain} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D ω S)
    (hK : M.IsSetFunctionFromTo I K D X) : ∃ G, M.IsSetFunctionFromTo I G S X ∧
      ∀ a, M.MemberSubset a X → Fs_closed_d I ω G a → Fc_closed_d I ω ω K a := by
  classical
  obtain ⟨z, hz, hzω⟩ := hω.1.1
  have empty (Y : M.Domain) : M.IsSetFunctionFromTo I z z Y :=
    ⟨(Structure.IsSequenceOfLength.empty I hz).2.1,
      (Structure.IsSequenceOfLength.empty I hz).2.2, fun i hi => (hz i hi).elim⟩
  have hzS := (hS z).mpr ⟨z, hzω, empty X⟩
  obtain ⟨p, hp⟩ := I.total z z
  obtain ⟨c₀, h₀, _⟩ := hK.2.2 p ((hD p).mpr ⟨z, hzω, z, hzS, hp⟩)
  by_cases two : ∃ c₁, M.mem c₁ X ∧ c₁ ≠ c₀
  · obtain ⟨c₁, h₁, ne⟩ := two
    obtain ⟨G, hG, graph⟩ := sc_function_exists_l I hZF hω hS hD hK hz h₀ h₁ ne.symm
    refine ⟨G, hG, fun a sub closed => ?_⟩
    have noone : ¬ Fseq_end_d I ω z z c₀ := by
      rintro ⟨n, m, end'⟩
      exact end'.last_value.elim (fun p hp => hz p hp.2)
    have nocode : ¬ ∃ i s, Sc_code_d I ω X c₀ c₁ i s z := by
      rintro ⟨i, s, code⟩
      exact (code.nonempty_l I).elim (fun p hp => hz p hp)
    have h₀a : M.mem c₀ a := closed z z c₀ hzω (empty a)
      ((graph z c₀).mpr ⟨hzS, Or.inr (Or.inr ⟨noone, nocode, rfl⟩)⟩)
    obtain ⟨m, t, hm, ht, one⟩ := ZF.fseq_end_exists_l I hZF hω hzω (empty a) h₀a
    have up {F n} (fn : M.IsSetFunctionFromTo I F n a) : M.IsSetFunctionFromTo I F n X :=
      ⟨fn.1, fn.2.1, fun i hi => (fn.2.2 i hi).imp (fun x hx => ⟨sub x hx.1, hx.2⟩)⟩
    have h₁a : M.mem c₁ a := closed m t c₁ hm ht
      ((graph t c₁).mpr ⟨(hS t).mpr ⟨m, hm, up ht⟩, Or.inl ⟨one, rfl⟩⟩)
    rintro x ⟨n, s, i, q, hn, hs, hi, hq, edge⟩
    obtain ⟨t, code⟩ := sc_code_exists_l I hZF hω hi hn h₀a h₁a hs
    have codeX := code.mono_l I sub
    obtain ⟨_, n', j, k, _, _, hk, _, _, _, ft, _⟩ := code
    exact closed k t x hk ft ((graph t x).mpr
      ⟨(hS t).mpr ⟨k, hk, up ft⟩, Or.inr (Or.inl ⟨i, s, q, codeX, hq, edge⟩)⟩)
  · have one x (hx : M.mem x X) : x = c₀ := Classical.byContradiction (fun ne => two ⟨x, hx, ne⟩)
    obtain ⟨G, hG, graph⟩ := ZF.exists_constantFunction hZF I (source := S) h₀
    refine ⟨G, hG, fun a _ closed => ?_⟩
    have h₀a := closed z z c₀ hzω (empty a) ((graph z c₀).mpr ⟨hzS, rfl⟩)
    rintro x ⟨_, _, _, q, _, _, _, _, edge⟩
    exact (one x (hK.output_mem_of_pairMember edge)).symm ▸ h₀a

end YesMetaZFC.SetTheory.Stationary
