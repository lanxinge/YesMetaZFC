import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Notation

/-! # 全部内部公式及有限参数的实际二色族

任务 j=((a,n),p) 由公式码、任意内部自然数元数、基集上的内部有限参数列组成。
输入 s 的前 n 槽放序数，随后拼入 p，并以指定点填满剩余坐标。正色集合由
真实集合结构的统一满足公式分离得到；没有固定外部复杂度或虚拟类真值。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任务的固定两层有序对解码。 -/
set_predicate Mc_task_d / mc_task_m (j a n p) in M using I :=
  ⟪∃ t, OrderedPairConvention.Interpretation.satisfies_code_iff(t, a, n) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(j, t, p)⟫


theorem Mc_task_d.unique_l {j a n p b m q} (h : Mc_task_d I j a n p)
    (g : Mc_task_d I j b m q) : a = b ∧ n = m ∧ p = q := by
  obtain_dep ⟨t, ht, hj⟩ := h
  obtain_dep ⟨v, hv, hg⟩ := g
  obtain ⟨rfl, rfl⟩ := I.injective hj hg
  obtain ⟨rfl, rfl⟩ := I.injective ht hv
  exact ⟨rfl, rfl, rfl⟩

/-- 拼接序数输入与基集参数后，完整赋值下的实际真值。 -/
set_predicate Mc_truth_d / mc_truth_m (ω c X B u n a p s) in M using I :=
  ⟪∃ m k q f, m ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(p, m, B) ∧ k ∈ ω ∧
    Formula.satisfies_isOrdinalAddition_iff(k, n, m) ∧ Formula.satisfies_isFunctionFromTo_iff(q, k, X) ∧
    Formula.satisfies_isRestriction_iff(s, q, n) ∧ fs_tail_sat_l(n, m, q, p) ∧
    senv_fill_sat_l(ω, u, k, q, f) ∧ satisfies_sat_l(ω, c, a, f)⟫


set_predicate Mc_at_d / mc_at_m (ω κ c X B u j s) in M using I :=
  ⟪∃ a n p, mc_task_sat_l(j, a, n, p) ∧ Formula.satisfies_isFunctionFromTo_iff(s, n, κ) ∧
    mc_truth_sat_l(ω, c, X, B, u, n, a, p, s)⟫


set_predicate Mc_color_d / mc_color_m (ω κ c X B u S j D) in M using I :=
  ⟪∀ s, s ∈ D ↔ s ∈ S ∧ mc_at_sat_l(ω, κ, c, X, B, u, j, s)⟫


set_predicate Mc_arity_d / mc_arity_m (j n) in M using I :=
  ⟪∃ a p, mc_task_sat_l(j, a, n, p)⟫


/-- 对每项直接分离正色子集，不选择真值或颜色。 -/
theorem mc_color_exists_l (hZF : M.Models ZF) (ω κ c X B u S j : M.Domain) :
    ∃ D, Mc_color_d I ω κ c X B u S j D := by
  let ρ : Env M 7 := ⟨Fin.cases j (Fin.cases u (Fin.cases B (Fin.cases X
    (Fin.cases c (Fin.cases κ (fun _ => ω)))))), fun _ => ω⟩
  let φ : UnarySchema 7 := {
    code := closedₛ mc_at_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ S
  exact ⟨D, fun s => (hD s).trans (and_congr_right fun _ => readₛ mc_at_sat_l I hZF.1 ..)⟩

theorem Mc_color_d.unique_l (hE : Extensional M) {ω κ c X B u S j D E}
    (h : Mc_color_d I ω κ c X B u S j D) (g : Mc_color_d I ω κ c X B u S j E) : D = E :=
  hE.eq_of_same_members D E (fun s => (h s).trans (g s).symm)

/-- 首段、尾段与总长度唯一决定实际拼接图。 -/
theorem mc_join_unique_l (hZF : M.Models ZF) {n m k X s p q r}
    (hm : M.IsOrdinal m) (hk : M.IsOrdinalAddition I k n m)
    (hq : M.IsSetFunctionFromTo I q k X) (hr : M.IsSetFunctionFromTo I r k X)
    (hsq : M.IsRestrictionOf I s q n) (hsr : M.IsRestrictionOf I s r n)
    (hpq : Fs_tail_d I n m q p) (hpr : Fs_tail_d I n m r p) : q = r := by
  have sub {q r} (hq : M.IsSetFunctionFromTo I q k X)
      (hsq : M.IsRestrictionOf I s q n) (hsr : M.IsRestrictionOf I s r n)
      (hpq : Fs_tail_d I n m q p) (hpr : Fs_tail_d I n m r p)
      i x (hix : M.PairMember I i x q) : M.PairMember I i x r := by
    rcases (ZF.ordinalAddition_mem_iff hZF I hm hk).mp (hq.input_mem_of_pairMember hix) with hi | ⟨j, hj, hij⟩
    · exact ((hsr.2 i x).mp ((hsq.2 i x).mpr ⟨hi, hix⟩)).2
    · have hjx := (hpq.2 j x).mpr ⟨hj, i, hij, hix⟩
      obtain_dep ⟨_, l, hlj, hlx⟩ := (hpr.2 j x).mp hjx
      obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique hZF I n (hm.mem hj)
      exact ((unique l hlj).trans (unique i hij).symm) ▸ hlx
  exact hq.1.1.eq_of_pairMember_iff hZF.1 hr.1.1
    (fun i x => ⟨sub hq hsq hsr hpq hpr i x, sub hr hsr hsq hpr hpq i x⟩)

/-- 存在式真值不依赖中间拼接图：任何给定的实际拼接与补全都精确计算该真值。 -/
theorem mc_truth_decode_l (hZF : M.Models ZF) {ω c X B u n a p s m k q f}
    (hω : M.IsOmega ω) (hm : M.mem m ω) (hp : M.IsSetFunctionFromTo I p m B)
    (hk : M.mem k ω) (hadd : M.IsOrdinalAddition I k n m)
    (hq : M.IsSetFunctionFromTo I q k X) (hs : M.IsRestrictionOf I s q n)
    (ht : Fs_tail_d I n m q p) (hf : Senv_fill_d I ω u k q f) :
    Mc_truth_d I ω c X B u n a p s ↔ Satisfies_d I ω c a f := by
  constructor
  · rintro ⟨m', k', q', f', _, hp', _, hadd', hq', hs', ht', hf', truth⟩
    have he := hp'.2.1.eq hZF.1 hp.2.1
    subst m'
    have hmo := hω.members_areOrdinals (ZF.modelsKP hZF) m hm
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique hZF I n hmo
    have he := (unique k' hadd').trans (unique k hadd).symm
    subst k'
    have he := mc_join_unique_l I hZF hmo hadd hq' hq hs' hs ht' ht
    subst q'
    have he := senv_fill_unique_l I hZF.1 hf' hf
    exact he ▸ truth
  · exact fun truth => ⟨m, k, q, f, hm, hp, hk, hadd, hq, hs, ht, hf, truth⟩

/-- 合法输入与基集参数实际产生完整赋值，一次构造同时适用于全部内部公式码。 -/
theorem mc_truth_env_l (hZF : M.Models ZF) {ω κ c X B u n m p s}
    (hω : M.IsOmega ω) (hκ : M.MemberSubset κ X) (hB : M.MemberSubset B X) (hu : M.mem u X)
    (hn : M.mem n ω) (hm : M.mem m ω) (hs : M.IsSetFunctionFromTo I s n κ)
    (hp : M.IsSetFunctionFromTo I p m B) : ∃ f, M.IsSetFunctionFromTo I f ω X ∧
      ∀ a, Mc_truth_d I ω c X B u n a p s ↔ Satisfies_d I ω c a f := by
  obtain_dep ⟨k, q, hk, hadd, hq, hsq, hpq⟩ :=
    ZF.fseq_join_l I hZF hω hn hm
      ⟨hs.1, hs.2.1, fun i hi => (hs.2.2 i hi).imp fun x hx => ⟨hκ x hx.1, hx.2⟩⟩
      ⟨hp.1, hp.2.1, fun i hi => (hp.2.2 i hi).imp fun x hx => ⟨hB x hx.1, hx.2⟩⟩
  obtain_dep ⟨f, hf, hff⟩ := senv_fill_exists_l I hZF hq hu
  exact ⟨f, hff, fun _ => mc_truth_decode_l I hZF hω hm hp hk hadd hq hsq hpq hf⟩

/-- 齐化消费者使用的全部载体及两张实际函数图，采用同一个内部 Kuratowski 编码。 -/
structure Mc_family_d (hKP : M.Models KP) (ω κ c X B u C Q S P T J A F : M.Domain) : Prop where
  codes : Scode_d (kp_pair_l hKP) ω C
  params : Fseq_space_d (kp_pair_l hKP) ω B Q
  tuples : Fseq_space_d (kp_pair_l hKP) ω κ S
  power : M.IsPowerSetOf P S
  labels : M.IsCartesianProduct (kp_pair_l hKP) T C ω
  domain : M.IsCartesianProduct (kp_pair_l hKP) J T Q
  arity : Fn0_d J ω A
  colors : Fn0_d J P F
  arity_spec : ∀ j n, Rd_entry_d j n A ↔ M.mem j J ∧ Mc_arity_d (kp_pair_l hKP) j n
  color_spec : ∀ j D, Rd_entry_d j D F ↔ M.mem j J ∧
    Mc_color_d (kp_pair_l hKP) ω κ c X B u S j D

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 全公式池与任意内部有限参数池直接生成族；只用 ZF 的唯一值收集。 -/
theorem mc_family_exists_l {ω : M.Domain} (hω : M.IsOmega ω) (κ c X B u : M.Domain) :
    ∃ C Q S P T J A F, Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F := by
  obtain_dep ⟨C, hC⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨Q, hQ⟩ := ZF.fseq_space_exists_l I hZF hω B
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω κ
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF S
  obtain_dep ⟨T, hT⟩ := ZF.exists_cartesianProduct hZF I C ω
  obtain_dep ⟨J, hJ⟩ := ZF.exists_cartesianProduct hZF I T Q
  have task j (hj : M.mem j J) : ∃ a n p,
      M.mem a C ∧ M.mem n ω ∧ M.mem p Q ∧ Mc_task_d I j a n p := by
    obtain_dep ⟨t, ht, p, hp, hj⟩ := (hJ j).mp hj
    obtain_dep ⟨a, ha, n, hn, ht⟩ := (hT t).mp ht
    exact_pack ⟨a, n, p, ha, hn, hp, t, ht, hj⟩
  let φ : BinarySchema 0 := { code := closedₛ mc_arity_m (𝒞 := kpair_convention_l) (.bound 1) .newest }
  let ε : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have read j n : φ.denote ε j n ↔ Mc_arity_d I j n := readₛ mc_arity_sat_l I ..
  obtain_dep ⟨A, hA, eA⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ε (source := J) (target := ω)
    (fun j hj => by
      obtain_dep ⟨a, n, p, _, _, _, ht⟩ := task j hj
      exact ⟨n, (read j n).mpr ⟨a, p, ht⟩⟩)
    (fun j _ n m hn hm => by
      obtain_dep ⟨a, p, hp⟩ := (read j n).mp hn
      obtain_dep ⟨b, q, hq⟩ := (read j m).mp hm
      exact (hp.unique_l I hq).2.1)
    (fun j n hj hn => by
      obtain_dep ⟨a, p, hp⟩ := (read j n).mp hn
      obtain_dep ⟨b, m, q, _, hm, _, hq⟩ := task j hj
      exact (hp.unique_l I hq).2.1.symm ▸ hm)
  let ρ : Env M 7 := ⟨Fin.cases S (Fin.cases u (Fin.cases B (Fin.cases X
    (Fin.cases c (Fin.cases κ (fun _ => ω)))))), fun _ => ω⟩
  let ψ : BinarySchema 7 := {
    code := closedₛ mc_color_m (𝒞 := kpair_convention_l) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat j D : ψ.denote ρ j D ↔ Mc_color_d I ω κ c X B u S j D := readₛ mc_color_sat_l I hZF.1 ..
  obtain_dep ⟨F, hF, eF⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ ρ (source := J) (target := P)
    (fun j _ => (mc_color_exists_l I hZF ω κ c X B u S j).imp fun D hD => (sat j D).mpr hD)
    (fun j _ D E hd he => ((sat j D).mp hd).unique_l I hZF.1 ((sat j E).mp he))
    (fun j D _ hD => (hP D).mpr (fun s hs => (((sat j D).mp hD s).mp hs).1))
  exact_pack ⟨C, Q, S, P, T, J, A, F, hC, hQ, hS, hP, hT, hJ,
    fn0_of_function_l (ZF.modelsKP hZF) hA, fn0_of_function_l (ZF.modelsKP hZF) hF,
    fun j n => (eA j n).trans (and_congr_right fun _ => read j n),
    fun j D => (eF j D).trans (and_congr_right fun _ => sat j D)⟩

/-- 每个公式码、每个内部有限元数及每个参数列都实际出现在任务域中。 -/
theorem Mc_family_d.index_l {ω κ c X B u C Q S P T J A F a n p}
    (h : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (ha : M.mem a C) (hn : M.mem n ω) (hp : M.mem p Q) :
    ∃ j, M.mem j J ∧ Mc_task_d I j a n p ∧ Rd_entry_d j n A := by
  obtain_dep ⟨t, ht⟩ := (I).total a n
  obtain_dep ⟨j, hj⟩ := (I).total t p
  have hd := (h.domain j).mpr ⟨t, (h.labels t).mpr ⟨a, ha, n, hn, ht⟩, p, hp, hj⟩
  exact ⟨j, hd, ⟨t, ht, hj⟩, (h.arity_spec j n).mpr ⟨hd, a, p, t, ht, hj⟩⟩

/-- 域内任务的三个输入均来自真实全池。 -/
theorem Mc_family_d.task_l {ω κ c X B u C Q S P T J A F j a n p}
    (h : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (hj : M.mem j J) (ht : Mc_task_d I j a n p) : M.mem a C ∧ M.mem n ω ∧ M.mem p Q := by
  obtain_dep ⟨t, htT, q, hq, hjq⟩ := (h.domain j).mp hj
  obtain_dep ⟨b, hb, m, hm, htm⟩ := (h.labels t).mp htT
  obtain ⟨rfl, rfl, rfl⟩ := ht.unique_l I ⟨t, htm, hjq⟩
  exact ⟨hb, hm, hq⟩

/-- 给定实际解码与该元数输入，颜色成员关系恰好是拼接后的原公式真值。 -/
theorem Mc_family_d.read_l {ω κ c X B u C Q S P T J A F j a n p D s}
    (h : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (ht : Mc_task_d I j a n p) (hjD : Rd_entry_d j D F) (hs : M.IsSetFunctionFromTo I s n κ) :
    M.mem s D ↔ Mc_truth_d I ω c X B u n a p s := by
  obtain_dep ⟨hj, color⟩ := (h.color_spec j D).mp hjD
  have hn := (h.task_l hZF hj ht).2.1
  rw [color s]
  constructor
  · rintro ⟨_, b, m, q, hq, _, truth⟩
    obtain ⟨rfl, rfl, rfl⟩ := ht.unique_l I hq
    exact truth
  · intro truth
    exact_pack ⟨(h.tuples s).mpr ⟨n, hn, hs⟩, a, n, p, ht, hs, truth⟩

/-- 全任务族的大小界由实际单射复合给出；不需要 κ 正则或强极限。 -/
theorem Mc_family_d.bound_l {ω κ c X B u C Q S P T J A F μ}
    (hω : M.IsOmega ω) (h : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (hμ : M.IsInfiniteCardinal I ω μ) (hB : M.CardinalLessOrEqual I B μ) :
    M.CardinalLessOrEqual I J μ := by
  obtain_dep ⟨f, hf⟩ := scode_countable_l I hZF hω h.codes
  obtain_dep ⟨g, hg⟩ := hμ.2
  have hC := ZF.exists_compositionInjection hZF I hf hg
  have hT := ZF.infinite_product_l I hZF hω hμ hC hμ.2 h.labels
  exact ZF.infinite_product_l I hZF hω hμ hT (ZF.fseq_bound_l I hZF hω hμ hB h.params) h.domain

end YesMetaZFC.SetTheory.Internal
