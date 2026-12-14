import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Tactic.DSL.SetTheory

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


theoremₛ Mc_task_d.unique_l {j a n p b m q} (h : Mc_task_d I j a n p)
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
theoremₛ mc_color_exists_l (hZF : M.Models ZF) (ω κ c X B u S j : M.Domain) :
    ∃ D, Mc_color_d I ω κ c X B u S j D := by
  obtainₛ D, hD := ⟪s ∈ S | Mc_at_d(ω, κ, c, X, B, u, j, s)⟫ using I
  exact ⟨D, hD⟩

theoremₛ Mc_color_d.unique_l (hE : Extensional M) {ω κ c X B u S j D E}
    (h : Mc_color_d I ω κ c X B u S j D) (g : Mc_color_d I ω κ c X B u S j E) : D = E :=
  hE.eq_of_same_members D E (fun s => (h s).trans (g s).symm)

/-- 首段、尾段与总长度唯一决定实际拼接图。 -/
theoremₛ mc_join_unique_l (hZF) {n m k X s p q r}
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
    (fun i x => ⟨by balance [sub] , by balance [sub]⟩)

/-- 存在式真值不依赖中间拼接图：任何给定的实际拼接与补全都精确计算该真值。 -/
theoremₛ mc_truth_decode_l (hZF) {ω c X B u n a p s m k q f}
    (hω : M.IsOmega ω) (hm : M.mem m ω) (hp : M.IsSetFunctionFromTo I p m B)
    (hk : M.mem k ω) (hadd : M.IsOrdinalAddition I k n m)
    (hq) (hs : M.IsRestrictionOf I s q n)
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
theoremₛ mc_truth_env_l (hZF) {ω κ c X B u n m p s}
    (hω) (hκ : M.MemberSubset κ X) (hB : M.MemberSubset B X) (hu : M.mem u X)
    (hn : M.mem n ω) (hm : M.mem m ω) (hs : M.IsSetFunctionFromTo I s n κ)
    (hp) : ∃ f, M.IsSetFunctionFromTo I f ω X ∧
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
theoremₛ mc_family_exists_l {ω} (hω : M.IsOmega ω) (κ c X B u : M.Domain) :
    ∃ C Q S P T J A F, Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F := by
  obtain_dep ⟨C, hC⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨Q, hQ⟩ := ZF.fseq_space_exists_l I hZF hω B
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω κ
  obtainₛ P, hP := ⟪𝒫(S)⟫
  obtainₛ T, hT := ⟪C × ω⟫ using I
  obtainₛ J, hJ := ⟪T × Q⟫ using I
  have task j (hj : M.mem j J) : ∃ a n p,
      M.mem a C ∧ M.mem n ω ∧ M.mem p Q ∧ Mc_task_d I j a n p := by
    obtain_dep ⟨t, ht, p, hp, hj⟩ := (hJ j).mp hj
    obtain_dep ⟨a, ha, n, hn, ht⟩ := (hT t).mp ht
    exact_pack ⟨a, n, p, ha, hn, hp, t, ht, hj⟩
  let I₀ := I
  obtainₛ A, hA, eA := ⟪j ∈ J ↦ n ∈ ω | Mc_arity_d(j, n)⟫ using I₀
  case total =>
    intro j hj
    obtain_dep ⟨a, n, p, _, _, _, ht⟩ := task j hj
    exact ⟨n, ⟨a, p, ht⟩⟩
  case unique =>
    intro j _ n m hn hm
    obtain_dep ⟨a, p, hp⟩ := hn
    obtain_dep ⟨b, q, hq⟩ := hm
    exact (hp.unique_l I hq).2.1
  case bound =>
    intro j n hj hn
    obtain_dep ⟨a, p, hp⟩ := hn
    obtain_dep ⟨b, m, q, _, hm, _, hq⟩ := task j hj
    exact (hp.unique_l I hq).2.1.symm ▸ hm
  obtainₛ F, hF, eF := ⟪j ∈ J ↦ D ∈ P | Mc_color_d(ω, κ, c, X, B, u, S, j, D)⟫ using I₀
  case total => exact fun j _ => mc_color_exists_l I hZF ω κ c X B u S j
  case unique => exact fun j _ D E hd he => hd.unique_l I hZF.1 he
  case bound => exact fun j D _ hD => (hP D).mpr (fun s hs => ((hD s).mp hs).1)
  exact_pack ⟨C, Q, S, P, T, J, A, F, hC, hQ, hS, hP, hT, hJ,
    by balance [fn0_of_function_l] , by balance [fn0_of_function_l] ,
    eA,
    eF⟩

/-- 每个公式码、每个内部有限元数及每个参数列都实际出现在任务域中。 -/
theoremₛ Mc_family_d.index_l {ω κ c X B u C Q S P T J A F a n p}
    (h : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (ha : M.mem a C) (hn : M.mem n ω) (hp : M.mem p Q) :
    ∃ j, M.mem j J ∧ Mc_task_d I j a n p ∧ Rd_entry_d j n A := by
  obtain_dep ⟨t, ht⟩ := (I).total a n
  obtain_dep ⟨j, hj⟩ := (I).total t p
  have hd := (h.domain j).mpr ⟨t, (h.labels t).mpr ⟨a, ha, n, hn, ht⟩, p, hp, hj⟩
  exact ⟨j, hd, ⟨t, ht, hj⟩, (h.arity_spec j n).mpr ⟨hd, a, p, t, ht, hj⟩⟩

/-- 域内任务的三个输入均来自真实全池。 -/
theoremₛ Mc_family_d.task_l {ω κ c X B u C Q S P T J A F j a n p}
    (h)
    (hj : M.mem j J) (ht : Mc_task_d I j a n p) : M.mem a C ∧ M.mem n ω ∧ M.mem p Q := by
  obtain_dep ⟨t, htT, q, hq, hjq⟩ := (h.domain j).mp hj
  obtain_dep ⟨b, hb, m, hm, htm⟩ := (h.labels t).mp htT
  obtain ⟨rfl, rfl, rfl⟩ := ht.unique_l I ⟨t, htm, hjq⟩
  exact ⟨hb, hm, hq⟩

/-- 给定实际解码与该元数输入，颜色成员关系恰好是拼接后的原公式真值。 -/
theoremₛ Mc_family_d.read_l {ω κ c X B u C Q S P T J A F j a n p D s}
    (h ht) (hjD : Rd_entry_d j D F) (hs : M.IsSetFunctionFromTo I s n κ) :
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
theoremₛ Mc_family_d.bound_l {ω κ c X B u C Q S P T J A F μ}
    (hω h)
    (hμ : M.IsInfiniteCardinal I ω μ) (hB : M.CardinalLessOrEqual I B μ) :
    M.CardinalLessOrEqual I J μ := by
  obtain_dep ⟨f, hf⟩ := scode_countable_l I hZF hω h.codes
  obtain_dep ⟨g, hg⟩ := hμ.2
  have hC := ZF.exists_compositionInjection hZF I hf hg
  have hT := ZF.infinite_product_l I hZF hω hμ hC hμ.2 h.labels
  balance [ZF.infinite_product_l, ZF.fseq_bound_l, h.params, h.domain]

end YesMetaZFC.SetTheory.Internal
