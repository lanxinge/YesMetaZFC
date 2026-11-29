import YesMetaZFC.Model.SetTheory.EM.TermQuotient
import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolem
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.CountableChain

/-! # 有限参数弱 Skolem 项的实际实现

项域由全部内部公式码、输出变量编号及种子集的有限序列实际构造。
唯一性始终在完整目标载体 X 中判断，再限制输入参数；不能把目标 X 换成种子 B。
本层证明平坦项的实际取值、值相等商和外部良基性。它尚不把所得商识别为
给定不可分辨元蓝图的 Γ(B_N,α)，该识别还需要蓝图与取值的有限支撑真值比较。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 默认值属于解释载体。显式输入只有公式码、输出变量和有限种子参数。 -/
structure Et_flat_d (ω c X u B C T S D f : M.Domain) : Prop where
  point : M.mem u X
  subset : M.MemberSubset B X
  codes : Scode_d I ω C
  labels : M.IsCartesianProduct I T C ω
  params : Fseq_space_d I ω B S
  domain : M.IsCartesianProduct I D T S
  graph : M.IsSetFunctionFromTo I f D X
  values : ∀ t x, M.PairMember I t x f ↔ M.mem t D ∧ Wsk_choice_d I ω c X u t x

/-- 从实际公式池构造参数受限的取值图，不接收预先给定的解释映射。 -/
theorem et_flat_exists_l (hZF : M.Models ZF) {ω X u B : M.Domain} (hω : M.IsOmega ω)
    (c : M.Domain) (hu : M.mem u X) (hB : M.MemberSubset B X) :
    ∃ C T S D f, Et_flat_d I ω c X u B C T S D f := by
  obtain ⟨C, P, T, A, K, w⟩ := wsk_exists_l I hZF hω c hu
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω B
  obtain ⟨D, hD⟩ := ZF.exists_cartesianProduct hZF I T S
  have sub : M.MemberSubset D A := by
    intro p hp
    obtain ⟨t, ht, s, hs, code⟩ := (hD p).mp hp
    obtain ⟨n, hn, fn⟩ := (hS s).mp hs
    exact (w.domain p).mpr ⟨t, ht, s, (w.params s).mpr ⟨n, hn, fn.mono_target_l I hB⟩, code⟩
  obtain ⟨f, hf⟩ := ZF.exists_restriction hZF I K D
  refine ⟨C, T, S, D, f, hu, hB, w.codes, w.labels, hS, hD,
    hf.isSetFunctionFromTo w.graph sub, ?_⟩
  intro t x
  exact (hf.2 t x).trans ((and_congr_right fun ht => w.spec t x).trans
    ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sub t h.1, h.2⟩⟩)

/-- 商确实由当前结构的公式取值生成；良基性分别作为可调用的结论给出。 -/
theorem et_realized_exists_l (hZF : M.Models ZF) {ω X u B : M.Domain}
    (hω : M.IsOmega ω) (c R : M.Domain) (hu : M.mem u X) (hB : M.MemberSubset B X) :
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ C T S D f E q Q v P,
      Et_flat_d I ω c X u B C T S D f ∧ Et_quotient_d D f X R E q Q v P := by
  obtain ⟨C, T, S, D, f, h⟩ := et_flat_exists_l (kp_pair_l (ZF.modelsKP hZF)) hZF hω c hu hB
  obtain ⟨E, q, Q, v, P, quotient⟩ := et_quotient_exists_l hZF (fn0_of_function_l (ZF.modelsKP hZF) h.graph) R
  exact ⟨C, T, S, D, f, E, q, Q, v, P, h, quotient⟩

omit I in
/-- 实际成员结构给出不额外假设目标内部良基性的实例。 -/
theorem et_membership_exists_l (hZF : M.Models ZF) {ω X u B : M.Domain}
    (hω : M.IsOmega ω) (hu : M.mem u B) (hB : M.MemberSubset B X) :
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ c R C T S D f E q Q v P,
      Smem_d I c X R ∧ Et_flat_d I ω c X u B C T S D f ∧
      Et_quotient_d D f X R E q Q v P ∧ Wf_rel_d Q P ∧
      (_root_.WellFounded M.mem →
        _root_.WellFounded (fun a b : {x : M.Domain // M.mem x Q} => Rd_entry_d a.val b.val P)) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨c, R, hc, hr⟩ := smdl_membership_l I hZF (X := X) ⟨u, hB u hu⟩
  obtain ⟨C, T, S, D, f, E, q, Q, v, P, terms, quotient⟩ := et_realized_exists_l hZF hω c R (hB u hu) hB
  have wf : Wf_rel_d X R := by
    intro Y _ hn
    obtain ⟨a, ha, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) hn
    exact ⟨a, ha, fun b hb hba => minimal b hb ((hr b a).mp hba).2.2⟩
  refine ⟨c, R, C, T, S, D, f, E, q, Q, v, P, ⟨hc, hr⟩, terms, quotient, quotient.wf_l hZF wf, ?_⟩
  intro hw
  apply quotient.external_wf_l
  have lift (x : M.Domain) (hx : Acc M.mem x) :
      ∀ h : M.mem x X, Acc (fun a b : {x : M.Domain // M.mem x X} => Rd_entry_d a.val b.val R) ⟨x, h⟩ := by
    induction hx with
    | intro x hx ih =>
      intro h
      constructor
      intro a ha
      exact ih a.val ((hr a.val x).mp ha).2.2 a.property
  exact ⟨fun a => lift a.val (hw.apply a.val) a.property⟩

end YesMetaZFC.SetTheory.Internal
