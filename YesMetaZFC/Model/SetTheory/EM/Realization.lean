import YesMetaZFC.Model.SetTheory.Internal.Quotient
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolem
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.CountableChain

section _merged_0_TermQuotient
/-! # 实际取值图的项商

从模型内部已有的取值图构造值相等关系、等价类集合及商上的关系。
取值图唯一下降且单射，原关系被双向保持。全部对象由分离和替换产生，
不选择商代表。内部良基性与外部良基性分别证明，不把二者混同。
EM 的具体弱 Skolem 取值图由 `Realization` 中的公式构造提供。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

structure Et_quotient_d (D f X R E q Q v S : M.Domain) : Prop where
  kernel : ∀ s t, Rd_entry_d s t E ↔ ∃ x, Rd_entry_d s x f ∧ Rd_entry_d t x f
  equivalence : Qt_equiv_d D E
  classes : Qt_map_d D E q Q
  values : Fn0_d Q X v
  commute : ∀ t B x, Rd_entry_d t B q → Rd_entry_d t x f → Rd_entry_d B x v
  injective : ∀ B C x, Rd_entry_d B x v → Rd_entry_d C x v → B = C
  relation : ∀ p, M.mem p S → ∃ B, M.mem B Q ∧ ∃ C, M.mem C Q ∧ KPair_d M p B C
  atoms : ∀ B C x y, Rd_entry_d B x v → Rd_entry_d C y v →
    (Rd_entry_d B C S ↔ Rd_entry_d x y R)

/-- 值相等商及其取值图由实际内部函数直接构造。 -/
theorem et_quotient_exists_l (hZF : M.Models ZF) {D f X : M.Domain}
    (hf : Fn0_d D X f) (R : M.Domain) :
    ∃ E q Q v S, Et_quotient_d D f X R E q Q v S := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have single := (fn0_function_l (ZF.modelsKP hZF) hf).1.2
  let φ : BinarySchema 1 := { code := closedₛ .existsE (.conj (rd_entry_m (.bound 2) .newest (.bound 3))
      (rd_entry_m (.bound 1) .newest (.bound 3))) }
  obtain_dep ⟨E, _, hE⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ⟨fun _ => f, fun _ => f⟩ D
  have kernel s t : Rd_entry_d s t E ↔ ∃ x, Rd_entry_d s x f ∧ Rd_entry_d t x f := by
    have sat : φ.denote (⟨fun _ => f, fun _ => f⟩ : Env M 1) s t ↔
        ∃ x, Rd_entry_d s x f ∧ Rd_entry_d t x f := by
      simp only [φ, schema_eval, Formula.satisfies_exists_iff,
        Formula.satisfies_conj_iff, rd_entry_sat_l hZF.1]; rfl
    change M.PairMember I s t E ↔ _
    rw [hE s t, sat]
    exact ⟨fun h => h.2.2, fun ⟨x, hs, ht⟩ => ⟨(hf.bound_l hs).1, (hf.bound_l ht).1, x, hs, ht⟩⟩
  have eqv : Qt_equiv_d D E := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain_dep ⟨x, _, hx⟩ := hf.2.1 s hs
      exact (kernel s s).mpr ⟨x, hx, hx⟩
    · intro s t h
      obtain_dep ⟨x, hs, ht⟩ := (kernel s t).mp h
      exact (kernel t s).mpr ⟨x, ht, hs⟩
    · intro s t r h k
      obtain_dep ⟨x, hs, ht⟩ := (kernel s t).mp h
      obtain_dep ⟨y, hy, hr⟩ := (kernel t r).mp k
      have e := single t x y ht hy
      exact (kernel s r).mpr ⟨x, hs, e.symm ▸ hr⟩
  obtain_dep ⟨q, Q, hq⟩ := qt_map_exists_l hZF D E
  obtain_dep ⟨v, hv, commute, _⟩ := qt_descend_l hZF hq.function
    (fun B hB => (hq.range B).mp hB) hf (by
      intro s t B x y hs ht hx hy
      obtain_dep ⟨z, hz, hz'⟩ := (kernel s t).mp ((hq.kernel_l hZF.1 eqv hs ht).mp rfl)
      exact (single s x z hx hz).trans (single t z y hz' hy))
  have vsingle := (fn0_function_l (ZF.modelsKP hZF) hv).1.2
  have repr B x (hx : Rd_entry_d B x v) : ∃ t, Rd_entry_d t B q ∧ Rd_entry_d t x f := by
    obtain_dep ⟨t, ht⟩ := (hq.range B).mp (hv.bound_l hx).1
    obtain_dep ⟨y, _, hy⟩ := hf.2.1 t (hq.function.bound_l ht).1
    have e := vsingle B y x (commute t B y ht hy) hx
    exact ⟨t, ht, e ▸ hy⟩
  have inj B C x (hB : Rd_entry_d B x v) (hC : Rd_entry_d C x v) : B = C := by
    obtain_dep ⟨s, hs, hx⟩ := repr B x hB
    obtain_dep ⟨t, ht, hy⟩ := repr C x hC
    exact (hq.kernel_l hZF.1 eqv hs ht).mpr ((kernel s t).mpr ⟨x, hx, hy⟩)
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.existsE
    (.conj (rd_entry_m (.bound 3) (.bound 1) (.bound 4))
      (.conj (rd_entry_m (.bound 2) .newest (.bound 4))
        (rd_entry_m (.bound 1) .newest (.bound 5))))) }
  let ρ : Env M 2 := ⟨Fin.cases v (fun _ => R), fun _ => v⟩
  obtain_dep ⟨S, hS, spec⟩ := ZF.exists_setRelationOn_of_denote hZF I ψ ρ Q
  have sat B C : ψ.denote ρ B C ↔
      ∃ x y, Rd_entry_d B x v ∧ Rd_entry_d C y v ∧ Rd_entry_d x y R := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry_sat_l hZF.1]; rfl
  refine_pack ⟨E, q, Q, v, S, kernel, eqv, hq, hv, commute, inj, ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨B, C, hBC⟩ := hS.1 p hp
    have hs := (spec B C).mp ⟨p, hBC, hp⟩
    exact ⟨B, hs.1, C, hs.2.1, hBC⟩
  · intro B C x y hx hy
    change M.PairMember I B C S ↔ _
    rw [spec B C, sat]
    constructor
    · rintro ⟨_, _, a, b, ha, hb, hab⟩
      have ex := vsingle B a x ha hx
      have ey := vsingle C b y hb hy
      exact ex ▸ ey ▸ hab
    · exact fun h => ⟨(hv.bound_l hx).1, (hv.bound_l hy).1, x, y, hx, hy, h⟩

namespace Et_quotient_d
variable {D f X R E q Q v S : M.Domain}

/-- 商的像恰是原取值图的值域；不把满射到值域误写成满射到整个目标 X。 -/
theorem range_l (hZF : M.Models ZF) (h : Et_quotient_d D f X R E q Q v S)
    (hf : Fn0_d D X f) : ∃ H, Fn0_d Q H v ∧
      (∀ x, M.mem x H ↔ ∃ t, Rd_entry_d t x f) ∧
      ∀ x, M.mem x H → ∃ B, M.mem B Q ∧ Rd_entry_d B x v := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have ff := fn0_function_l (ZF.modelsKP hZF) hf
  have vf := fn0_function_l (ZF.modelsKP hZF) h.values
  obtain_dep ⟨H, range⟩ := ZF.exists_range_of_setFunction hZF I ff.1 ff.2.1
  have inside B x (hx : Rd_entry_d B x v) : M.mem x H := by
    obtain_dep ⟨t, ht⟩ := (h.classes.range B).mp (h.values.bound_l hx).1
    obtain_dep ⟨y, _, hy⟩ := hf.2.1 t (h.classes.function.bound_l ht).1
    have e := vf.1.2 B y x (h.commute t B y ht hy) hx
    exact (range x).mpr ⟨t, e ▸ hy⟩
  refine ⟨H, h.values.retarget_l inside, range, ?_⟩
  intro x hx
  obtain_dep ⟨t, ht⟩ := (range x).mp hx
  obtain_dep ⟨B, hB, htB⟩ := h.classes.function.2.1 t (hf.bound_l ht).1
  exact ⟨B, hB, h.commute t B x htB ht⟩

/-- 模型内部的良基性通过已构造取值图回拉。 -/
theorem wf_l (hZF : M.Models ZF) (h : Et_quotient_d D f X R E q Q v S)
    (hw : Wf_rel_d X R) : Wf_rel_d Q S :=
  wf_of_map_l hZF hw h.values (fun B C x y hBC hx hy => (h.atoms B C x y hx hy).mp hBC)

/-- 外部良基性直接沿原关系回拉；不由内部 Foundation 推出。 -/
theorem external_wf_l (h : Et_quotient_d D f X R E q Q v S)
    (hw : _root_.WellFounded (fun a b : {x : M.Domain // M.mem x X} => Rd_entry_d a.val b.val R)) :
    _root_.WellFounded (fun a b : {x : M.Domain // M.mem x Q} => Rd_entry_d a.val b.val S) := by
  have lift (x : {x : M.Domain // M.mem x X}) (hx : Acc (fun a b => Rd_entry_d a.val b.val R) x) :
      ∀ B : {x : M.Domain // M.mem x Q}, Rd_entry_d B.val x.val v →
        Acc (fun a b => Rd_entry_d a.val b.val S) B := by
    induction hx with
    | intro x hx ih =>
      intro B hB
      constructor
      intro C hCB
      obtain_dep ⟨y, hy, hCy⟩ := h.values.2.1 C.val C.property
      exact ih ⟨y, hy⟩ ((h.atoms C.val B.val y x.val hCy hB).mp hCB) C hCy
  constructor
  intro B
  obtain_dep ⟨x, hx, hBx⟩ := h.values.2.1 B.val B.property
  exact lift ⟨x, hx⟩ (hw.apply ⟨x, hx⟩) B hBx

end Et_quotient_d

end YesMetaZFC.SetTheory.Internal
end _merged_0_TermQuotient

section _merged_1_Realization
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
  obtain_dep ⟨C, P, T, A, K, w⟩ := wsk_exists_l I hZF hω c hu
  obtain_dep ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω B
  obtain_dep ⟨D, hD⟩ := ZF.exists_cartesianProduct hZF I T S
  have sub : M.MemberSubset D A := by
    intro p hp
    obtain_dep ⟨t, ht, s, hs, code⟩ := (hD p).mp hp
    obtain_dep ⟨n, hn, fn⟩ := (hS s).mp hs
    exact (w.domain p).mpr ⟨t, ht, s, (w.params s).mpr ⟨n, hn, fn.mono_target_l I hB⟩, code⟩
  obtain_dep ⟨f, hf⟩ := ZF.exists_restriction hZF I K D
  refine_pack ⟨C, T, S, D, f, hu, hB, w.codes, w.labels, hS, hD,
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
  obtain_dep ⟨C, T, S, D, f, h⟩ := et_flat_exists_l (kp_pair_l (ZF.modelsKP hZF)) hZF hω c hu hB
  obtain_dep ⟨E, q, Q, v, P, quotient⟩ := et_quotient_exists_l hZF (fn0_of_function_l (ZF.modelsKP hZF) h.graph) R
  exact_pack ⟨C, T, S, D, f, E, q, Q, v, P, h, quotient⟩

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
  obtain_dep ⟨c, R, hc, hr⟩ := smdl_membership_l I hZF (X := X) ⟨u, hB u hu⟩
  obtain_dep ⟨C, T, S, D, f, E, q, Q, v, P, terms, quotient⟩ := et_realized_exists_l hZF hω c R (hB u hu) hB
  have wf : Wf_rel_d X R := by
    intro Y _ hn
    obtain_dep ⟨a, ha, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) hn
    exact ⟨a, ha, fun b hb hba => minimal b hb ((hr b a).mp hba).2.2⟩
  refine_pack ⟨c, R, C, T, S, D, f, E, q, Q, v, P, ⟨hc, hr⟩, terms, quotient, quotient.wf_l hZF wf, ?_⟩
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
end _merged_1_Realization
