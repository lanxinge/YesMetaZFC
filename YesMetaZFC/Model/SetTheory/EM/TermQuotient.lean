import YesMetaZFC.Model.SetTheory.Internal.Quotient
import YesMetaZFC.SetTheory.Collapse.RelationSequence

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
  obtain ⟨E, _, hE⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ⟨fun _ => f, fun _ => f⟩ D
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
      obtain ⟨x, _, hx⟩ := hf.2.1 s hs
      exact (kernel s s).mpr ⟨x, hx, hx⟩
    · intro s t h
      obtain ⟨x, hs, ht⟩ := (kernel s t).mp h
      exact (kernel t s).mpr ⟨x, ht, hs⟩
    · intro s t r h k
      obtain ⟨x, hs, ht⟩ := (kernel s t).mp h
      obtain ⟨y, hy, hr⟩ := (kernel t r).mp k
      have e := single t x y ht hy
      exact (kernel s r).mpr ⟨x, hs, e.symm ▸ hr⟩
  obtain ⟨q, Q, hq⟩ := qt_map_exists_l hZF D E
  obtain ⟨v, hv, commute, _⟩ := qt_descend_l hZF hq.function
    (fun B hB => (hq.range B).mp hB) hf (by
      intro s t B x y hs ht hx hy
      obtain ⟨z, hz, hz'⟩ := (kernel s t).mp ((hq.kernel_l hZF.1 eqv hs ht).mp rfl)
      exact (single s x z hx hz).trans (single t z y hz' hy))
  have vsingle := (fn0_function_l (ZF.modelsKP hZF) hv).1.2
  have repr B x (hx : Rd_entry_d B x v) : ∃ t, Rd_entry_d t B q ∧ Rd_entry_d t x f := by
    obtain ⟨t, ht⟩ := (hq.range B).mp (hv.bound_l hx).1
    obtain ⟨y, _, hy⟩ := hf.2.1 t (hq.function.bound_l ht).1
    have e := vsingle B y x (commute t B y ht hy) hx
    exact ⟨t, ht, e ▸ hy⟩
  have inj B C x (hB : Rd_entry_d B x v) (hC : Rd_entry_d C x v) : B = C := by
    obtain ⟨s, hs, hx⟩ := repr B x hB
    obtain ⟨t, ht, hy⟩ := repr C x hC
    exact (hq.kernel_l hZF.1 eqv hs ht).mpr ((kernel s t).mpr ⟨x, hx, hy⟩)
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.existsE
    (.conj (rd_entry_m (.bound 3) (.bound 1) (.bound 4))
      (.conj (rd_entry_m (.bound 2) .newest (.bound 4))
        (rd_entry_m (.bound 1) .newest (.bound 5))))) }
  let ρ : Env M 2 := ⟨Fin.cases v (fun _ => R), fun _ => v⟩
  obtain ⟨S, hS, spec⟩ := ZF.exists_setRelationOn_of_denote hZF I ψ ρ Q
  have sat B C : ψ.denote ρ B C ↔
      ∃ x y, Rd_entry_d B x v ∧ Rd_entry_d C y v ∧ Rd_entry_d x y R := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry_sat_l hZF.1]; rfl
  refine ⟨E, q, Q, v, S, kernel, eqv, hq, hv, commute, inj, ?_, ?_⟩
  · intro p hp
    obtain ⟨B, C, hBC⟩ := hS.1 p hp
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
  obtain ⟨H, range⟩ := ZF.exists_range_of_setFunction hZF I ff.1 ff.2.1
  have inside B x (hx : Rd_entry_d B x v) : M.mem x H := by
    obtain ⟨t, ht⟩ := (h.classes.range B).mp (h.values.bound_l hx).1
    obtain ⟨y, _, hy⟩ := hf.2.1 t (h.classes.function.bound_l ht).1
    have e := vf.1.2 B y x (h.commute t B y ht hy) hx
    exact (range x).mpr ⟨t, e ▸ hy⟩
  refine ⟨H, h.values.retarget_l inside, range, ?_⟩
  intro x hx
  obtain ⟨t, ht⟩ := (range x).mp hx
  obtain ⟨B, hB, htB⟩ := h.classes.function.2.1 t (hf.bound_l ht).1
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
      obtain ⟨y, hy, hCy⟩ := h.values.2.1 C.val C.property
      exact ih ⟨y, hy⟩ ((h.atoms C.val B.val y x.val hCy hB).mp hCB) C hCy
  constructor
  intro B
  obtain ⟨x, hx, hBx⟩ := h.values.2.1 B.val B.property
  exact lift ⟨x, hx⟩ (hw.apply ⟨x, hx⟩) B hBx

end Et_quotient_d

end YesMetaZFC.SetTheory.Internal
