import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGCH
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 核心模型的覆盖与第一个反例

覆盖集属于 K，大小由背景中的单射图控制。若覆盖失败，把定义域压到
最小序数 τ。此时 K 中任何覆盖原集的集合都不能在 K 内单射到 τ 以下。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ τ X A : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_cover_d / dj_cover_m (ω μ X) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ Y, Dj_core_d(ω,Y) ∧ X ⊆ Y ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,μ)⟫

variable (k : M.Models KP) in
set_predicate Dj_uncovered_d / dj_uncovered_m (ω μ τ) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ X, X ⊆ τ ∧ Formula.satisfies_cardinalLessOrEqual_iff(X,μ) ∧ ¬ Dj_cover_d(ω,μ,X)⟫

structure Dj_failure_d (k : M.Models KP) (ω μ τ X : M.Domain) : Prop where
  ordinal : M.IsOrdinal τ
  sub : M.MemberSubset X τ
  size : M.CardinalLessOrEqual (kp_pair_l k) X μ
  bad : ¬ Dj_cover_d k ω μ X
  prior : ∀ α, M.mem α τ → ∀ Y, M.MemberSubset Y α → M.CardinalLessOrEqual (kp_pair_l k) Y μ →
    Dj_cover_d k ω μ Y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω

theorem dj_first_failure_l {a : M.Domain} (oa : M.IsOrdinal a) (h : Dj_uncovered_d k ω μ a) :
    ∃ τ X, Dj_failure_d k ω μ τ X := by
  let η : Env M 2 := ⟨Fin.cases ω (fun _ => μ), fun _ => ω⟩
  let φ : UnarySchema 2 := ⟨closedₛ dj_uncovered_m (.bound 1) (.bound 2) .newest⟩
  have sat b : φ.denote η b ↔ Dj_uncovered_d k ω μ b := readₛ dj_uncovered_sat_l k ..
  obtain_dep ⟨b, ob, hb, min⟩ := ZF.ordinal_min_l Z φ η oa ((sat a).mpr h)
  obtain_dep ⟨Y, sub, size, bad⟩ := (sat b).mp hb
  exact ⟨b, Y, ob, sub, size, bad, fun α ab X xa hX => Classical.byContradiction fun no =>
    min α ab ((sat α).mpr ⟨X, xa, hX, no⟩)⟩

theorem Dj_cover_d.shrink_l (hw : M.IsOmega ω) (cov : Dj_cover_d k ω μ X)
    (ha : Dj_core_d k ω A) (xa : M.MemberSubset X A) :
    ∃ Y, Dj_core_d k ω Y ∧ M.MemberSubset X Y ∧ M.MemberSubset Y A ∧ M.CardinalLessOrEqual I Y μ := by
  obtain_dep ⟨T, ht, xt, f, tf⟩ := cov
  let t : D.Domain := ⟨T, ht⟩
  let a : D.Domain := ⟨A, ha⟩
  obtain_dep ⟨Y, cut⟩ := KP.intersection_exists_d (ZF.modelsKP (dj_core_zf_l Z hw)) t a
  have read x : M.mem x Y.val ↔ M.mem x T ∧ M.mem x A := by
    constructor
    · exact fun h => (cut ⟨x, Y.property.transitive_l Z h⟩).mp h
    · exact fun h => (cut ⟨x, ht.transitive_l Z h.1⟩).mpr h
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((read x).mp hx).1)
  exact ⟨Y.val, Y.property, fun x hx => (read x).mpr ⟨xt x hx, xa x hx⟩,
    fun x hx => ((read x).mp hx).2, ZF.exists_compositionInjection Z I inc tf⟩

namespace Dj_failure_d
variable (hw : M.IsOmega ω) (om : M.IsOrdinal μ) (h : Dj_failure_d k ω μ τ X)
include h

include hw om in
/-- 大小由 K 内部计算的最小性。先把 X 的像放到较小的序数上，取覆盖后
    在 K 中按原图取逆像。第二次的大小界仍在背景中计算。 -/
theorem no_short_l {Y α f : M.Domain} (hy : Dj_core_d k ω Y) (xy : M.MemberSubset X Y)
    (at' : M.mem α τ) (hf : Dj_core_d k ω f) (inj : M.IsSetInjectionFromTo I f Y α) : False := by
  obtain_dep ⟨g, res⟩ := ZF.exists_restriction Z I f X
  have fg := res.isSetFunctionFromTo inj.1 xy
  obtain_dep ⟨A, ran⟩ := ZF.exists_range_of_setFunction Z I fg.1 fg.2.1
  have ga : M.IsSetFunctionFromTo I g X A :=
    ⟨fg.1, fg.2.1, fun x hx => ((fg.2.1 x).mp hx).imp fun y h => ⟨(ran y).mpr ⟨x, h⟩, h⟩⟩
  have size := ZF.ordinal_image_bound_l I Z om h.size ga
    (fun y hy => ((ran y).mp hy).imp fun x r => ⟨ga.input_mem_of_pairMember r, r⟩)
  have sub : M.MemberSubset A α := fun y hy =>
    ((ran y).mp hy).elim fun _ r => fg.output_mem_of_pairMember r
  obtain_dep ⟨T, ht, inc, _, small⟩ := h.prior α at' A sub size
  let W := dj_core_zf_l Z hw
  let F : D.Domain := ⟨f, hf⟩
  let t : D.Domain := ⟨T, ht⟩
  let y : D.Domain := ⟨Y, hy⟩
  let η : Env D 2 := ⟨Fin.cases F (fun _ => t), fun _ => t⟩
  let φ : UnarySchema 2 := ⟨closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2))⟩
  obtain_dep ⟨Q, sep⟩ := ZF.separation_exists_d W φ η y
  have test (x : D.Domain) : D.mem x Q ↔ D.mem x y ∧ ∃ b, D.mem b t ∧ Rd_entry_d x b F := by
    simp only [sep, φ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l W.1]
    rfl
  let e : D.Domain → M.Domain := Subtype.val
  have edge (a b : D.Domain) : Rd_entry_d a b F ↔ Rd_entry_d a.val b.val f :=
    image_entry_iff_l e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z)
      (KP.exists_pair (ZF.modelsKP W)) Z.1 a b F
  have qy : M.MemberSubset Q.val Y := fun x hx => ((test ⟨x, Q.property.transitive_l Z hx⟩).mp hx).1
  have xq : M.MemberSubset X Q.val := by
    intro x hx
    obtain_dep ⟨b, ba, xb⟩ := ga.2.2 x hx
    let a : D.Domain := ⟨x, hy.transitive_l Z (xy x hx)⟩
    let v : D.Domain := ⟨b, ht.transitive_l Z (inc b ba)⟩
    exact (test a).mpr ⟨xy x hx, v, inc b ba, (edge a v).mpr ((res.2 x b).mp xb).2⟩
  obtain_dep ⟨p, part⟩ := ZF.exists_restriction Z I f Q.val
  have fp := part.isSetFunctionFromTo inj.1 qy
  have qt : M.IsSetInjectionFromTo I p Q.val T := by
    refine ⟨⟨fp.1, fp.2.1, ?_⟩, fun x y z xz yz =>
      inj.2 x y z ((part.2 x z).mp xz).2 ((part.2 y z).mp yz).2⟩
    intro x hx
    let a : D.Domain := ⟨x, Q.property.transitive_l Z hx⟩
    obtain_dep ⟨_, b, bt, ab⟩ := (test a).mp hx
    exact ⟨b.val, bt, (part.2 x b.val).mpr ⟨hx, (edge a b).mp ab⟩⟩
  exact h.bad ⟨Q.val, Q.property, xq, ZF.exists_compositionInjection Z I qt small⟩

include hw om in
theorem cardinal_l : D.IsCardinal (kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw)))
    ⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩ := by
  let W := dj_core_zf_l Z hw
  have inner := dj_core_inner_l Z ω
  let a : D.Domain := ⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) k Subtype.val inner.inj inner.full (a := a)).mpr h.ordinal
  refine ⟨oa, ?_⟩
  intro d dt bij
  obtain_dep ⟨f, fe⟩ := bij.symm W (kp_pair_l (ZF.modelsKP W))
  exact h.no_short_l Z hw om a.property h.sub dt f.property
    (KP.kp_injection_image_l (ZF.modelsKP W) k Subtype.val inner.inj inner.full fe.1)

end Dj_failure_d

end YesMetaZFC.SetTheory.InnerModel
