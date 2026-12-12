import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallPart
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel

/-! # 小传递容器产生的 KP 模型

令 θ 为 κ 的 Hartogs 数。层中具有大小不超过 κ 的传递容器的集合构成
传递 KP 模型。它含 θ 以下每个序数，成员归纳由背景的正则性给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ θ F b B H : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_part_d
variable (p : Ra_part_d k κ B H) (h : Ra_high_d k κ F b B) (next : M.IsHartogsNumber I θ κ)
  (tb : M.mem θ B)
include p h next tb

theorem ordinal_l : M.MemberSubset θ H := by
  intro a at'
  have ab := ja_value_trans_l K h.level θ tb a at'
  have oa := next.1.mem at'
  exact (p a).mpr ⟨ab, a, ab, oa.transitive, (next.2 a oa).mp at', fun _ q => q⟩

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
include hw inf

theorem model_l (ne : Nonempty {x // M.mem x H}) : (rt_model_l H ne).Models KPi := by
  let N := rt_model_l H ne
  let e : N.Domain → M.Domain := Subtype.val
  have cl := (ja_value_closed_l K h.limit.1 h.level).1
  have tr := p.trans_l C (ja_value_trans_l K h.level)
  have ext := rt_model_ext_l Z.1 tr ne
  have same (x y : N.Domain) : (∀ z, N.mem z x ↔ N.mem z y) ↔ x.val = y.val :=
    ⟨fun q => congrArg e (ext.eq_of_same_members x y q), fun q =>
      (show x = y from Subtype.ext q) ▸ fun _ => Iff.rfl⟩
  have wh := p.ordinal_l C h next tb ω ((next.2 ω (hw.isOrdinal k)).mpr inf.2)
  have sub : M.MemberSubset H B := fun x hx => ((p x).mp hx).1
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (ρ : Env N n) :=
    delta0_image_l (M := N) (N := M) e (fun _ _ q => Subtype.ext q) (rt_model_full_l tr ne) d ρ
  apply rt_model_kpi_l Z tr ne
  refine ⟨ext, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  | emptySet =>
    obtain_dep ⟨o, zero, ow⟩ := hw.1.1
    exact (Axioms.satisfies_emptySet_iff f).mpr ⟨⟨o, tr ω wh o ow⟩, fun x => zero x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain_dep ⟨z, zh, pair⟩ := p.pair_l C hw inf h x.property y.property
    exact ⟨⟨z, zh⟩, fun v => (pair v.val).trans (or_congr (same v x).symm (same v y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtain_dep ⟨xb, T, tb', tt, tk, xt⟩ := (p x.val).mp x.property
    obtain_dep ⟨U, ub, un⟩ := cl.exists_l k .union xb xb xb
    have ut : M.MemberSubset U T := by
      intro y uy
      obtain_dep ⟨z, zx, yz⟩ := (un y).mp uy
      balance [tt, xt]
    refine ⟨⟨U, (p U).mpr ⟨ub, T, tb', tt, tk, ut⟩⟩, fun y => (un y.val).trans ⟨?_, ?_⟩⟩
    · rintro ⟨z, zx, yz⟩
      exact ⟨⟨z, tr x.val x.property z zx⟩, zx, yz⟩
    · rintro ⟨z, zx, yz⟩
      exact ⟨z.val, zx, yz⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    rintro x ⟨z, zx⟩
    obtain_dep ⟨y, yx, min⟩ := KP.mem_minimal_exists_d k (set := x.val) ⟨z.val, zx⟩
    exact ⟨⟨y, tr x.val x.property y yx⟩, yx, fun v hv => min v.val hv⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    refine ⟨⟨ω, wh⟩, ?_, fun x hx => ?_⟩
    · obtain_dep ⟨o, zero, ow⟩ := hw.1.1
      exact ⟨⟨o, tr ω wh o ow⟩, fun y => zero y.val, ow⟩
    · obtain_dep ⟨s, succ, sw⟩ := hw.1.2 x.val hx
      refine ⟨⟨s, tr ω wh s sw⟩, fun y => (succ y.val).trans (or_congr_right ?_), sw⟩
      exact ⟨fun q z => q z.val, fun q => (same y x).mp q ▸ fun _ => Iff.rfl⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro v
    let ρ : Env N _ := ⟨v, f⟩
    apply (Axioms.Schema.separation_sat_iff_d ρ φ.toUnarySchema).mpr
    intro x
    obtain_dep ⟨Y, yb, cut⟩ := ja_separation_l Z h.limit.1 h.level (sub x.val x.property) φ
      (image_env_l (M := N) (N := M) e ρ) (fun i => sub _ (ρ.bound i).property)
    have yh := p.subset_l C x.property yb (fun z hz => ((cut z).mp hz).1)
    refine ⟨⟨Y, yh⟩, fun z => (cut z.val).trans (and_congr_right fun _ => ?_)⟩
    have abs := delta φ.delta0 (ρ.push z)
    rw [image_env_push_l (M := N) (N := M) e ρ z] at abs
    simpa only [UnarySchema.denote_iff] using abs.symm
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro v
    let ρ : Env N _ := ⟨v, f⟩
    let η := image_env_l (M := N) (N := M) e ρ
    apply (Axioms.Schema.collection_sat_iff_d ρ φ.toBinarySchema).mpr
    intro x total
    have sat (y z : N.Domain) :
        φ.toBinarySchema.denote ρ y z ↔ φ.toBinarySchema.denote η y.val z.val := by
      have abs := delta φ.delta0 ((ρ.push y).push z)
      rw [image_env_push_l (M := N) (N := M) e (ρ.push y) z, image_env_push_l (M := N) (N := M) e ρ y] at abs
      simpa only [BinarySchema.denote_iff] using abs
    obtain_dep ⟨Y, yh, cover⟩ := p.collect_l C hw inf h next tb x.property φ η
      (fun i => sub _ (ρ.bound i).property) (by
        intro y yx
        let u : N.Domain := ⟨y, tr x.val x.property y yx⟩
        obtain_dep ⟨z, hz⟩ := total u yx
        exact ⟨z.val, z.property, (sat u z).mp hz⟩)
    refine ⟨⟨Y, yh⟩, fun y yx => ?_⟩
    obtain_dep ⟨z, zy, val⟩ := cover y.val yx
    exact ⟨⟨z, tr Y yh z zy⟩, zy, (sat y ⟨z, tr Y yh z zy⟩).mpr val⟩

end Ra_part_d

end YesMetaZFC.SetTheory.InnerModel
