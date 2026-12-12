import YesMetaZFC.SetTheory.InnerModel.RankClass
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank

/-! # 秩切片封闭的传递类满足 ZF

用一个极限秩段容纳反射集。基本运算保持这个秩段，也保持类，
因此在两者的交内可以构造有界真值表，再由反射得到任意公式的分离。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {Z : M.Models ZF} {P : M.Domain → Prop}
    {ord : ∀ a, M.IsOrdinal a → P a}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "N" => rc_model_l Z P ord

namespace Rc_def_d
variable {A : M.Domain} {χ : UnarySchema 1} (rc : Rc_def_d (N := N) Z Subtype.val A χ)
    (cl : ∀ g a b c, P a → P b → P c → ∀ y, Rd_fun_d g a b c y → P y)
include rc

private theorem sub_trans_l {x y} (hx : P x) (hy : M.mem y x) : P y := by
  obtain ⟨t, _, eq⟩ := (rc.full ⟨x, hx⟩ y).mp hy
  exact eq ▸ t.property

include cl

private theorem bounded_l {n} (φ : Delta0UnarySchema n) (ρ : Env N n) (X : N.Domain) :
    ∃ Y : N.Domain, ∀ x, N.mem x Y ↔ N.mem x X ∧ φ.toUnarySchema.denote ρ x := by
  obtain_dep ⟨U, tr, inside, _⟩ := rc.reflection_l [] (ρ.push X).bound
  obtain_dep ⟨ω, hw⟩ := ZF.exists_omega Z
  obtain_dep ⟨δ, V, hv, lim, uv, _⟩ := ZF.lr_closed_layer_l I Z hw [] U.val
  obtain_dep ⟨C, cut⟩ := rc.cut δ V hv
  have read x : M.mem x C.val ↔ M.mem x V ∧ P x := by
    refine ⟨fun h => ?_, fun ⟨xv, hx⟩ => (cut ⟨x, hx⟩).mpr xv⟩
    exact ⟨(cut ⟨x, rc.sub_trans_l C.property h⟩).mp h, rc.sub_trans_l C.property h⟩
  have tc : M.TransitiveSet C.val := fun x hx y hy => (read y).mpr
    ⟨v_transitive_l I hv x ((read x).mp hx).1 y hy, rc.sub_trans_l ((read x).mp hx).2 hy⟩
  have closed : Rd_closed_d C.val := by
    intro g a b c ha hb hc y val
    obtain ⟨av, ap⟩ := (read a).mp ha
    obtain ⟨bv, bp⟩ := (read b).mp hb
    obtain ⟨cv, cp⟩ := (read c).mp hc
    exact (read y).mpr ⟨rd_v_limit_closed_l Z lim hv g a b c av bv cv y val, cl g a b c ap bp cp y val⟩
  have tu : M.TransitiveSet U.val := fun x hx y hy =>
    tr ⟨x, rc.sub_trans_l U.property hx⟩ hx ⟨y, rc.sub_trans_l (rc.sub_trans_l U.property hx) hy⟩ hy
  let η := image_env_l (N := M) Subtype.val ρ
  obtain_dep ⟨Y, hy, sep⟩ := rd_separation_l k closed tc ((read _).mpr ⟨uv, U.property⟩)
    tu φ η (fun i => inside i.succ) (X := X.val) (inside 0)
  refine ⟨⟨Y, ((read Y).mp hy).2⟩, fun x => (sep x.val).trans (and_congr_right fun _ => ?_)⟩
  have test := delta0_image_l (M := N) (N := M) Subtype.val rc.inj rc.full φ.delta0 (ρ.push x)
  rw [image_env_push_l (M := N) (N := M) Subtype.val ρ x] at test
  exact (UnarySchema.denote_iff φ.toUnarySchema η x.val).trans
    (test.symm.trans (UnarySchema.denote_iff φ.toUnarySchema ρ x).symm)

private theorem separate_l {n} (φ : UnarySchema n) (ρ : Env N n) (X : N.Domain) :
    ∃ Y : N.Domain, ∀ x, N.mem x Y ↔ N.mem x X ∧ φ.denote ρ x := by
  obtain_dep ⟨U, tr, inside, close⟩ := rc.reflection_l (lr_queries_l φ.code.erase φ.code.closed) (ρ.push X).bound
  let w : Fin (n+1) → Term (n+2) := Fin.cases .newest (fun i => .bound ⟨i.val+2, by omega⟩)
  let ψ : Delta0UnarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ φ.code.closed _ _ rfl (Fin.cases rfl (fun _ => rfl))]
      lr_rel_m φ.code.erase (.bound 1) w
    delta0 := deltaₛ lr_rel_delta_l .. }
  obtain_dep ⟨Y, cut⟩ := rc.bounded_l cl ψ (ρ.push U) X
  refine ⟨Y, fun x => (cut x).trans (and_congr_right fun hx => ?_)⟩
  apply Iff.symm
  apply (UnarySchema.denote_iff φ ρ x).trans
  simp only [ψ, schema_read]
  exact lr_reflect_core_l φ.code.erase φ.code.closed close (ρ.push x) ((ρ.push U).push x) (.bound 1) w
    rfl (Fin.cases rfl (fun _ => rfl)) (Fin.cases (tr X (inside 0) x hx) (fun i => inside i.succ))

private theorem power_l (X : N.Domain) : ∃ B : N.Domain, N.IsPowerSetOf B X := by
  obtain_dep ⟨S, power⟩ := ZF.exists_powerSet Z X.val
  obtain_dep ⟨r, V, rank, sv⟩ := ZF.v_cover_l I Z S
  obtain_dep ⟨D, cut⟩ := rc.cut r V rank
  let φ : Delta0UnarySchema 1 := { code := closedₛ Formula.subset .newest (.bound 1), delta0 := deltaₛ .atom .. }
  let ρ : Env N 1 := ⟨fun _ => X, fun _ => X⟩
  obtain_dep ⟨B, sep⟩ := rc.bounded_l cl φ ρ D
  have sat x : φ.toUnarySchema.denote ρ x ↔ N.MemberSubset x X := readₛ Formula.satisfies_subset_iff ..
  refine ⟨B, fun x => (sep x).trans ((and_congr Iff.rfl (sat x)).trans (and_iff_right_of_imp ?_))⟩
  intro sub
  have bound : M.MemberSubset x.val X.val := fun y hy => sub ⟨y, rc.sub_trans_l x.property hy⟩ hy
  exact (cut x).mpr (v_transitive_l I rank S sv x.val ((power x.val).mpr bound))

theorem zf_l : N.Models ZF := by
  have ext : Extensional N := by
    refine ⟨fun x y h => Subtype.ext (Z.1.eq_of_same_members x.val y.val fun t => ?_)⟩
    exact ⟨fun tx => (h ⟨t, rc.sub_trans_l x.property tx⟩).mp tx,
      fun ty => (h ⟨t, rc.sub_trans_l y.property ty⟩).mpr ty⟩
  have same (x y : N.Domain) : N.SameMembers x y ↔ x.val = y.val :=
    ⟨fun h => congrArg Subtype.val (ext.eq_of_same_members x y h), fun eq => (show x = y from Subtype.ext eq) ▸
      fun _ => Iff.rfl⟩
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
    obtain_dep ⟨o, empty⟩ := KP.exists_empty k
    exact (Axioms.satisfies_emptySet_iff f).mpr
      ⟨⟨o, ord _ (Structure.IsOrdinal.of_no_members empty)⟩, fun x => empty x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain_dep ⟨p, pair⟩ := KP.exists_pair k x.val y.val
    exact ⟨⟨p, cl .pair x.val y.val x.val x.property y.property x.property p pair⟩,
      fun u => (pair u.val).trans (or_congr (same u x).symm (same u y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtain_dep ⟨u, un⟩ := KP.exists_union k x.val
    refine ⟨⟨u, cl .union x.val x.val x.val x.property x.property x.property u un⟩, fun y => (un y.val).trans ?_⟩
    exact ⟨fun ⟨b, bx, yb⟩ => ⟨⟨b, rc.sub_trans_l x.property bx⟩, bx, yb⟩,
      fun ⟨b, bx, yb⟩ => ⟨b.val, bx, yb⟩⟩
  | powerSet => exact (Axioms.satisfies_powerSet_iff f).mpr (rc.power_l cl)
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    obtain_dep ⟨ω, hw⟩ := ZF.exists_omega Z
    have w := ord _ (hw.isOrdinal k)
    refine ⟨⟨ω, w⟩, ?_, fun x hx => ?_⟩
    · obtain_dep ⟨o, empty, ow⟩ := hw.1.1
      exact ⟨⟨o, rc.sub_trans_l w ow⟩, fun x => empty x.val, ow⟩
    · obtain_dep ⟨s, succ, sw⟩ := hw.1.2 x.val hx
      refine ⟨⟨s, rc.sub_trans_l w sw⟩, fun y => (succ y.val).trans (or_congr_right ?_), sw⟩
      exact ⟨fun h v => h v.val, fun h => (same y x).mp h ▸ fun _ => Iff.rfl⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    rintro x ⟨u, ux⟩
    obtain_dep ⟨y, yx, min⟩ := KP.mem_minimal_exists_d k (set := x.val) ⟨u.val, ux⟩
    exact ⟨⟨y, rc.sub_trans_l x.property yx⟩, yx, fun t ht => min t.val ht⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr
    intro b
    exact (Axioms.Schema.separation_sat_iff_d ⟨b, f⟩ φ).mpr (rc.separate_l cl φ ⟨b, f⟩)
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ)).mpr
    intro b
    exact (Axioms.Schema.collection_sat_iff_d ⟨b, f⟩ φ).mpr (rc.collection_l φ ⟨b, f⟩)

end Rc_def_d

/-- 在背景中构造的选择集，只要属于该传递类，便满足类内的选择公理。 -/
theorem rc_model_choice_l (tr : ∀ {a b}, P a → M.mem b a → P b)
    (choose : ∀ A, P A → (∀ a, M.mem a A → ∃ x, M.mem x a) →
      (∀ a, M.mem a A → ∀ b, M.mem b A → a ≠ b → ¬ ∃ x, M.mem x a ∧ M.mem x b) →
      ∃ C, P C ∧ ∀ a, M.mem a A → ∃ x,
        (M.mem x C ∧ M.mem x a) ∧ ∀ y, (M.mem y C ∧ M.mem y a) → y = x) :
    N.SatisfiesSentence Axioms.choice := by
  have ext : Extensional N := ⟨fun a b h => Subtype.ext (Z.1.eq_of_same_members a.val b.val (fun x =>
    ⟨fun hx => (h ⟨x, tr a.property hx⟩).mp hx, fun hx => (h ⟨x, tr b.property hx⟩).mpr hx⟩))⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  simp only [Axioms.choice, Sentence.ofFormula, Formula.satisfies_forall_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff, Formula.extensionalNe,
    Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq ext,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  intro A hA
  obtain_dep ⟨C, hc, choose⟩ := choose A.val A.property
    (fun a ha => by
      obtain ⟨x, hx⟩ := hA.1 ⟨a, tr A.property ha⟩ ha
      exact ⟨x.val, hx⟩)
    (by
      intro a ha b hb ne ⟨x, hx, hy⟩
      exact hA.2 ⟨a, tr A.property ha⟩ ha ⟨b, tr A.property hb⟩ hb (fun h => ne (congrArg Subtype.val h))
        ⟨⟨x, tr (tr A.property ha) hx⟩, hx, hy⟩)
  refine ⟨⟨C, hc⟩, fun a ha => ?_⟩
  obtain_dep ⟨x, hx, unique⟩ := choose a.val ha
  exact ⟨⟨x, tr a.property hx.2⟩, hx, fun y hy => Subtype.ext (unique y.val hy)⟩

end YesMetaZFC.SetTheory.InnerModel
