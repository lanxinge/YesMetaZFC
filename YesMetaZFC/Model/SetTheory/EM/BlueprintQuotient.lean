import YesMetaZFC.Model.SetTheory.EM.BlueprintAtoms
import YesMetaZFC.Model.SetTheory.EM.FiniteQuotient

/-! # 原蓝图商与可接受标准项的精确实际像

等号和成员关系先由独立蓝图 D 的原子定义，再由已证原子读取定理推出商相容。
L 是主不可分辨集 H 的任意子集；缩短项支撑不改变主蓝图。目标只取可接受
标准项在旧真实项商中的像，不声称覆盖任意内部程序标签形成的整个旧商。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 可接受项只使用 L 中的序数生成元；基集常元仍由原 B 提供。 -/
noncomputable abbrev Bq_term_m (ω B κ T L : M.Domain) :=
  {t : Wt_term_m ({x // M.mem x B} ⊕ {x // M.mem x κ}) (St_label_m I ω T) // Bp_supported_d I L t}

noncomputable def bq_term_class_l {ω B κ T L : M.Domain} (K : M.Domain) (t : Bq_term_m I ω B κ T L) :
    Wt_carrier_l I (T := T) K (bp_seed_l (B := B) (κ := κ)) :=
  wt_class_l I K bp_seed_l (St_realize_m I t.val)

/-- 精确标准项像保留可接受标准代表的存在性，不选择它。 -/
noncomputable def Bq_image_d {ω B κ T L : M.Domain} (K : M.Domain)
    (q : Wt_carrier_l I (T := T) K (bp_seed_l (B := B) (κ := κ))) : Prop :=
  ∃ t : Bq_term_m I ω B κ T L, bq_term_class_l I K t = q

noncomputable abbrev Bq_image_m (ω B κ T L K : M.Domain) :=
  {q : Wt_carrier_l I (T := T) K (bp_seed_l (B := B) (κ := κ)) // Bq_image_d I (ω := ω) (L := L) K q}

/-- 空序数支撑也有实际标准项：编译零元假公式，其弱 Skolem 值为指定默认点。 -/
theorem bq_term_nonempty_l (hZF : M.Models ZF) {ω c X u C S T Dw K B κ L : M.Domain}
    (hω : M.IsOmega ω) (hK : Wsk_d I ω c X u C S T Dw K) : Nonempty (Bq_term_m I ω B κ T L) := by
  obtain_dep ⟨l, _, _⟩ := st_label_exists_l I hZF hω hK (.falsum : Formula 0 (0+1)) True.intro
  refine ⟨⟨.app l 0 Fin.elim0, ?_⟩⟩
  intro ξ hξ
  simp [Wt_term_m.ord_support] at hξ

end YesMetaZFC.SetTheory.Internal


namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω κ c X R B u H J D Cw Sw T Dw K Cf Q S P Tf A Ff L : M.Domain}
  (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hM : Smdl_d (kp_pair_l (ZF.modelsKP hZF)) c X R)
  (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
  (hK : Wsk_d (kp_pair_l (ZF.modelsKP hZF)) ω c X u Cw Sw T Dw K)
  (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) (And.left (And.right hM))))
  (family : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u Cf Q S P Tf J A Ff)
  (blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H J D)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H)
  (sub : M.MemberSubset L H)

include hκX hBX in
private theorem bq_seed_bound_l (g : {x // M.mem x B} ⊕ {x // M.mem x κ}) : M.mem (bp_seed_l g) X := by
  cases g with
  | inl b => exact hBX b.val b.property
  | inr a => exact hκX a.val a.property

include hω hκX hBX hK in
private theorem bq_total_l (t : Bq_term_m I ω B κ T L) :
    ∃ x, M.mem x X ∧ Wt_eval_d I K bp_seed_l (St_realize_m I t.val) x :=
  wt_eval_total_l I (ZF.modelsKP hZF) hω hK bp_seed_l (bq_seed_bound_l hκX hBX) (St_realize_m I t.val)

include hω hκ hM hκX hBX hK ext family blueprint ind sub

/-- 原蓝图等号与既有真实项商的类相等一致；此处只证明，不重定义原子。 -/
theorem bq_class_eq_l (s t : Bq_term_m I ω B κ T L) :
    Bp_atom_d I ω B κ T D false s.val t.val ↔ bq_term_class_l I K s = bq_term_class_l I K t := by
  obtain_dep ⟨x, _, hx⟩ := bq_total_l hZF hω hκX hBX hK s
  obtain_dep ⟨y, _, hy⟩ := bq_total_l hZF hω hκX hBX hK t
  have atom := bp_eq_iff_l hZF hω hκ hM hκX hBX hK.point hK ext family blueprint ind s.val t.val
    (fun ξ hξ => sub ξ.val (s.property ξ hξ)) (fun ξ hξ => sub ξ.val (t.property ξ hξ)) hx hy
  exact atom.trans (wt_value_eq_l I hZF.1 hK.graph.1 bp_seed_l
    (bq_term_class_l I K s) (bq_term_class_l I K t) hx hy).symm

/-- 商的等价关系字面使用蓝图等号。 -/
noncomputable def bq_setoid_l : Setoid (Bq_term_m I ω B κ T L) where
  r s t := Bp_atom_d I ω B κ T D false s.val t.val
  iseqv := by
    have read := bq_class_eq_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub
    exact ⟨fun s => (read s s).mpr rfl, fun h => (read _ _).mpr ((read _ _).mp h).symm,
      fun h g => (read _ _).mpr (((read _ _).mp h).trans ((read _ _).mp g))⟩

noncomputable abbrev Bq_carrier_l := Quotient (bq_setoid_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub)

/-- 沿蓝图等价类下降的真实类映射，不选择代表。 -/
noncomputable def bq_realize_l : Bq_carrier_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub →
    Wt_carrier_l I (T := T) K (bp_seed_l (B := B) (κ := κ)) :=
  Quotient.lift (bq_term_class_l I K)
    (fun s t h => (bq_class_eq_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub s t).mp h)

theorem bq_realize_injective_l : Function.Injective
    (bq_realize_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) := by
  intro q r
  induction q using Quotient.inductionOn with
  | h s =>
    induction r using Quotient.inductionOn with
    | h t =>
      exact fun h => Quotient.sound
        ((bq_class_eq_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub s t).mpr h)

/-- 像中的成员证书由商消去获得，映射本身仍可计算。 -/
noncomputable def bq_image_l (q : Bq_carrier_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) :
    Bq_image_m I ω B κ T L K :=
  ⟨bq_realize_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub q, by
    induction q using Quotient.inductionOn with
    | h t => exact ⟨t, rfl⟩⟩

theorem bq_image_bijective_l : Function.Injective
    (bq_image_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) ∧ Function.Surjective
    (bq_image_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) := by
  constructor
  · intro q r he
    exact bq_realize_injective_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub
      (congrArg Subtype.val he)
  · rintro ⟨q, t, ht⟩
    exact ⟨Quotient.mk _ t, Subtype.ext ht⟩

/-- 原蓝图成员原子与两个实际类的原关系一致。 -/
theorem bq_class_mem_l (s t : Bq_term_m I ω B κ T L) :
    Bp_atom_d I ω B κ T D true s.val t.val ↔ ∃ x y,
      Wt_value_d I K bp_seed_l (bq_term_class_l I K s) x ∧
      Wt_value_d I K bp_seed_l (bq_term_class_l I K t) y ∧ M.PairMember I x y R := by
  obtain_dep ⟨x, _, hx⟩ := bq_total_l hZF hω hκX hBX hK s
  obtain_dep ⟨y, _, hy⟩ := bq_total_l hZF hω hκX hBX hK t
  have atom := bp_mem_iff_l hZF hω hκ hM hκX hBX hK.point hK ext family blueprint ind s.val t.val
    (fun ξ hξ => sub ξ.val (s.property ξ hξ)) (fun ξ hξ => sub ξ.val (t.property ξ hξ)) hx hy
  refine atom.trans ⟨fun h => ⟨x, y, hx, hy, h⟩, ?_⟩
  rintro ⟨a, b, ha, hb, hab⟩
  have ex := wt_eval_unique_l I hZF.1 hK.graph.1 bp_seed_l (St_realize_m I s.val) ha hx
  have ey := wt_eval_unique_l I hZF.1 hK.graph.1 bp_seed_l (St_realize_m I t.val) hb hy
  exact ex ▸ ey ▸ hab

theorem bq_mem_congr_l (s t s' t' : Bq_term_m I ω B κ T L)
    (hs : Bp_atom_d I ω B κ T D false s.val s'.val)
    (ht : Bp_atom_d I ω B κ T D false t.val t'.val) :
    Bp_atom_d I ω B κ T D true s.val t.val ↔ Bp_atom_d I ω B κ T D true s'.val t'.val := by
  have eq := bq_class_eq_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub
  have mem := bq_class_mem_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub
  rw [mem s t, mem s' t', (eq s s').mp hs, (eq t t').mp ht]

/-- 字面蓝图成员关系经已证相容性下降到商；不以真实取值重定义关系。 -/
noncomputable def bq_member_d (q r : Bq_carrier_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) : Prop :=
  Quotient.liftOn₂ q r (fun s t => Bp_atom_d I ω B κ T D true s.val t.val)
    (fun s t s' t' hs ht => propext
      (bq_mem_congr_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub s t s' t' hs ht))

theorem bq_member_value_l (q r : Bq_carrier_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) :
    bq_member_d hZF hω hκ hM hκX hBX hK ext family blueprint ind sub q r ↔ ∃ x y,
      Wt_value_d I K bp_seed_l (bq_realize_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub q) x ∧
      Wt_value_d I K bp_seed_l (bq_realize_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub r) y ∧
      M.PairMember I x y R := by
  induction q using Quotient.inductionOn with
  | h s =>
    induction r using Quotient.inductionOn with
    | h t => exact bq_class_mem_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub s t

/-- Γ 的载体和关系均由蓝图商给出。 -/
noncomputable def bq_structure_l : Structure.{u} where
  Domain := Bq_carrier_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub
  nonempty := (bq_term_nonempty_l I hZF hω hK (B := B) (κ := κ) (L := L)).elim
    (fun t => ⟨Quotient.mk _ t⟩)
  mem := bq_member_d hZF hω hκ hM hκX hBX hK ext family blueprint ind sub

/-- 目标是旧实际商的精确标准项像，关系直接继承其真实成员。 -/
noncomputable def bq_image_structure_l : Structure.{u} where
  Domain := Bq_image_m I ω B κ T L K
  nonempty := (bq_term_nonempty_l I hZF hω hK (B := B) (κ := κ) (L := L)).elim
    (fun t => ⟨⟨bq_term_class_l I K t, t, rfl⟩⟩)
  mem q r := ∃ x y, Wt_value_d I K bp_seed_l q.val x ∧ Wt_value_d I K bp_seed_l r.val y ∧
    M.PairMember I x y R

theorem bq_image_member_l (q r : Bq_carrier_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) :
    (bq_structure_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub).mem q r ↔
      (bq_image_structure_l hZF hω hK (R := R) (B := B) (κ := κ) (L := L)).mem
        (bq_image_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub q)
        (bq_image_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub r) :=
  bq_member_value_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub q r

/-- 实际源关系的外部良基性同时传给蓝图商和其精确标准项像。 -/
theorem bq_external_wf_l
    (hw : _root_.WellFounded (fun a b : {x : M.Domain // M.mem x X} => M.PairMember I a.val b.val R)) :
    _root_.WellFounded (bq_structure_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub).mem ∧
      _root_.WellFounded (bq_image_structure_l hZF hω hK (R := R) (B := B) (κ := κ) (L := L)).mem := by
  have hn : Nonempty (Wt_term_m ({x // M.mem x B} ⊕ {x // M.mem x κ}) {l // M.mem l T}) :=
    (bq_term_nonempty_l I hZF hω hK (B := B) (κ := κ) (L := L)).elim (fun t => ⟨St_realize_m I t.val⟩)
  have actual := wt_external_wf_l I (ZF.modelsKP hZF) hω hK bp_seed_l (bq_seed_bound_l hκX hBX) hn hw
  constructor
  · apply Subrelation.wf (fun {a b} hab =>
      (bq_member_value_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub a b).mp hab)
    exact InvImage.wf (bq_realize_l hZF hω hκ hM hκX hBX hK ext family blueprint ind sub) actual
  · exact InvImage.wf Subtype.val actual

end YesMetaZFC.SetTheory.Internal

