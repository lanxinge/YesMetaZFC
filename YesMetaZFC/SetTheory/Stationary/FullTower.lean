import YesMetaZFC.SetTheory.Stationary.FullSyntax
import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 全平稳塔的实际条件集合与加强序

条件是指定秩层内、在完整幂集上平稳的集合；支撑固定为条件自身的并集。
加强按支撑交迹定义。条件及序均由对象模型的分离产生，随后接入已有力迫接口。
这里不把可数点塔、正规超滤系统或原始超幂作为输入。
-/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule st_union := Formula.satisfies_isUnion_iff

set_predicate Ft_cond_d / ft_cond_m (ω V a) in M using I :=
  ⟪a ∈ V ∧ ∃ X S, st_union(X, a) ∧ Fs_stationary_d(ω, X, S, a)⟫

/-- 每个加强点在旧支撑上的交迹必须属于旧条件。 -/
set_predicate Ft_le_d / ft_le_m (a b) in M :=
  ⟪∃ X Y, st_union(X, a) ∧ st_union(Y, b) ∧ Y ⊆ X ∧
    ∀ z, z ∈ a → ∃ t, t ∈ b ∧ ∀ x, x ∈ t ↔ x ∈ z ∧ x ∈ Y⟫

/-- 两个支撑证书无额外选择：外延性把它们识别为条件的唯一并集。 -/
theorem ft_le_read_l (hE : Extensional M) {a b X Y}
    (ha : M.IsUnionOf X a) (hb : M.IsUnionOf Y b) (h : Ft_le_d (M := M) a b) :
    M.MemberSubset Y X ∧
      ∀ z, M.mem z a → ∃ t, M.mem t b ∧ ∀ x, M.mem x t ↔ M.mem x z ∧ M.mem x Y := by
  obtain_dep ⟨X', Y', hX, hY, sub, trace⟩ := h
  cases hX.eq hE ha
  cases hY.eq hE hb
  exact ⟨sub, trace⟩

theorem ft_le_refl_l {a X} (h : M.IsUnionOf X a) : Ft_le_d (M := M) a a := by
  refine_pack ⟨X, X, h, h, fun _ hx => hx, fun z hz => ⟨z, hz, ?_⟩⟩
  exact fun x => ⟨fun hx => ⟨hx, (h x).mpr ⟨z, hz, hx⟩⟩, And.left⟩

theorem ft_le_trans_l (hE : Extensional M) {a b c}
    (hab : Ft_le_d (M := M) a b) (hbc : Ft_le_d (M := M) b c) : Ft_le_d (M := M) a c := by
  obtain_dep ⟨X, Y, ha, hb, subXY, ab⟩ := hab
  obtain_dep ⟨Y', Z, hb', hc, subYZ, bc⟩ := hbc
  cases hb'.eq hE hb
  refine_pack ⟨X, Z, ha, hc, fun x hx => subXY x (subYZ x hx), ?_⟩
  intro z hz
  obtain_dep ⟨t, ht, zt⟩ := ab z hz
  obtain_dep ⟨v, hv, tv⟩ := bc t ht
  refine ⟨v, hv, fun x => ?_⟩
  exact (tv x).trans ⟨fun h => ⟨((zt x).mp h.1).1, h.2⟩,
    fun h => ⟨(zt x).mpr ⟨h.1, subYZ x h.2⟩, h.2⟩⟩

theorem ft_le_antisymm_l (hE : Extensional M) {a b}
    (hab : Ft_le_d (M := M) a b) (hba : Ft_le_d (M := M) b a) : a = b := by
  obtain_dep ⟨X, Y, ha, hb, sub, ab⟩ := hab
  obtain_dep ⟨back, ba⟩ := ft_le_read_l hE hb ha hba
  have eqXY : X = Y := hE.eq_of_same_members X Y (fun x => ⟨back x, sub x⟩)
  subst Y
  have subset {a b X} (h : M.IsUnionOf X a)
      (tr : ∀ z, M.mem z a → ∃ t, M.mem t b ∧ ∀ x, M.mem x t ↔ M.mem x z ∧ M.mem x X) :
      M.MemberSubset a b := by
    intro z hz
    obtain_dep ⟨t, ht, eqn⟩ := tr z hz
    have eqtz : t = z := hE.eq_of_same_members t z (fun x =>
      (eqn x).trans ⟨And.left, fun hx => ⟨hx, (h x).mpr ⟨z, hz, hx⟩⟩⟩)
    exact eqtz ▸ ht
  exact hE.eq_of_same_members a b (fun z => ⟨subset ha ab z, subset hb ba z⟩)

/-- 载体保留精确条件定义，不先假设一个平稳塔偏序存在。 -/
noncomputable def Ft_carrier_d (ω V P : M.Domain) : Prop := ∀ a, M.mem a P ↔ Ft_cond_d I ω V a

/-- 全塔与可数塔共同使用的本地平稳加强性质。 -/
structure Ft_refines_d (ω V P : M.Domain) : Prop where
  valid : ∀ q, M.mem q P → Ft_cond_d I ω V q
  subset : ∀ q T, M.mem q P → M.MemberSubset T q → Ft_cond_d I ω V T → M.mem T P

theorem Ft_carrier_d.refines_l {ω V P : M.Domain} (h : Ft_carrier_d I ω V P) : Ft_refines_d I ω V P :=
  ⟨fun q hq => (h q).mp hq,fun _ T _ _ hT => (h T).mpr hT⟩

theorem ft_carrier_exists_l (hZF : M.Models ZF) (ω V : M.Domain) :
    ∃ P, Ft_carrier_d I ω V P := by
  let ρ : Env M 2 := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push V
  let φ : UnarySchema 2 := { code := closedₛ ft_cond_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨P, hP⟩ := ZF.separation_exists_d hZF φ ρ V
  refine ⟨P, fun a => ?_⟩
  have sat : φ.denote ρ a ↔ Ft_cond_d I ω V a := readₛ ft_cond_sat_l I hZF.1 _ _ _ _
  exact (hP a).trans ((and_congr_right fun _ => sat).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩)

omit I in
/-- 读图方程已确定真实塔序；其力迫序公理无需另外假设。 -/
theorem ft_order_l (hZF : M.Models ZF) {ω V P R}
    (hP : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    (read : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b) :
    Cond_order_d M P R P := {
  refl := fun a ha => by
    obtain_dep ⟨_, X, _, hu, _⟩ := (hP a).mp ha
    exact (read a a).mpr ⟨ha, ha, ft_le_refl_l hu⟩
  trans := fun a b c ha _ hc hab hbc => (read a c).mpr
    ⟨ha, hc, ft_le_trans_l hZF.1 ((read a b).mp hab).2.2 ((read b c).mp hbc).2.2⟩
  zero := fun a _ ha => False.elim
    (KP.mem_irrefl_d (ZF.modelsKP hZF) P ((read a P).mp ha).2.1) }

omit I in
/-- 实际塔序进入通用力迫层；载体自身作为不属于载体的排除值。 -/
theorem ft_order_exists_l (hZF : M.Models ZF) {ω V P}
    (hP : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P) : ∃ R,
    (∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b) ∧
    Cond_order_d M P R P ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP hZF)) R P := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 0 := { code := closedₛ ft_le_m (.bound 1) .newest }
  obtain_dep ⟨R, rel, read⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ⟨Fin.elim0, fun _ => P⟩ P
  have eqn a b : Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b :=
    (read a b).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ ft_le_sat_l _ _ _)
  exact ⟨R, eqn, ft_order_l hZF hP eqn, rel⟩

omit I in
theorem ft_exists_l (hZF : M.Models ZF) (ω V : M.Domain) : ∃ P R,
    Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P ∧
    (∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b) ∧
    Cond_order_d M P R P ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP hZF)) R P := by
  obtain_dep ⟨P, hP⟩ := ft_carrier_exists_l (kp_pair_l (ZF.modelsKP hZF)) hZF ω V
  obtain_dep ⟨R, read, order, rel⟩ := ft_order_exists_l hZF hP
  exact_pack ⟨P, R, hP, read, order, rel⟩

end YesMetaZFC.SetTheory.Stationary
