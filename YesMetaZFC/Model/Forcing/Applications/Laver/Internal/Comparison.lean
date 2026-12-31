import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Answer
import YesMetaZFC.Model.Forcing.Extension.Choice

/-! # 与原文的完整树、无原子偏序、同序数扩张及存在量词逐项比较 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset
open SetTheory.Ideal InnerModel Descriptive

variable {I : kpair_convention_l.Interpretation M} {ω J F B R T p : M.Domain}

/-- 直接后继指标是地面模型的实际集合。其正性等价于能避开每个理想小集。 -/
theoremₛ Lp_family_d.tree_iff_l (z : M.Models ZF) (j : Id_ideal_d ω J)
    (h : Lp_family_d I ω J F B) (T : M.Domain) :
    M.mem T B ↔ ∃ s, Tree_d F T ∧ M.mem s T ∧ (∀ t, M.mem t T → t ⊑ s ∨ s ⊑ t) ∧
      ∀ t, M.mem t T → s ⊑ t → ∃ S, (∀ k, M.mem k S ↔ M.mem k ω ∧
        ∃ u, M.mem u T ∧ Fseq_end_d I ω u t k) ∧ ¬ M.mem S J := by
  rw [h]
  constructor
  · rintro ⟨s, tree, m, stem, split⟩
    refine ⟨s, tree, m, stem, ?_⟩
    intro t a e
    letₛ S := ⟪k ∈ ω | ∃ u ∈ T, fseq_end_sat_l(ω, u, t, k)⟫ using I
    refine ⟨S, hS, ?_⟩
    intro b
    obtain ⟨k, w, n, y⟩ := split t a e S b
    exact n ((hS k).mpr ⟨w, y⟩)
  · rintro ⟨s, tree, m, stem, split⟩
    refine ⟨s, tree, m, stem, ?_⟩
    intro t a e A b
    obtain ⟨S, eq, pos⟩ := split t a e
    apply Classical.byContradiction
    intro miss
    apply pos
    apply j.1.2.2.1 A S b
    intro k g
    obtain ⟨w, y⟩ := (eq k).mp g
    exact Classical.byContradiction fun n => miss ⟨k, w, n, y⟩

/-- 从包含所有内部有限集这一版本的假设，构造完整树和相应的逐条件结论。 -/
theoremₛ paper_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (o : M.IsOmega ω) (j : Id_ideal_d ω J)
    (fin : ∀ A, A ⊑ ω → Finite_d I ω A → M.mem A J) :
    ∃ F B R, Lv_site_d I ω J F B R ∧ Lp_family_d I ω J F B ∧ Lf_exact_d I ω F B R := by
  have n := (contains_finite_iff_l I (ZFC.models_zf_l Z) o j).mpr fin
  obtain ⟨F, B, R, site, full⟩ := full_presentation_l Z I o j n
  exact ⟨F, B, R, site, full, site.exact_l Z⟩

namespace Lv_site_d
variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
include Z site

/-- 两个互斥的读数产生两个没有共同加强的正条件。两种树表示都满足无原子性。 -/
theoremₛ atomless_l (m : M.mem p B) :
    ∃ P Q, Below_d M B R B P p ∧ Below_d M B R B Q p ∧
      ¬ ∃ T, Below_d M B R B T P ∧ Below_d M B R B T Q := by
  have L := site.site_l Z
  obtain ⟨C, row, _, new⟩ := L.branch_l m
  obtain ⟨_, _, P, Q, a, u, b, v, i, _, x, y, h, g, ne⟩ :=
    row.split_l (D := ω) L.omega_regular_l.isLimitOrdinal.2.2 new p m (sub_refl_l _)
  have O := site.order_l
  refine ⟨P, Q, O.below_l L.zf m a u, O.below_l L.zf m b v, ?_⟩
  rintro ⟨T, f, l⟩
  have tu := O.sub_l f.2.2
  exact ne ((row.2.2 T f.1 (sub_trans_l tu u)).2.1 i x y (row.down a f.1 tu h)
    (row.down b f.1 (O.sub_l l.2.2) g))

/-- 展开地嵌入后直接读取谱。扩张满足 ZFC，序数恰为地面序数的像。 -/
theoremₛ extension_spectrum_l {U} (G : Generic_d M B R B U) :
    let z := ZFC.models_zf_l Z
    let E := extension_l M z B R B U
    let K := kp_pair_l (ZF.modelsKP (preserves_zf_l (site.order_l.cond_l z) z G))
    E.Models ZFC ∧ ∃ e : M.Domain → E.Domain, Function.Injective e ∧ E.IsOmega (e ω) ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ y, E.IsOrdinal y ↔ ∃ α, M.IsOrdinal α ∧ e α = y) ∧
      (∀ κ, M.IsOrdinal κ → ((∃ f, Fresh_l M E K (fun a y => e a = y) κ f) ↔
        M.IsCofinality I ω κ)) ∧
      ∀ κ, M.IsRegularCardinal I κ ∧ (∃ f, Fresh_l M E K (fun a y => e a = y) κ f) ↔ κ = ω := by
  let z := ZFC.models_zf_l Z
  have O := site.order_l.cond_l z
  obtain ⟨b, h⟩ := G.inhabited
  obtain ⟨e, c, f, i, ord⟩ := check_map_ordinals_l O z G h
  have W : World z B R U b e := ⟨site.order_l, G, h, c, f, i⟩
  have eq : Gval_d M B R B U = fun x y => e x = y :=
    funext fun x => funext fun y => propext (W.ground_iff_l x y)
  refine ⟨preserves_zfc_l O Z G, e, i, W.omega_l site.1, f, ord, ?_⟩
  rw [← eq]
  exact ⟨fun _ o => site.generic_length_l Z G o, site.generic_l Z G⟩

/-- 可数地模型中，即使指定泛型必须通过的条件，也能用原文的存在量词读谱。 -/
theoremₛ some_generic_l (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (m : M.mem p B) (κ : M.Domain) :
    let z := ZFC.models_zf_l Z
    M.IsRegularCardinal I κ ∧ (∃ U, ∃ G : Generic_d M B R B U, U p ∧
      InGeneric_l z (site.order_l.cond_l z) G κ) ↔ κ = ω := by
  have L := site.site_l Z
  constructor
  · rintro ⟨reg, U, g, _, fresh⟩
    exact (site.generic_l Z g κ).mp ⟨reg, fresh⟩
  · rintro rfl
    have ne : p ≠ B := fun e => KP.mem_irrefl_d L.kp B (e ▸ m)
    obtain ⟨U, g, h⟩ := internal_generic_l (site.order_l.cond_l L.zf) enum surj m ne
    exact ⟨L.omega_regular_l, U, g, h, L.generic_branch_l site.order_l g⟩

end Lv_site_d

end YesMetaZFC.Model.Forcing.Internal.Laver
