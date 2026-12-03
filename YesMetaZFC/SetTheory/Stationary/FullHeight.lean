import YesMetaZFC.SetTheory.Stationary.FullHeightBound
import YesMetaZFC.SetTheory.Stationary.FullOrdinalFixed

/-! # 上方全塔的实际 J(m) 高度

每个前驱先由地面正则性界在 J(β) 以下，再用真实稠密固定点 κ>β 识别为
一个低序数副本。反向由同一无界固定点族覆盖所有 β<m。这里不要求 J″m 成为
N 的内部集合，也不假设整个原始商良基。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l Z order generic
include hω rank carrier order generic

/-- 真实序数常值像在原始商中仍为序数，来自已证明的完整初等性。 -/
theorem ft_image_ordinal_l {β : M.Domain} {q : (N).Domain}
    (hβ : M.IsOrdinal β) (image : Ft_image_d Z order generic β q) : (N).IsOrdinal q := by
  let φ : Formula 1 1 := Formula.isOrdinal .newest
  let ρ : Env M 1 := ⟨fun _ => β, fun _ => β⟩
  let η : Env (N) 1 := ⟨fun _ => q, fun _ => q⟩
  exact (Formula.satisfies_isOrdinal_iff η .newest).mp
    ((ft_project_elementary_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic φ (by simp -implicitDefEqProofs [φ])
      ρ η (fun _ => image)).mpr ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr hβ))

/-- 由泛型命中大迹加强，取得高于指定序数的实际固定点。 -/
private theorem ft_fixed_unbounded_l (limit : M.IsLimitOrdinal m) (cofinal : Ft_jonsson_d I ω m)
    {β : M.Domain} (hβ : M.mem β m) :
    ∃ κ q, M.mem β κ ∧ M.mem κ m ∧ Ft_image_d Z order generic κ q ∧ Ft_ordinal_d hZFC order generic κ q := by
  obtain ⟨a, ha⟩ := generic.inhabited
  obtain ⟨b, hb, _, fixed⟩ := ft_generic_fixed_l hZFC hω limit cofinal rank carrier order generic ha hβ
  obtain ⟨κ, above, below, fixes⟩ := ft_fixed_ordinal_l hZFC hω rank carrier order generic hb fixed
  obtain ⟨q, image⟩ := ft_image_total_l Z order generic κ
  exact ⟨κ, q, above, below, image, fixes q image⟩

/-- J(m) 的全部前驱恰为全部 β<m 的统一低序数副本。 -/
theorem ft_height_exact_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) {jm : (N).Domain}
    (image : Ft_image_d Z order generic m jm) : (N).IsOrdinal jm ∧
    (∀ p, (N).mem p jm ↔ ∃ β, M.mem β m ∧ Ft_ordinal_d hZFC order generic β p) ∧
    (Acc M.mem m → Acc (N).mem jm) := by
  have ordinal := ft_image_ordinal_l hZFC hω rank carrier order generic regular.isCardinal.1 image
  have limit := regular.isLimitOrdinal
  have pred (p : (N).Domain) : (N).mem p jm ↔ ∃ β, M.mem β m ∧ Ft_ordinal_d hZFC order generic β p := by
    constructor
    · intro member
      obtain ⟨β, q, hβ, jq, pq⟩ := ft_height_bound_l hZFC hω above regular strong
        rank carrier order generic image member
      obtain ⟨κ, k, above, below, jk, copy⟩ := ft_fixed_unbounded_l hZFC hω rank carrier order generic limit cofinal hβ
      have qk := (ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) jq jk).mpr above
      have ok : (N).IsOrdinal k := copy.2.elim fun _ h => h.2.1
      obtain ⟨α, hα, copyα⟩ := (ft_ordinal_pred_l hZFC hω rank carrier order generic copy p).mp
        (ok.transitive q qk p pq)
      exact ⟨α, limit.1.transitive κ below α hα, copyα⟩
    · rintro ⟨β, hβ, copyβ⟩
      obtain ⟨κ, k, above, below, jk, copyκ⟩ := ft_fixed_unbounded_l hZFC hω rank carrier order generic limit cofinal hβ
      have pk := (ft_ordinal_pred_l hZFC hω rank carrier order generic copyκ p).mpr ⟨β, above, copyβ⟩
      exact ordinal.transitive k ((ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) jk image).mpr below) p pk
  have transfer : ∀ β, Acc M.mem β → ∀ q, Ft_ordinal_d hZFC order generic β q → Acc (N).mem q := by
    intro β accessible
    induction accessible with
    | intro β _ ih =>
      intro q copy
      refine Acc.intro q (fun p hp => ?_)
      obtain ⟨α, hα, copyα⟩ := (ft_ordinal_pred_l hZFC hω rank carrier order generic copy p).mp hp
      exact ih α hα p copyα
  refine ⟨ordinal, pred, fun accessible => Acc.intro jm (fun p hp => ?_)⟩
  obtain ⟨β, hβ, copy⟩ := (pred p).mp hp
  exact transfer β (accessible.inv hβ) p copy

/-- Woodin 高度的常值像恰以所有地面低序数的副本为前驱。 -/
theorem ft_woodin_height_l (woodin : Woodin_d I m) {jm : (N).Domain}
    (image : Ft_image_d Z order generic m jm) : (N).IsOrdinal jm ∧
    (∀ p, (N).mem p jm ↔ ∃ β, M.mem β m ∧ Ft_ordinal_d hZFC order generic β p) ∧
    (Acc M.mem m → Acc (N).mem jm) := by
  have cofinal := ft_jonsson_woodin_l hZFC hω woodin
  obtain ⟨w,_,hw,above,regular,strong,_,_⟩ := woodin
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω hω.1 x,hω.2 w hw.1 x⟩)
  subst w
  exact ft_height_exact_l hZFC hω rank carrier order generic above regular strong cofinal image

end YesMetaZFC.SetTheory.Stationary
