import YesMetaZFC.SetTheory.Stationary.FullProjection
import YesMetaZFC.SetTheory.Stationary.FullTowerRank

/-! # 全塔支撑覆盖的实际稠密集

把旧支撑与指定秩内集合并起来，再沿交迹上投影旧条件。新条件的平稳性
由完整上投影定理给出，秩界由实际幂集与子集封闭给出，随后分离内部稠密集。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 条件的真实并支撑留在同一秩层；直接使用原秩历史中的传递层。 -/
theorem ft_support_mem_l (hZF : M.Models ZF) {δ V a Y : M.Domain}
    (hV : V_d I δ V) (ha : M.mem a V) (union : M.IsUnionOf Y a) : M.mem Y V := by
  obtain_dep ⟨β, W, hβ, hw, sub⟩ := (ZF.v_unfold_l I hZF hV a).mp ha
  apply (ZF.v_unfold_l I hZF hV Y).mpr
  refine ⟨β, W, hβ, hw, fun x hx => ?_⟩
  obtain_dep ⟨z, hz, hxz⟩ := (union x).mp hx
  exact v_transitive_l I hw z (sub z hz) x hxz

/-- 每个条件都有支撑包含指定 X 的实际平稳加强，并保持原秩界。 -/
theorem ft_support_refine_l (hZFC : M.Models ZFC) {ω δ V X a : M.Domain}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ) (hV : V_d I δ V)
    (hX : M.mem X V) (ha : Ft_cond_d I ω V a) :
    ∃ b Y, Ft_cond_d I ω V b ∧ Ft_le_d (M := M) b a ∧ M.IsUnionOf Y b ∧ M.MemberSubset X Y := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨haV, Z, S, hz, stationary⟩ := ha
  have hZV := ft_support_mem_l I hZF hV haV hz
  obtain_dep ⟨W, hWV, hZW, hXW⟩ := v_joint_bound_l I hV hZV hX
  obtain ⟨Y, hy⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) Z X
  have hYV := v_subset_mem_l I hV hWV (fun x hx => ((hy x).mp hx).elim (hZW x) (hXW x))
  have hZY : M.MemberSubset Z Y := fun x hx => (hy x).mpr (.inl hx)
  have hXY : M.MemberSubset X Y := fun x hx => (hy x).mpr (.inr hx)
  obtain_dep ⟨T, Q, b, power, lift, positive⟩ := fs_lift_exists_l I hZFC hω stationary hZY
  have hQV := v_power_mem_l I hV hδ hYV power
  have hbV := v_subset_mem_l I hV hQV (fun z hz => ((lift z).mp hz).1)
  have hbY := positive.union_l I hZF hω
  exact_pack ⟨b, Y, ⟨hbV, Y, T, hbY, positive⟩,
    ⟨Y, Z, hbY, hz, hZY, fun z hz => ((lift z).mp hz).2⟩, hbY, hXY⟩

omit I in
/-- 支撑覆盖条件由分离组成真实地模型集合。 -/
theorem ft_support_set_l (hZF : M.Models ZF) (P X : M.Domain) : ∃ D,
    ∀ b, M.mem b D ↔ M.mem b P ∧ ∃ Y, M.IsUnionOf Y b ∧ M.MemberSubset X Y := by
  let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj
    (Formula.isUnion .newest (.bound 1)) (Formula.subset (.bound 2) .newest)) }
  obtain ⟨D, hd⟩ := ZF.separation_exists_d hZF φ ⟨fun _ => X, fun _ => X⟩ P
  refine ⟨D, fun b => (hd b).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isUnion_iff, Formula.satisfies_subset_iff]
  rfl

omit I in
/-- 上投影给出实际覆盖加强，因而上述地模型集合在每个条件下都稠密。 -/
theorem ft_support_dense_l (hZFC : M.Models ZFC) {ω δ V P R X : M.Domain}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (hX : M.mem X V) : ∃ D,
    (∀ b, M.mem b D ↔ M.mem b P ∧ ∃ Y, M.IsUnionOf Y b ∧ M.MemberSubset X Y) ∧
    ∀ a, Dense_d M P R P (fun b => M.mem b D) a := by
  let hZF := ZFC.models_zf_l hZFC
  let K := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨D, read⟩ := ft_support_set_l hZF P X
  refine ⟨D, read, fun a q hq => ?_⟩
  obtain_dep ⟨b, Y, condition, below, union, sub⟩ :=
    ft_support_refine_l K hZFC hω hδ hV hX ((carrier q).mp hq.1)
  have hbP := (carrier b).mpr condition
  exact ⟨b, ⟨hbP, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hbP),
    (order b q).mpr ⟨hbP, hq.1, below⟩⟩, (read b).mpr ⟨hbP, Y, union, sub⟩⟩

omit I in
/-- 原泛型命中覆盖稠密集，实际取得支撑包含任意指定秩内集合的条件。 -/
theorem ft_generic_support_l (hZFC : M.Models ZFC) {ω δ V P R X : M.Domain}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (hX : M.mem X V) :
    ∃ b Y, G b ∧ M.IsUnionOf Y b ∧ M.MemberSubset X Y := by
  obtain_dep ⟨D, read, dense⟩ := ft_support_dense_l hZFC hω hδ hV carrier order hX
  obtain ⟨a, ha⟩ := generic.inhabited
  obtain_dep ⟨b, hb, hbD⟩ := generic.meets a ha D (dense a)
  obtain_dep ⟨_, Y, union, sub⟩ := (read b).mp hbD
  exact ⟨b, Y, hb, union, sub⟩

end YesMetaZFC.SetTheory.Stationary
