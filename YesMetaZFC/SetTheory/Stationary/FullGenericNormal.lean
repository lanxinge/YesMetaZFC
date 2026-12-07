import YesMetaZFC.SetTheory.Stationary.FullTowerRank
import YesMetaZFC.SetTheory.Stationary.FullNormal
import YesMetaZFC.SetTheory.Stationary.SupportProjection
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 泛型实际命中的回归常值加强

在任意旧条件的加强上先构造交迹投影与回归函数的实际复合，再由全平稳正规性
产生同支撑平稳纤维。所有这些常值加强组成一个内部稠密集；原始塔泛型的正规性
由命中此集合得到，未作为测度系统的附加字段。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- T 上所有交迹的 f 值均为同一个 x；这是纯地面一阶断言。 -/
set_predicate Ft_constant_d / ft_constant_m (X A f T) in M using I :=
  ⟪∃ x, x ∈ X ∧ ∀ z, z ∈ T → ∃ a, a ∈ A ∧ Sp_inter_d(X, z, a) ∧ st_pair_mem(a, x, f)⟫

/-- 对每个加强 q，真正构造一个平稳常值子条件；不预设泛型正规性。 -/
theorem ft_constant_refine_l (hZFC : M.Models ZFC) {ω δ V A X f q}
    (hω : M.IsOmega ω) (hV : V_d I δ V) (hX : M.IsUnionOf X A)
    (hf : M.IsSetFunctionFromTo I f A X)
    (regressive : ∀ a x, M.PairMember I a x f → M.mem x a)
    (hq : Ft_cond_d I ω V q) (below : Ft_le_d (M := M) q A) :
    ∃ T, Ft_cond_d I ω V T ∧ M.MemberSubset T q ∧ Ft_le_d (M := M) T q ∧ Ft_constant_d I X A f T := by
  have hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨hqV, Y, S, hY, stationary⟩ := hq
  obtain ⟨sub, trace⟩ := ft_le_read_l hZF.1 hY hX below
  obtain_dep ⟨g, hg, graph⟩ := sp_condition_projection_l I hZF X A q trace
  obtain_dep ⟨F, hF, comp⟩ := ZF.exists_compositionFunction hZF I hg hf
  have reg z x (edge : M.PairMember I z x F) : M.mem x z := by
    obtain_dep ⟨_, a, hza, hax⟩ := (comp z x).mp edge
    exact (((graph z a).mp hza).2 x).mp (regressive a x hax) |>.1
  have target : M.IsSetFunctionFromTo I F q Y :=
    ⟨hF.1, hF.2.1, fun z hz => (hF.2.2 z hz).imp fun x hx => ⟨sub x hx.1, hx.2⟩⟩
  obtain_dep ⟨x, T, _, hT, fiber⟩ := fs_normal_l I hZFC hω stationary target reg
  have subT : M.MemberSubset T q := fun z hz => ((fiber z).mp hz).1
  obtain ⟨condition, belowT⟩ := ft_stationary_refine_l I hZF hω hV
    ⟨hqV, Y, S, hY, stationary⟩ hY subT hT
  have values z (hz : M.mem z T) : ∃ a, M.mem a A ∧ Sp_inter_d X z a ∧ M.PairMember I a x f := by
    obtain_dep ⟨_, a, hza, hax⟩ := (comp z x).mp ((fiber z).mp hz).2
    exact ⟨a, hg.output_mem_of_pairMember hza, ((graph z a).mp hza).2, hax⟩
  obtain ⟨z, hz⟩ := hT.2.2.1
  obtain_dep ⟨a, _, _, hax⟩ := values z hz
  exact_pack ⟨T, condition, subT, belowT, x, hf.output_mem_of_pairMember hax, values⟩

/-- 常值加强的集合由分离直接构造，供已有 Generic_d.meets 调用。 -/
theorem ft_constant_set_l (hZF : M.Models ZF) (P X A f : M.Domain) : ∃ D,
    ∀ T, M.mem T D ↔ M.mem T P ∧ Ft_le_d (M := M) T A ∧ Ft_constant_d I X A f T := by
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases A (fun _ => X)), fun _ => P⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (ft_le_m .newest (.bound 2))
      (ft_constant_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest) }
  obtain ⟨D, sep⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨D, fun T => (sep T).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_conj_iff, ft_le_sat_l, ft_constant_sat_l I]
  rfl

omit I in
/-- 泛型命中实际稠密常值集，得到地面回归代表的常值加强。 -/
theorem ft_generic_normal_l (hZFC : M.Models ZFC) {ω δ V P R A X f : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
    (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (hA : G A)
    (hX : M.IsUnionOf X A)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) f A X)
    (regressive : ∀ a x,
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a x f → M.mem x a) :
    ∃ T, G T ∧ Ft_le_d (M := M) T A ∧
      Ft_constant_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) X A f T := by
  have hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨D, read⟩ := ft_constant_set_l I hZF P X A f
  have dense : Dense_d M P R P (fun T => M.mem T D) A := by
    intro q hq
    have qA := ((order q A).mp hq.2.2).2.2
    obtain_dep ⟨T, hT, sub, below, constant⟩ :=
      ft_constant_refine_l I hZFC hω hV hX hf regressive (carrier.valid q hq.1) qA
    have hTP := carrier.subset q T hq.1 sub hT
    exact ⟨T, ⟨hTP, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hTP),
      (order T q).mpr ⟨hTP, hq.1, below⟩⟩,
      (read T).mpr ⟨hTP, ft_le_trans_l hZF.1 below qA, constant⟩⟩
  obtain_dep ⟨T, hT, hTD⟩ := generic.meets A hA D dense
  exact ⟨T, hT, ((read T).mp hTD).2⟩

end YesMetaZFC.SetTheory.Stationary
