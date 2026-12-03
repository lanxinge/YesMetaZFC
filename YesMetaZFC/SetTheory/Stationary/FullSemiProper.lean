import YesMetaZFC.SetTheory.Stationary.BadShellAbsolute

/-! # 全塔反射中的小壳与端延伸

大小严格低于临界点的初等壳，可以由目标内稍大的初等壳捕获预稠密任务。
端延伸以一个实际秩初段保护旧迹。秩窗口覆盖全部候选壳、大小见证和秩历史。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fsp_small_d / fsp_small_m (κ X) in M using I :=
  ⟪∃ μ ∈ κ, st_card_le(X, μ)⟫

set_predicate Fsp_extend_d / fsp_extend_m (ω κ K U E X) in M using I :=
  ⟪∃ Y, Bh_elem_d(ω, U, Y) ∧ Fsp_small_d(κ, Y) ∧ X ⊆ Y ∧ Ch_capture_d(E, Y) ∧
    ∃ β P, β ∈ κ ∧ v_sat_l(β, P) ∧ Ch_end_d(K, P, X, Y)⟫

set_predicate Fsp_bad_d / fsp_bad_m (ω κ K U E X) in M using I :=
  ⟪Bh_elem_d(ω, U, X) ∧ Fsp_small_d(κ, X) ∧ κ ∈ X ∧ E ∈ X ∧ ¬ Fsp_extend_d(ω, κ, K, U, E, X)⟫

/-- 失败点在真实幂集中分离。 -/
theorem fsp_bad_exists_l (Z : M.Models ZF) (ω κ K U E : M.Domain) :
    ∃ B, ∀ X, M.mem X B ↔ Fsp_bad_d I ω κ K U E X := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z U
  let ρ : Env M 5 := ⟨fun i => [E,U,K,κ,ω].get i,fun _ => U⟩
  let φ : UnarySchema 5 :=
    {code := closedₛ (fsp_bad_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat X : φ.denote ρ X ↔ Fsp_bad_d I ω κ K U E X := readₛ fsp_bad_sat_l I Z.1 ..
  obtain ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ P
  exact ⟨B,fun X => (sep X).trans ((and_congr_right fun _ => sat X).trans
    (and_iff_right_of_imp fun h => (power X).mpr (h.1.subset_l I)))⟩

end

variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local notation "𝒩" => rt_model_l N nn
local notation "I" => kp_pair_l (ZF.modelsKP hZF)
local notation "J" => kp_pair_l (ZF.modelsKP native)
include trans native
variable {ℓ V : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V) (cover : M.MemberSubset V N)
include limit rank cover

theorem fsp_small_native_l (k X : (𝒩).Domain) (hk : M.mem k.val V) (hx : M.mem X.val V) :
    Fsp_small_d J k X ↔ Fsp_small_d I k.val X.val := by
  have read (μ : (𝒩).Domain) (hμ : M.mem μ.val k.val) := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases X (fun _ => μ),fun _ => X⟩
    exact (Formula.satisfies_cardinalLessOrEqual_iff J native.1 ρ .newest (.bound 1)).symm.trans
      (cw_countable_absolute_l hZF limit rank cover trans nn ρ .newest (.bound 1) hx
        (v_transitive_l I rank k.val hk μ.val hμ))
  constructor
  · rintro ⟨μ,hμ,small⟩
    exact ⟨μ.val,hμ,(read μ hμ).mp small⟩
  · rintro ⟨μ,hμ,small⟩
    let μ' : (𝒩).Domain := ⟨μ,trans k.val k.property μ hμ⟩
    exact ⟨μ',hμ,(read μ' hμ).mpr small⟩

/-- 候选端延伸及大小见证在同一窗口中双向存在。 -/
theorem fsp_extend_native_l (w k K U E Z : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Fsp_extend_d J w k K U E Z ↔ Fsp_extend_d I w.val k.val K.val U.val E.val Z.val := by
  have count (Y : (𝒩).Domain) (yu : M.MemberSubset Y.val U.val) :=
    fsp_small_native_l hZF trans nn native limit rank cover k Y hkV (v_subset_mem_l I rank hUV yu)
  have capture (Y : (𝒩).Domain) : Ch_capture_d E Y ↔ Ch_capture_d E.val Y.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases Y (fun _ => E),fun _ => E⟩
    exact (ch_capture_sat_l ρ (.bound 1) .newest).symm.trans
      ((rt_model_delta_l trans nn (ch_capture_delta_l (.bound 1) .newest) ρ).trans (ch_capture_sat_l ..))
  have endTrace (P Y : (𝒩).Domain) : Ch_end_d K P Z Y ↔ Ch_end_d K.val P.val Z.val Y.val := by
    let ρ : Env 𝒩 4 := ⟨Fin.cases Y (Fin.cases Z (Fin.cases P (fun _ => K))),fun _ => K⟩
    exact (ch_end_sat_l ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
      ((rt_model_delta_l trans nn (ch_end_delta_l (.bound 3) (.bound 2) (.bound 1) .newest) ρ).trans (ch_end_sat_l ..))
  have kℓ := ZF.v_ordinal_height_l hZF rank hk hkV
  have lowRank (β P : (𝒩).Domain) (hβ : M.mem β.val k.val) :
      V_d J β P ↔ V_d I β.val P.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases P (fun _ => β),fun _ => β⟩
    exact (v_sigma_sat_l (ZF.modelsKP native) ρ (.bound 1) .newest).symm.trans
      (cw_rank_absolute_l hZF limit rank cover trans nn ρ (.bound 1) .newest
        (limit.1.transitive k.val kℓ β.val hβ))
  constructor
  · rintro ⟨Y,elem,small,sub,cap,β,P,hβ,hP,ending⟩
    have ey := (bh_elem_native_l hZF trans nn native w U Y hω).mp elem
    exact ⟨Y.val,ey,(count Y (ey.subset_l I)).mp small,(rt_member_subset_l trans nn Z Y).mp sub,
      (capture Y).mp cap,β.val,P.val,hβ,(lowRank β P hβ).mp hP,(endTrace P Y).mp ending⟩
  · rintro ⟨Y,elem,small,sub,cap,β,P,hβ,hP,ending⟩
    have hY := cover Y (v_subset_mem_l I rank hUV (elem.subset_l I))
    have hβN := trans k.val k.property β hβ
    have hPN := cover P (ZF.v_mem_l I hZF hP rank (limit.1.transitive k.val kℓ β hβ))
    exact ⟨⟨Y,hY⟩,(bh_elem_native_l hZF trans nn native w U ⟨Y,hY⟩ hω).mpr elem,
      (count ⟨Y,hY⟩ (elem.subset_l I)).mpr small,(rt_member_subset_l trans nn Z ⟨Y,hY⟩).mpr sub,
      (capture ⟨Y,hY⟩).mpr cap,⟨β,hβN⟩,⟨P,hPN⟩,hβ,(lowRank _ _ hβ).mpr hP,(endTrace _ _).mpr ending⟩

/-- 临界点以下的候选壳及其端延伸都在同一秩窗口内可读。 -/
theorem fsp_bad_native_l (w k K U E Z : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Fsp_bad_d J w k K U E Z ↔ Fsp_bad_d I w.val k.val K.val U.val E.val Z.val := by
  unfold Fsp_bad_d
  rw [bh_elem_native_l hZF trans nn native w U Z hω,
    fsp_extend_native_l hZF trans nn native limit rank cover w k K U E Z hω hk hkV hUV]
  apply and_congr_right
  intro elem
  apply and_congr_left
  intro _
  exact fsp_small_native_l hZF trans nn native limit rank cover k Z hkV
    (v_subset_mem_l I rank hUV (elem.subset_l I))

end YesMetaZFC.SetTheory.Stationary
