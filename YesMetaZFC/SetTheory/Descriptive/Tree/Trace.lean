import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部实数投影与相对补

投影量化的是模型内 Baire 空间的成员；关系自身也是模型中的集合。
投影、补以及先补后投影都有原公式、实际集合输出和唯一性。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Cm_d / cm_m (B K L) in M :=
  ⟪∀ x, x ∈ L ↔ x ∈ B ∧ x ∉ K⟫

omit I in
theoremₛ cm_exists_l (hKP : M.Models KP) (B K : M.Domain) : ∃ L, Cm_d B K L := KP.difference_exists_d hKP K B
omit I in
theoremₛ cm_unique_l (hE : Extensional M) {B K L V : M.Domain} (h : Cm_d B K L) (k : Cm_d B K V) : L = V :=
  hE.eq_of_same_members L V (fun x => (h x).trans (k x).symm)
omit I in
theoremₛ cm_symm_l .. (hK : M.MemberSubset K B) (h) : Cm_d B L K := by
  classical
  intro x
  exact ⟨fun hx => ⟨hK x hx, fun hl => ((h x).mp hl).2 hx⟩,
    fun ⟨hx, hn⟩ => Classical.byContradiction (fun hk => hn ((h x).mpr ⟨hx, hk⟩))⟩

set_predicate Prv_d / prv_m (B J R x) in M using I :=
  ⟪∃ y z, y ∈ B ∧ z ∈ B ∧ Rp_d(J, x, y, z) ∧ z ∈ R⟫

set_predicate Pr_d / pr_m (B J R K) in M using I :=
  ⟪∀ x, x ∈ K ↔ x ∈ B ∧ Prv_d(B, J, R, x)⟫

theoremₛ pr_exists_l (hZF : M.Models ZF) (B J R : M.Domain) : ∃ K, Pr_d I B J R K := by
  obtainₛ K, hK := ⟪x ∈ B | Prv_d(B, J, R, x)⟫ using I
  exact ⟨K, hK⟩

theoremₛ pr_unique_l (hE) {B J R K L} (h : Pr_d I B J R K) (k : Pr_d I B J R L) : K = L :=
  hE.eq_of_same_members K L (fun x => (h x).trans (k x).symm)

theoremₛ pr_mono_l {B J R Q K L} (h) (k : Pr_d I B J Q L)
    (hRQ : M.MemberSubset R Q) : M.MemberSubset K L := by
  intro x hx
  obtain_dep ⟨hxB, y, z, hy, hz, hp, hr⟩ := (h x).mp hx
  exact (k x).mpr ⟨hxB, y, z, hy, hz, hp, hRQ z hr⟩

set_predicate Pstep_d / pstep_m (B J K L) in M using I :=
  ⟪∃ C, Cm_d(B, K, C) ∧ Pr_d(B, J, C, L)⟫

theoremₛ pstep_exists_l (hZF B J K) : ∃ L, Pstep_d I B J K L := by
  obtain_dep ⟨C, hC⟩ := cm_exists_l (ZF.modelsKP hZF) B K
  obtain_dep ⟨L, hL⟩ := pr_exists_l I hZF B J C
  exact ⟨L, C, hC, hL⟩

theoremₛ pstep_unique_l (hE) {B J K L V} (h : Pstep_d I B J K L) (k : Pstep_d I B J K V) : L = V := by
  obtain_dep ⟨C, hC, hL⟩ := h
  obtain_dep ⟨D, hD, hV⟩ := k
  exact pr_unique_l I hE hL (cm_unique_l hE hD hC ▸ hV)

end YesMetaZFC.SetTheory.Descriptive

/-! ## 内部子空间的迹与点类集合

交集、相对补和点类取迹均用模型内部的实际集合表示，供解析和射影层共同使用。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Tr_d / tr_m (X K L) in M :=
  ⟪∀ x, x ∈ L ↔ x ∈ X ∧ x ∈ K⟫

theoremₛ tr_exists_l (hKP : M.Models KP) (X K : M.Domain) : ∃ L, Tr_d X K L := KP.intersection_exists_d hKP X K
theoremₛ tr_unique_l (hE : Extensional M) {X K L U : M.Domain} (h : Tr_d X K L) (k : Tr_d X K U) : L = U :=
  hE.eq_of_same_members L U (fun x => (h x).trans (k x).symm)

theoremₛ tr_compl_l {B X K L U V} (hX : M.MemberSubset X B) (h : Cm_d B K L)
    (hU : Tr_d X K U) (hV : Tr_d X L V) : Cm_d X U V := by
  intro x
  refine (hV x).trans (and_congr_right fun hx => ?_)
  exact ((h x).trans ⟨And.right, fun hn => ⟨hX x hx, hn⟩⟩).trans
    (not_congr ((hU x).trans ⟨And.right, fun hk => ⟨hx, hk⟩⟩)).symm

set_predicate Rclass_d / rclass_m (X C K) in M :=
  ⟪∃ L ∈ C, Tr_d(X, L, K)⟫

theoremₛ rclass_collection_l (hZF : M.Models ZF) (X C : M.Domain) : ∃ D, ∀ K, M.mem K D ↔ Rclass_d X C K := by
  obtainₛ D, hD := ⟪K ∈ C ↦ L | Tr_d(X, K, L)⟫
  case total => exact fun K _ => tr_exists_l (ZF.modelsKP hZF) X K
  case unique => exact fun _ _ _ _ h k => tr_unique_l hZF.1 h k
  exact ⟨D, hD⟩

end YesMetaZFC.SetTheory.Descriptive
