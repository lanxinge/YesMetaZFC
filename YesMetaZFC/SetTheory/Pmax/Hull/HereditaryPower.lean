import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.SetTheory.Card.PowerBound

/-! # 强极限遗传片段及其坍塌中的实际幂集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原幂集的成员是小传递闭包的子集，整体由该传递闭包的实际幂集界住。 -/
theorem mh_power_hmem_l {θ K A P : M.Domain} (lim : M.IsLimitOrdinal θ)
    (strong : M.IsStrongLimitCardinal I θ) (hK : H_d I θ K) (aK : M.mem A K)
    (pow : M.IsPowerSetOf P A) : M.mem P K := by
  obtain_dep ⟨T,μ,tc,μθ,size⟩ := (hK A).mp aK
  obtain_dep ⟨U,up⟩ := ZF.exists_powerSet Z T
  obtain_dep ⟨ν,νθ,uν⟩ := ZF.strong_power_bound_l I Z strong μθ size up
  have tr : M.TransitiveSet U := fun x hx y hy =>
    (up y).mpr (tc.1 y ((up x).mp hx y hy))
  have sub : M.MemberSubset P U := fun x hx =>
    (up x).mpr (fun y hy => tc.1 A tc.2.1 y ((pow x).mp hx y hy))
  exact (hK P).mpr (ZF.hmem_of_subset_l I Z lim tr sub νθ uν)

private theorem mh_power_model_l {K c R : M.Domain} (src : Smem_d I c K R) (tr : M.TransitiveSet K)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (P A : Term n) :
    Formula.satisfies ρ (Formula.isPowerSet P A) ↔
      ∀ x : (smdl_structure_l I (R := R) src.1.2.1).Domain,
        M.mem x.val (P.eval ρ).val ↔ M.MemberSubset x.val (A.eval ρ).val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have sub {n} (η : Env L n) (s t : Term n) : Formula.satisfies η (Formula.subset s t) ↔
      M.MemberSubset (s.eval η).val (t.eval η).val := by
    have delta : (Formula.subset s t).IsDelta0 := .atom _ _ _
    have eq := (smem_delta_image_l I src tr delta η).trans (Formula.satisfies_subset_iff (image_env_l Subtype.val η) s t)
    simpa only [@eval_image_env_l L M Subtype.val, Structure.MemberSubset] using eq
  simp only [Formula.isPowerSet, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, smem_member_l I src.1 src.2, sub, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 若原幂集已经在较小片段中，沿同一实际坍塌取得它的内部实现。 -/
theorem mh_given_power_collapse_l {ω K c R N d S j A B Q : M.Domain}
    (hw : M.IsOmega ω) (dst : Smem_d I c K R) (trK : M.TransitiveSet K)
    (src : Smem_d I d N S) (trN : M.TransitiveSet N) (map : Smap_d I ω d c N K j)
    (ab : Rd_entry_d A B j) (qK : M.mem Q K) (pow : M.IsPowerSetOf Q B) :
    ∃ P, M.mem P N ∧ Rd_entry_d P Q j ∧ ∀ x, M.mem x P ↔ M.mem x N ∧ M.MemberSubset x A := by
  let K₀ := smdl_structure_l I (R := R) dst.1.2.1
  let N₀ := smdl_structure_l I (R := S) src.1.2.1
  have aN := map.1.1.input_mem_of_pairMember ab
  have bK := map.1.1.output_mem_of_pairMember ab
  let ρ : Env N₀ 1 := ⟨fun _ => ⟨A,aN⟩,fun _ => ⟨A,aN⟩⟩
  let η : Env K₀ 1 := ⟨fun _ => ⟨B,bK⟩,fun _ => ⟨B,bK⟩⟩
  let φ : Formula 1 2 := Formula.isPowerSet .newest (.bound 1)
  have valid : Formula.satisfies (η.push ⟨Q,qK⟩) φ :=
    (mh_power_model_l Z dst trK (η.push ⟨Q,qK⟩) .newest (.bound 1)).mpr fun x => pow x.val
  have move := smap_source_l I Z hw src.1 dst.1 map (.existsE φ) (Formula.isPowerSet_freeClosed _ _ rfl rfl) ρ η (fun _ => ab)
  obtain_dep ⟨P,hP⟩ := (Formula.satisfies_exists_iff _ _).mp
    (move.mpr ((Formula.satisfies_exists_iff _ _).mpr ⟨⟨Q,qK⟩,valid⟩))
  obtain_dep ⟨D,pD⟩ := (map.1.1.2.1 P.val).mp P.property
  have dK := map.1.1.output_mem_of_pairMember pD
  have moved := (smap_source_l I Z hw src.1 dst.1 map φ (Formula.isPowerSet_freeClosed _ _ rfl rfl)
    (ρ.push P) (η.push ⟨D,dK⟩) (Fin.cases pD (fun _ => ab))).mp hP
  have exactD := (mh_power_model_l Z dst trK (η.push ⟨D,dK⟩) .newest (.bound 1)).mp moved
  have dQ : D = Q := Z.1.eq_of_same_members _ _ (fun x =>
    ⟨fun hx => (pow x).mpr ((exactD ⟨x,trK D dK x hx⟩).mp hx),
      fun hx => (exactD ⟨x,trK Q qK x hx⟩).mpr ((pow x).mp hx)⟩)
  have read := (mh_power_model_l Z src trN (ρ.push P) .newest (.bound 1)).mp hP
  exact ⟨P.val,P.property,dQ ▸ pD,fun x => ⟨fun h => ⟨trN P.val P.property x h,
    (read ⟨x,trN P.val P.property x h⟩).mp h⟩,fun ⟨h,sub⟩ => (read ⟨x,h⟩).mpr sub⟩⟩

/-- 强极限片段为每个对象提供原幂集，沿同一个坍塌逐对象构造原生幂集。 -/
theorem mh_power_collapse_l {ω θ K c R N d S j : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (strong : M.IsStrongLimitCardinal I θ) (hK : H_d I θ K)
    (dst : Smem_d I c K R) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) :
    ∀ A, M.mem A N → ∃ P, M.mem P N ∧ ∀ x, M.mem x P ↔ M.mem x N ∧ M.MemberSubset x A := by
  intro A aN
  obtain_dep ⟨B,bK,ab⟩ := map.1.1.2.2 A aN
  obtain_dep ⟨Q,pow⟩ := ZF.exists_powerSet Z B
  obtain_dep ⟨P,pN,_,read⟩ := mh_given_power_collapse_l Z hw dst (ZF.h_transitive_l I Z hK) src trN map ab
    (mh_power_hmem_l Z lim strong hK bK pow) pow
  exact ⟨P,pN,read⟩

end YesMetaZFC.SetTheory.Pmax
