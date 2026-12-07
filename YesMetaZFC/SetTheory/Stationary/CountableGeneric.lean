import YesMetaZFC.SetTheory.Stationary.CaptureCondition
import YesMetaZFC.SetTheory.Stationary.FullSeedGeneric
import YesMetaZFC.SetTheory.Stationary.FullTowerLos
import YesMetaZFC.SetTheory.Stationary.CountableRestriction

section _merged_0_CaptureSeed
/-! # SH14 捕获见证通过真实种子回到泛型

在原始商中把主条件的交迹种子代入捕获公式。见证属于该种子，故是某个实际
地面条件的常值像；其支撑交迹与对应小种子相同，种子判据遂给地面泛型成员。
不使用商的良基性或预先假定限制泛型。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m W)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
include hω rank carrier order generic

/-- 种子捕获的实际地面回收；支撑只要求落在原种子的载体内。 -/
theorem ft_capture_seed_l {a U D : M.Domain} (ga : G a) (union : M.IsUnionOf U a)
    (inside : M.mem D U) (valid : ∀ b, M.mem b D → M.mem b P)
    (support : ∀ b, M.mem b D → ∀ z, M.mem z b → M.MemberSubset z U)
    (capture : ∀ X, M.mem X a → M.mem D X → Ch_capture_d D X) :
    ∃ b, M.mem b D ∧ G b := by
  obtain_dep ⟨s,_,_,seed⟩ := ft_seed_rep_l 𝕀 Z₀ ga union (fun _ h => h)
  obtain_dep ⟨ja,ia⟩ := ft_image_total_l Z₀ order generic a
  obtain_dep ⟨jD,iD⟩ := ft_image_total_l Z₀ order generic D
  let φ : Formula 1 2 := Formula.forallMem (.bound 0)
    (.imp (.mem (.bound 2) .newest) (ch_capture_m (.bound 2) .newest))
  let ρ : Env M 2 := ⟨fun i => [a,D].get i,fun _ => a⟩
  let σ : Env N 2 := ⟨fun i => [ja,jD].get i,fun _ => ja⟩
  have source : Formula.satisfies ρ φ := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,ch_capture_sat_l]
    exact capture
  have target := (ft_project_elementary_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic φ
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) ρ σ (Fin.cases ia (Fin.cases iD (fun i => Fin.elim0 i)))).mpr source
  have all : ∀ X, (N).mem X ja → (N).mem jD X → Ch_capture_d jD X := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,ch_capture_sat_l] at target
    exact target
  have hs := (ft_seed_generic_l Z₀ order generic (generic.proper a ga).1 union seed ia).mpr ga
  have hd := (ft_seed_exact_l hZFC hω rank carrier order generic seed jD).mpr ⟨D,inside,iD⟩
  obtain_dep ⟨q,hqD,hqS,t,ht,hit⟩ := all (ft_class_l Z₀ order generic s) hs hd
  obtain_dep ⟨b,_,ib⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seed q).mp hqS
  have hbD := (ft_image_member_l Z₀ order generic (fun _ hq => ft_generic_point_l Z₀ carrier generic hq) ib iD).mp hqD
  obtain_dep ⟨B,unionB⟩ := KP.exists_union (ZF.modelsKP Z₀) b
  have sub : M.MemberSubset B U := fun x hx => ((unionB x).mp hx).elim fun z hz => support b hbD z hz.1 x hz.2
  obtain_dep ⟨r,_,_,seedB⟩ := ft_seed_rep_l 𝕀 Z₀ ga union sub
  obtain_dep ⟨jB,iB⟩ := ft_image_total_l Z₀ order generic B
  let ψ : Formula 1 2 := Formula.isUnion (.bound 0) (.bound 1)
  let τ : Env M 2 := ⟨fun i => [B,b].get i,fun _ => b⟩
  let ν : Env N 2 := ⟨fun i => [jB,q].get i,fun _ => q⟩
  have imageUnion : (N).IsUnionOf jB q := by
    have h := (ft_project_elementary_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic ψ
      (by simp -implicitDefEqProofs [ψ]) τ ν (Fin.cases iB (Fin.cases ib (fun i => Fin.elim0 i)))).mpr
      ((Formula.satisfies_isUnion_iff τ (.bound 0) (.bound 1)).mpr unionB)
    exact (Formula.satisfies_isUnion_iff ν (.bound 0) (.bound 1)).mp h
  have eq : t = ft_class_l Z₀ order generic r := by
    apply (ft_extensional_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic).eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain_dep ⟨y,_,iy⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seed x).mp (hit.1 x hx)
      have hyB := (ft_image_member_l Z₀ order generic (fun _ hq => ft_generic_point_l Z₀ carrier generic hq) iy iB).mp ((imageUnion x).mpr (hit.2.1 x hx))
      exact (ft_seed_exact_l hZFC hω rank carrier order generic seedB x).mpr ⟨y,hyB,iy⟩
    · intro hx
      obtain_dep ⟨y,hyB,iy⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seedB x).mp hx
      have hxS := (ft_seed_exact_l hZFC hω rank carrier order generic seed x).mpr ⟨y,sub y hyB,iy⟩
      obtain_dep ⟨z,hz,hxz⟩ := (imageUnion x).mp ((ft_image_member_l Z₀ order generic (fun _ hq => ft_generic_point_l Z₀ carrier generic hq) iy iB).mpr hyB)
      exact hit.2.2 z hz x hxz hxS
  exact ⟨b,hbD,(ft_seed_generic_l Z₀ order generic (valid b hbD) unionB seedB ib).mp (eq ▸ ht)⟩

/-- SH14 的每个实际低预稠密集被上方泛型真实命中。 -/
theorem sh14_predense_hit_l {a U η i δ V D : M.Domain}
    (ga : G a) (union : M.IsUnionOf U a) (members : ∀ X, M.mem X a → Sh14_d 𝕀 ω η U X)
    (edge : Rd_entry_d i δ η) (low : V_d 𝕀 δ V) (sub : M.MemberSubset V U)
    (inside : M.mem D U) (valid : ∀ b, M.mem b D → Ct_cond_d 𝕀 ω V b)
    (above : M.MemberSubset V W) (dense : Ct_predense_d 𝕀 ω V D) :
    ∃ b, M.mem b D ∧ G b := by
  apply ft_capture_seed_l hZFC hω rank carrier order generic ga union inside
  · exact fun b hb => (carrier b).mpr ⟨above b (valid b hb).1.1,(valid b hb).1.2⟩
  · intro b hb z hz x hx
    exact sub x (v_transitive_l 𝕀 low z (v_transitive_l 𝕀 low b (valid b hb).1.1 z hz) x hx)
  · intro X hX hD
    exact (members X hX).2.2.2 i δ V D edge low hD (fun b hb => (valid b hb).1.1) dense

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CaptureSeed

section _merged_1_CountableGeneric
/-! # SH14 条件下真实低塔限制的泛型性

把某个条件下的相对稠密集补成全塔预稠密集：其余部分恰为与该条件不相容的条件。
SH14 种子回收命中补集，而真实低塔共同加强排除不相容分支。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 相对稠密集在不相容锥上补全为实际预稠密集，保留全部低条件。 -/
theorem ct_relative_predense_l (hZF : M.Models ZF) {ω V Q S p D : M.Domain}
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (hp : M.mem p Q) (dense : Dense_d M Q S Q (fun q => M.mem q D) p) :
    ∃ A, Ct_predense_d I ω V A ∧
      ∀ q, M.mem q A ↔ M.mem q Q ∧ (M.mem q D ∨ ¬ Ct_compatible_d I ω V p q) := by
  classical
  let φ : UnarySchema 4 := { code := closedₛ (.disj (.mem .newest (.bound 4))
    (.neg (ct_compatible_m (𝒞 := 𝒞) (.bound 1) (.bound 2) (.bound 3) .newest))) }
  let ρ : Env M 4 := ⟨fun i => [ω,V,p,D].get i,fun _ => p⟩
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d hZF φ ρ Q
  have read q : M.mem q A ↔ M.mem q Q ∧ (M.mem q D ∨ ¬ Ct_compatible_d I ω V p q) := by
    refine (sep q).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,ct_compatible_sat_l I hZF.1]
    rfl
  refine ⟨A,fun q hq => ?_,read⟩
  have hqQ := (carrier q).mpr hq
  by_cases compat : Ct_compatible_d I ω V p q
  · obtain_dep ⟨c,hc,cp,cq⟩ := compat
    have hcQ := (carrier c).mpr hc
    obtain_dep ⟨d,hd,hdD⟩ := dense c ⟨hcQ,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) Q (eq ▸ hcQ),
      (order c p).mpr ⟨hcQ,hp,cp⟩⟩
    have dc := ((order d c).mp hd.2.2).2.2
    have condition := (carrier d).mp hd.1
    obtain_dep ⟨_,X,_,union,_⟩ := condition.1
    exact_pack ⟨d,(read d).mpr ⟨hd.1,Or.inl hdD⟩,condition,d,condition,
      ft_le_trans_l hZF.1 dc cq,ft_le_refl_l union⟩
  · obtain_dep ⟨_,X,_,union,_⟩ := hq.1
    exact_pack ⟨q,(read q).mpr ⟨hqQ,Or.inr compat⟩,hq,q,hq,ft_le_refl_l union,ft_le_refl_l union⟩

omit I in
/-- 原全塔泛型含 SH14 条件时，其实际低塔限制满足完整相对泛型判据。 -/
theorem sh14_restriction_generic_l (hZFC : M.Models ZFC)
    {ω m W P R a U K η i δ V Q S : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m W)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M P R P G) (ga : G a) (union : M.IsUnionOf U a)
    (members : ∀ X, M.mem X a → Sh14_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω η U X)
    (power : M.IsPowerSetOf U K) (edge : Rd_entry_d i δ η) (limit : M.IsLimitOrdinal δ)
    (low : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
    (sub : M.MemberSubset V K) (above : M.MemberSubset V W)
    (small : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V Q)
    (read : ∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M := M) p q) :
    Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  have lowU : M.MemberSubset V U := fun b hb => (power b).mpr (fun x hx => sub x (v_transitive_l J low b hb x hx))
  have hit {D} (valid : M.MemberSubset D Q) (dense : Ct_predense_d J ω V D) : ∃ b, M.mem b D ∧ G b :=
    sh14_predense_hit_l hZFC hω rank carrier order generic ga union members edge low lowU
      ((power D).mpr (fun b hb => sub b ((small b).mp (valid b hb)).1.1))
      (fun b hb => (small b).mp (valid b hb)) above dense
  refine ⟨(fun p hp => ⟨hp.1,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hp.1)⟩),?_,?_,?_,?_⟩
  · obtain_dep ⟨p,hp,gp⟩ := hit (fun _ h => h) (ct_predense_carrier_l J small)
    exact ⟨p,hp,gp⟩
  · intro p q hp hq pq
    have pP := small.full_subset_l J carrier above p hp.1
    have qP := small.full_subset_l J carrier above q hq
    exact ⟨hq,generic.upward p q hp.2 qP ((order p q).mpr ⟨pP,qP,((read p q).mp pq).2.2⟩)⟩
  · intro p q hp hq
    obtain_dep ⟨r,hr,gr,rp,rq⟩ := ct_restriction_common_l Z hω limit low small carrier above order generic hp.1 hq.1 hp.2 hq.2
    exact ⟨r,⟨hr,gr⟩,(read r p).mpr ⟨hr,hp.1,rp⟩,(read r q).mpr ⟨hr,hq.1,rq⟩⟩
  · intro p hp D dense
    obtain_dep ⟨A,predense,member⟩ := ct_relative_predense_l J Z small read hp.1 dense
    obtain_dep ⟨q,hqA,gq⟩ := hit (fun q hq => ((member q).mp hq).1) predense
    obtain ⟨hq,hd|incompatible⟩ := (member q).mp hqA
    · exact ⟨q,⟨hq,gq⟩,hd⟩
    · obtain_dep ⟨r,hr,_,rp,rq⟩ := ct_restriction_common_l Z hω limit low small carrier above order generic hp.1 hq hp.2 gq
      exact (incompatible ⟨r,(small r).mp hr,rp,rq⟩).elim

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableGeneric
