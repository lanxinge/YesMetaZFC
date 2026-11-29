import YesMetaZFC.SetTheory.Stationary.CaptureCondition
import YesMetaZFC.SetTheory.Stationary.FullSeedGeneric
import YesMetaZFC.SetTheory.Stationary.FullTowerLos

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
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m W)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
include hω rank carrier order generic

/-- 种子捕获的实际地面回收；支撑只要求落在原种子的载体内。 -/
theorem ft_capture_seed_l {a U D : M.Domain} (ga : G a) (union : M.IsUnionOf U a)
    (inside : M.mem D U) (valid : ∀ b, M.mem b D → M.mem b P)
    (support : ∀ b, M.mem b D → ∀ z, M.mem z b → M.MemberSubset z U)
    (capture : ∀ X, M.mem X a → M.mem D X → Ch_capture_d D X) :
    ∃ b, M.mem b D ∧ G b := by
  obtain ⟨s,_,_,seed⟩ := ft_seed_rep_l 𝕀 Z₀ ga union (fun _ h => h)
  obtain ⟨ja,ia⟩ := ft_image_total_l Z₀ order generic a
  obtain ⟨jD,iD⟩ := ft_image_total_l Z₀ order generic D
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
  obtain ⟨q,hqD,hqS,t,ht,hit⟩ := all (ft_class_l Z₀ order generic s) hs hd
  obtain ⟨b,_,ib⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seed q).mp hqS
  have hbD := (ft_image_member_l Z₀ order generic (fun _ hq => ft_generic_point_l Z₀ carrier generic hq) ib iD).mp hqD
  obtain ⟨B,unionB⟩ := KP.exists_union (ZF.modelsKP Z₀) b
  have sub : M.MemberSubset B U := fun x hx => ((unionB x).mp hx).elim fun z hz => support b hbD z hz.1 x hz.2
  obtain ⟨r,_,_,seedB⟩ := ft_seed_rep_l 𝕀 Z₀ ga union sub
  obtain ⟨jB,iB⟩ := ft_image_total_l Z₀ order generic B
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
      obtain ⟨y,_,iy⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seed x).mp (hit.1 x hx)
      have hyB := (ft_image_member_l Z₀ order generic (fun _ hq => ft_generic_point_l Z₀ carrier generic hq) iy iB).mp ((imageUnion x).mpr (hit.2.1 x hx))
      exact (ft_seed_exact_l hZFC hω rank carrier order generic seedB x).mpr ⟨y,hyB,iy⟩
    · intro hx
      obtain ⟨y,hyB,iy⟩ := (ft_seed_exact_l hZFC hω rank carrier order generic seedB x).mp hx
      have hxS := (ft_seed_exact_l hZFC hω rank carrier order generic seed x).mpr ⟨y,sub y hyB,iy⟩
      obtain ⟨z,hz,hxz⟩ := (imageUnion x).mp ((ft_image_member_l Z₀ order generic (fun _ hq => ft_generic_point_l Z₀ carrier generic hq) iy iB).mpr hyB)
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
