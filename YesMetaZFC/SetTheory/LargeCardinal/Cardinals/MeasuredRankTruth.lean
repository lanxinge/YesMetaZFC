import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerInaccessible
import YesMetaZFC.Model.SetTheory.Truth.SetTruthReals
open scoped YesMetaZFC.Tactic.Slim

/-! # 在可测基数以下保留一个指定的秩层查询

恒等种子处的累积层逐点等于原秩层的常值像。因而任意给定公式的
集合结构真值与不可达性在同一正规测度下同时反射。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {κ U : M.Domain} (ultra : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (And.left ultra) (ZFC.models_zf_l CM)

theoremₛ Nu_copy_d.truth_l {X} {Y : N.Domain} (cp : Nu_copy_d CM ultra X Y)
    {n} {φ : Formula 1 n} {x : Fin n → M.Domain} (truth : St_d X φ x) :
    ∃ y : Fin n → N.Domain, (∀ i, Nu_image_d I ultra.1 (x i) (y i)) ∧ St_d Y φ y := by
  obtain ⟨ne,ρ,values,sat⟩ := truth
  let A := rt_model_l X ne
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun a : A.Domain => nu_image_total_l I ultra.1 Z a.val)
  have inside a := (cp (u a)).mpr ⟨a.val,a.property,hu a⟩
  have live : Nonempty {b // N.mem b Y} := ne.elim fun a => ⟨⟨u a,inside a⟩⟩
  let B := rt_model_l Y live
  let j : A.Domain → B.Domain := fun a => ⟨u a,inside a⟩
  have onto : Function.Surjective j := by
    intro b
    obtain ⟨a,ha,ab⟩ := (cp b.val).mp b.property
    exact ⟨⟨a,ha⟩,Subtype.ext ((nu_image_eq_l I ultra.1 ultra.2.1 (hu ⟨a,ha⟩) ab).mpr rfl)⟩
  have mem a b : A.mem a b ↔ B.mem (j a) (j b) :=
    (nu_image_member_l I ultra.1 ultra.2.1 (hu a) (hu b)).symm
  exact ⟨fun i => u (ρ.bound i),fun i => values i ▸ hu _,live,image_env_l j ρ,fun _ => rfl,
    (formula_image_l j onto mem φ ρ).mp sat⟩

variable (h : M.Models ZF) {n : Nat} (φ : Formula 1 n) (hc : φ.FreeClosed) in
set_predicate Nm_truth_d / nm_truth_m (θ x:n) in M using h,h.1,(kp_pair_l (ZF.modelsKP h)),φ,hc :=
  ⟪∃ X, v_sat_l(θ,X) ∧ st_sat_l(X,x)⟫

omit ultra in
theoremₛ nm_rank_truth_l {ω κ V} (hw : M.IsOmega ω) (meas : Measurable_d I κ)
    (rank : V_d I κ V) {n} {φ : Formula 1 n} (hc : φ.FreeClosed) {x : Fin n → M.Domain}
    (sat : St_d V φ x) :
    ∃ α X, M.mem α κ ∧ M.mem ω α ∧ M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α ∧
      V_d I α X ∧ St_d X φ x := by
  have reg := meas.regular_l I Z
  have strong := meas.strong_limit_l I CM
  obtain ⟨U,hU,hn,complete,normal⟩ := measurable_normal_l I (ZFC.models_zfdc_l CM) meas
  have above : M.mem ω κ := by
    obtain ⟨_,v,_,hv,vk,_⟩ := meas
    exact hv.eq_l Z.1 hw ▸ vk
  let N := nu_structure_l I hU.1 Z
  have zn := ZFC.models_zf_l (nu_models_zfc_l CM hU)
  obtain ⟨C,cu,points,_⟩ := nm_inaccessible_reflect_l CM hw above reg strong hU hn complete normal
  have ok := reg.isCardinal.1
  obtain ⟨B,copy,_⟩ := nu_rank_transitive_copy_l CM hU hw above ok hn complete normal rank
  obtain ⟨s,id⟩ := nu_identity_exists_l Z κ
  haveₛ rk := nu_rank_identify_l via []
  obtain ⟨y,images,moved⟩ := copy.truth_l CM hU sat
  let ρ : Env M n := ⟨x,fun _ => ω⟩
  let η : Env N n := ⟨y,fun _ => B⟩
  let ψ := nm_truth_m φ (.newest : Term (n+1)) (fun i => .bound i.succ)
  have closed : ψ.FreeClosed := nm_truth_m_freeClosed φ _ _ hc rfl (fun _ => rfl)
  obtain ⟨D,read,test⟩ := nu_reflect_l CM hU ψ closed ρ η images id
  have du := test.mp ((nm_truth_sat_l zn φ hc _ .newest (fun i => .bound i.succ)).mpr ⟨B,rk,moved⟩)
  obtain ⟨A,au,ac,ad⟩ := hU.1.2.2.2 C D cu du
  obtain ⟨α,ha⟩ := hU.2.1 A au
  obtain ⟨ak,wa,ra,sa⟩ := (points α).mp (ac _ ha)
  obtain ⟨X,rx,h⟩ := (nm_truth_sat_l Z φ hc (ρ.push α) .newest (fun i => .bound i.succ)).mp
    ((read α).mp (ad _ ha)).2
  exact ⟨α,X,ak,wa,ra,sa,rx,h⟩

end YesMetaZFC.SetTheory.LargeCardinal
