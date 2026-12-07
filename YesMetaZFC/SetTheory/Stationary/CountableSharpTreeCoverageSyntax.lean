import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeCover
import YesMetaZFC.Model.Forcing.Order.TreeCertificateSyntax
import YesMetaZFC.Model.Forcing.Ground.LocalExtension
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! # 截面秩把实际小扩张中的投影覆盖收回地面 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
attribute [local simp] cr_tree_root_closed_l Formula.isRegularCardinal

/-- 供可数反射使用的有限证书。每个槽保存原树、原偏序或原名字源的实际对象。 -/
set_predicate Cr_tree_input_d / cr_tree_input_fields_m (a:62) in M using Z, Z.1, I satisfies cr_tree_input_shape_l :=
  ⟪Formula.satisfies_isOmega_iff(a[0]) ∧ Smem_d(a[1] ,a[2] ,a[3]) ∧ Formula.satisfies_isTransitive_iff(a[2]) ∧
    zc_model_sat_l(a[0] ,a[1] ,a[2] ,a[3]) ∧ a[0] ∈ a[2] ∧ a[9] ∈ a[2] ∧ Formula.satisfies_isEmpty_iff(a[8]) ∧ a[8] ∈ a[2] ∧
    a[0] ∈ a[4] ∧ Formula.satisfies_isRegularCardinal_iff(a[4]) ∧ H_d(a[4] ,a[5]) ∧ a[5] ⊆ a[2] ∧ a[6] ∈ a[5] ∧ a[7] ∈ a[5] ∧
    cond_order_sat_l(a[6] ,a[7] ,a[6]) ∧ (∃ p ∈ a[6] , ¬ esp_eq(p,a[6])) ∧
    sh_tree_sat_l(a[0] ,a[1] ,a[2] ,a[3] ,a[10] ,a[11] ,a[12] ,a[13] ,a[14] ,a[15] ,a[16] ,a[17] ,a[18] ,a[19] ,a[20] ,a[21] ,a[22] ,a[23]) ∧
    gn_tree_sat_l(a[0] ,a[2] ,a[6] ,a[7] ,a[24] ,a[25] ,a[26] ,a[27] ,a[28] ,a[29] ,a[30] ,a[31]) ∧
    jt_tree_sat_l(a[0] ,a[2] ,a[6] ,a[32] ,a[19] ,a[25] ,a[24] ,a[22] ,a[23] ,a[30] ,a[31] ,a[20] ,a[26] ,a[27] ,a[28] ,
      a[33] ,a[34] ,a[35] ,a[36] ,a[37] ,a[38] ,a[39] ,a[40] ,a[41] ,a[42] ,a[43]) ∧
    nr_tree_sat_l(a[0] ,a[2] ,a[6] ,a[7] ,a[35] ,a[42] ,a[43] ,a[44] ,a[45] ,a[46] ,a[47] ,a[48] ,
      a[49] ,a[50] ,a[51] ,a[52] ,a[53] ,a[54] ,a[55] ,a[56] ,a[57] ,a[58] ,a[59]) ∧
    jt_projection_sat_l(a[36] ,a[38] ,a[39] ,a[20] ,a[27] ,a[28] ,a[44] ,a[45]) ∧ jt_params_sat_l(a[0] ,a[2] ,a[6] ,a[7] ,a[32]) ∧
    qs_tree_shape_l[(cr_tree_root_m true)] (a[2] ,a[6] ,a[7] ,a[8] ,a[0] ,a[9] ,a[55] ,a[44] ,a[45] ,a[49] ,a[50] ,a[51] ,a[52] ,a[53] ,a[54] ,
      a[56] ,a[57] ,a[58] ,a[59] ,a[60]) ∧
    qs_tree_shape_l[(cr_tree_root_m false)] (a[2] ,a[6] ,a[7] ,a[8] ,a[0] ,a[9] ,a[55] ,a[44] ,a[45] ,a[49] ,a[50] ,a[51] ,a[52] ,a[53] ,a[54] ,
      a[56] ,a[57] ,a[58] ,a[59] ,a[61])⟫

set_predicate Cr_tree_total_d / cr_tree_total_fields_m (a:5) in M using Z, Z.1, I satisfies cr_tree_total_shape_l :=
  ⟪∀ x, fn0_sat_l(a[0] ,a[0] ,x) → tp_projection_sat_l(a[0] ,a[0] ,a[1] ,a[2] ,a[3] ,x) ∨
    tp_projection_sat_l(a[0] ,a[0] ,a[1] ,a[2] ,a[4] ,x)⟫

noncomputable def cr_tree_input_m : Formula 1 62 := cr_tree_input_fields_m Term.bound

theorem cr_tree_input_m_freeClosed : cr_tree_input_m.FreeClosed :=
  cr_tree_input_fields_m_freeClosed _ (fun _ => rfl)

theorem cr_tree_input_sat_l (hc : (cr_tree_root_m true).FreeClosed) (ρ : Env M 62) :
    Formula.satisfies ρ cr_tree_input_m ↔ Cr_tree_input_d Z ρ.bound :=
  cr_tree_input_shape_l Z hc ρ Term.bound

noncomputable def cr_tree_total_m : Formula 1 5 := cr_tree_total_fields_m Term.bound

theorem cr_tree_total_m_freeClosed : cr_tree_total_m.FreeClosed :=
  cr_tree_total_fields_m_freeClosed _ (fun _ => rfl)

theorem cr_tree_total_sat_l (ρ : Env M 5) : Formula.satisfies ρ cr_tree_total_m ↔ Cr_tree_total_d Z ρ.bound :=
  cr_tree_total_shape_l Z ρ Term.bound

set_predicate Cr_tree_cover_d / cr_tree_cover_m (a:62) bound in M using Z :=
  ⟪cr_tree_total_shape_l(rowₛ[a[0] ,a[55] ,a[58] ,a[60] ,a[61]])⟫

end

noncomputable def cr_cover_args_l : Fin 5 → Fin 62 := fun i => [0,55,58,60,61].get i

/-- 有限证书在任意实际泛型商中给出同一对树的规范像覆盖。 -/
theorem cr_tree_input_extension_l (CM : M.Models ZFC) (ρ : Env M 62)
    (data : Formula.satisfies ρ cr_tree_input_m)
    {G : M.Domain → Prop} (g : Generic_d M (ρ.bound 6) (ρ.bound 7) (ρ.bound 6) G) :
    let Z := ZFC.models_zf_l CM
    let W := extension_l M Z (ρ.bound 6) (ρ.bound 7) (ρ.bound 6) G
    ∃ (O : Cond_order_d M (ρ.bound 6) (ρ.bound 7) (ρ.bound 6))
      (j : M.Domain → W.Domain),
      (∀ t, Gval_d M (ρ.bound 6) (ρ.bound 7) (ρ.bound 6) G t (j t)) ∧
      Function.Injective j ∧ (∀ t v, W.mem v (j t) ↔ ∃ u, M.mem u t ∧ j u = v) ∧
      Cr_tree_total_d (preserves_zf_l O Z g) (fun i => j (ρ.bound (cr_cover_args_l i))) ∧
      let I := kp_pair_l (ZF.modelsKP Z)
      M.IsOmega (ρ.bound 0) ∧ M.IsCartesianProduct I (ρ.bound 55) (ρ.bound 0) (ρ.bound 48) ∧
      Fseq_space_d I (ρ.bound 0) (ρ.bound 55) (ρ.bound 58) ∧
      Tree_d (ρ.bound 58) (ρ.bound 60) ∧ Tree_d (ρ.bound 58) (ρ.bound 61) := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨hw,src,tr,cert,hwX,ha,empty,hs,above,reg,hered,sub,pV,qV,O,_,sh,gn,joint,base,proj,params,pos,neg⟩ :=
    (cr_tree_input_sat_l Z (cr_tree_root_closed_l true) ρ).mp data
  let link : Nr_link_d Z joint (ρ.bound 7) (ρ.bound 44) (ρ.bound 45) (ρ.bound 46) (ρ.bound 47) (ρ.bound 48)
      (ρ.bound 49) (ρ.bound 50) (ρ.bound 51) (ρ.bound 52) (ρ.bound 53) (ρ.bound 54) (ρ.bound 55) (ρ.bound 56)
      (ρ.bound 57) (ρ.bound 58) (ρ.bound 59) := ⟨base,proj⟩
  let N := smdl_structure_l I (R := ρ.bound 3) src.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let w : N.Domain := ⟨ρ.bound 0,hwX⟩
  let a : N.Domain := ⟨ρ.bound 9,ha⟩
  let σ : N.Domain := ⟨ρ.bound 8,hs⟩
  let p : N.Domain := ⟨ρ.bound 6,sub _ pV⟩
  let q : N.Domain := ⟨ρ.bound 7,sub _ qV⟩
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tr
  have O₀ : Cond_order_d N p q p := image_cond_order_reflect_l (ZF.modelsKP native) Z.1 Subtype.val ni nf O
  have name := name_empty_l N (KP.exists_pair (ZF.modelsKP native)) p σ
    (fun v h => empty v.val ((image_member_l Subtype.val ni nf).mpr h))
  obtain_dep ⟨b,gb⟩ := g.inhabited
  obtain_dep ⟨j,check,jf,ji⟩ := check_map_l O Z g gb
  have ground t := (gval_check_map_l O Z g gb j check t (j t)).mpr rfl
  have cover := cr_signed_extension_cover_l CM src tr w p q σ a hw cert reg above hered sub pV O₀ name sh gn
    joint link params
    ((qs_tree_sat_l Z (cr_tree_root_closed_l true) ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9)
      (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54)
      (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound 60) base).mp ((@qs_tree_shape_l M (cr_tree_root_m true) (cr_tree_root_closed_l true) Z _ ρ
      (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) (.bound 55) (.bound 44) (.bound 45)
      (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) (.bound 56) (.bound 57) (.bound 58)
      (.bound 59) (.bound 60)).mpr pos))
    ((qs_tree_sat_l Z (cr_tree_root_closed_l false) ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9)
      (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54)
      (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound 61) base).mp ((@qs_tree_shape_l M (cr_tree_root_m false) (cr_tree_root_closed_l false) Z _ ρ
      (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) (.bound 55) (.bound 44) (.bound 45)
      (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) (.bound 56) (.bound 57) (.bound 58)
      (.bound 59) (.bound 61)).mpr neg))
    g j ground
  exact_pack ⟨O,j,ground,ji,jf,cover,hw,base.letters.product,base.sequences,pos.1,neg.1⟩

private theorem cr_tree_cover_countable_l (CM : M.Models ZFC) (e : Nat → M.Domain) (onto : Function.Surjective e)
    (ρ : Env M 62) (data : Formula.satisfies ρ cr_tree_input_m) :
    Formula.satisfies ρ cr_tree_cover_m := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,O,⟨b,hb,ne⟩,_⟩ :=
    (cr_tree_input_sat_l Z (cr_tree_root_closed_l true) ρ).mp data
  obtain_dep ⟨G,g,_⟩ := internal_generic_l O e onto hb ne
  obtain_dep ⟨_,j,_,ji,jf,cover,hw,pair,space,pos,neg⟩ := cr_tree_input_extension_l CM ρ data g
  let ZW := preserves_zf_l O Z g
  have hw' := image_omega_l (hEN := ZW.1) j ji jf Z (internal_foundation_l O Z g) hw
    (fun D => KP.difference_exists_d (ZF.modelsKP ZW) D (j (ρ.bound 0)))
  apply (cr_tree_cover_sat_l Z ρ).mpr
  intro x fx
  have ff := fn0_function_l (ZF.modelsKP Z) fx
  have lifted := image_function_l (hEN := ZW.1) (hPN := KP.exists_pair (ZF.modelsKP ZW)) j ji jf ff
  have dc := ZFC.dc_l I CM hw
  have lower {B : M.Domain} (tree : Tree_d (ρ.bound 58) B) :=
    tp_projection_reflect_l Z ZW j ji jf hw hw' dc pair space tree ff
  exact (cover (j x) (fn0_of_function_l (ZF.modelsKP ZW) lifted)).imp (lower pos) (lower neg)

/-- 反射只用于找到实际泛型，返回的投影仍是原地面同一棵树的投影。 -/
theorem cr_tree_cover_reflect_l (CM : M.Models ZFC) (ρ : Env M 62) (data : Formula.satisfies ρ cr_tree_input_m) :
    Formula.satisfies ρ cr_tree_cover_m :=
  FirstOrderSemantics.countable_consequence_l cr_tree_input_m cr_tree_cover_m
    cr_tree_input_m_freeClosed cr_tree_cover_m_freeClosed (fun _ => cr_tree_cover_countable_l) CM ρ data

/-! ## 同一有限证书推出每个原正条件的力迫断言 -/

variable (Z : M.Models ZF) in
set_predicate Cr_cover_force_input_d / cr_cover_force_input_m (a:68) bound in M using Z, Z.1 :=
  ⟪cr_tree_input_shape_l(selectₛ(a,fun i : Fin 62 => (i.castLE (by decide) : Fin 68))) ∧
    a[62] ∈ a[6] ∧ ¬ esp_eq(a[62] ,a[6]) ∧
    check_sat_l(a[62] ,a[0] ,a[63]) ∧ check_sat_l(a[62] ,a[55] ,a[64]) ∧
    check_sat_l(a[62] ,a[58] ,a[65]) ∧ check_sat_l(a[62] ,a[60] ,a[66]) ∧ check_sat_l(a[62] ,a[61] ,a[67])⟫

private noncomputable def cr_cover_name_l (i : Fin 5) : Term 68 := .bound ⟨i.val + 63, by omega⟩

/-- 原正条件迫使原树覆盖全部实数。反例若存在，可数初等反射后即由原构枝定理矛盾。 -/
theorem cr_tree_cover_forces_l (CM : M.Models ZFC) (ρ : Env M 62) (data : Formula.satisfies ρ cr_tree_input_m)
    {b : M.Domain} (hb : M.mem b (ρ.bound 6)) (ne : b ≠ ρ.bound 6)
    (τ : Fin 5 → M.Domain) (names : ∀ i, Check_d M b (ρ.bound (cr_cover_args_l i)) (τ i)) :
    Forces_d M (ρ.bound 6) (ρ.bound 7) (ρ.bound 6) cr_tree_total_m ⟨τ,ρ.free⟩ b := by
  let Z := ZFC.models_zf_l CM
  let ρ' : Env M 68 := ⟨fun i => if hi : i.val < 62 then ρ.bound ⟨i.val,hi⟩ else
    if i.val = 62 then b else τ ⟨i.val - 63, by omega⟩,ρ.free⟩
  have old : (fun i : Fin 62 => ρ'.bound (i.castLE (by decide))) = ρ.bound := funext fun i => by
    simp [ρ',i.isLt]
  have rest (i : Fin 5) : (cr_cover_name_l i).eval ρ' = τ i := by
    have hi : ¬ i.val + 63 < 62 := by omega
    have he : i.val + 63 ≠ 62 := by omega
    change (if h : i.val + 63 < 62 then ρ.bound ⟨_,h⟩ else
      if i.val + 63 = 62 then b else τ ⟨_,_⟩) = τ i
    simp only [dite_eq_right hi,ite_eq_right he,Nat.add_sub_cancel]
  have raw : Formula.satisfies ρ' cr_cover_force_input_m := by
    apply (cr_cover_force_input_sat_l Z (cr_tree_root_closed_l true) ρ').mpr
    have h : Cr_tree_input_d Z (fun i : Fin 62 => ρ'.bound (i.castLE (by decide))) :=
      old.symm ▸ (cr_tree_input_sat_l Z (cr_tree_root_closed_l true) ρ).mp data
    exact_pack ⟨h,hb,ne,names 0,names 1,names 2,names 3,names 4⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,O,_⟩ := (cr_tree_input_sat_l Z (cr_tree_root_closed_l true) ρ).mp data
  have force := forces_of_countable_generics_l (Γ := ZFC) cr_tree_total_m cr_tree_total_m_freeClosed
    cr_cover_force_input_m cr_cover_force_input_m_freeClosed cr_cover_name_l
    (.bound 6) (.bound 7) (.bound 6) (.bound 62) (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN _ η O _ _ _ input G g gb ξ values => by
      obtain_dep ⟨d,_,_,c₀,c₁,c₂,c₃,c₄⟩ :=
        (cr_cover_force_input_sat_l ZN (cr_tree_root_closed_l true) η).mp input
      let η₀ : Env N 62 := ⟨fun i => η.bound (i.castLE (by decide)),η.free⟩
      have data₀ := (cr_tree_input_sat_l ZN (cr_tree_root_closed_l true) η₀).mpr d
      obtain_dep ⟨_,j,ground,_,_,cover,_⟩ := cr_tree_input_extension_l CN η₀ data₀ g
      have checks i : Check_d N (η.bound 62) (η₀.bound (cr_cover_args_l i)) ((cr_cover_name_l i).eval η) :=
        Fin.cases c₀ (Fin.cases c₁ (Fin.cases c₂ (Fin.cases c₃ (Fin.cases c₄ (fun i => Fin.elim0 i))))) i
      have eq i := (ground (η₀.bound (cr_cover_args_l i))).unique_l O ZN g
        ⟨_,_,gb,checks i,values i⟩
      let ξ' := (⟨fun i => j (η₀.bound (cr_cover_args_l i)),fun _ => j (η₀.bound 0)⟩ : Env _ 5)
      have sat := (cr_tree_total_sat_l (preserves_zf_l O ZN g) ξ').mpr cover
      exact (Formula.closed_env_l _ cr_tree_total_m_freeClosed (funext eq)).mp sat)
    Z CM ρ' O (fun i => check_name_l M (check_range_l M Z) hb (rest i ▸ names i)) hb ne raw
  exact (forces_env_l Z.1 _ cr_tree_total_m_freeClosed _ _ rest _).mp force

/-- 每个实际正条件都用原地面参数的检查名强迫覆盖。 -/
noncomputable def Cr_force_cover_d (P Q w Y F T S : M.Domain) : Prop :=
  ∀ b, M.mem b P → b ≠ P → ∃ τ : Fin 5 → M.Domain,
    (∀ i, Check_d M b ([w,Y,F,T,S].get i) (τ i)) ∧
    Forces_d M P Q P cr_tree_total_m ⟨τ,fun _ => b⟩ b

theorem cr_tree_force_cover_l (CM : M.Models ZFC) (ρ : Env M 62)
    (data : Formula.satisfies ρ cr_tree_input_m) :
    Cr_force_cover_d (ρ.bound 6) (ρ.bound 7) (ρ.bound 0)
      (ρ.bound 55) (ρ.bound 58) (ρ.bound 60) (ρ.bound 61) := by
  intro b hb ne
  let Z := ZFC.models_zf_l CM
  obtain ⟨τ,hτ⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l M Z hb (ρ.bound (cr_cover_args_l i))).imp fun _ h => h.1)
  have f : Forces_d M (ρ.bound 6) (ρ.bound 7) (ρ.bound 6) cr_tree_total_m ⟨τ,ρ.free⟩ b :=
    cr_tree_cover_forces_l CM ρ data hb ne τ hτ
  have f' : Forces_d M (ρ.bound 6) (ρ.bound 7) (ρ.bound 6) cr_tree_total_m ⟨τ,fun _ => b⟩ b :=
    (forces_env_l (B := ρ.bound 6) (R := ρ.bound 7) (z := ρ.bound 6) Z.1 _ cr_tree_total_m_freeClosed
      ⟨τ,ρ.free⟩ ⟨τ,fun _ => b⟩ (fun _ => rfl) b).mp f
  refine ⟨τ,fun i => ?_,f'⟩
  exact Fin.cases (hτ 0) (Fin.cases (hτ 1) (Fin.cases (hτ 2)
    (Fin.cases (hτ 3) (Fin.cases (hτ 4) (fun i => Fin.elim0 i))))) i

end YesMetaZFC.SetTheory.Stationary
