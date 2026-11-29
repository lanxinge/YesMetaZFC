import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeCoverageSyntax

/-! # 互补覆盖沿同一泛型限制进入传递源 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v

/-- 对固定的旧实数，可沿截面秩把任一侧的分支收回较小扩张。
    因此整个覆盖语句沿成员满嵌入向下保持。 -/
theorem Cr_tree_total_d.reflect_l {L : Structure.{u}} {E : Structure.{v}}
    (CL : L.Models ZFC) (ZE : E.Models ZF) (j : L.Domain → E.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, L.mem x a ∧ j x = y)
    {w H Y F T S : L.Domain} (hw : L.IsOmega w) (hw' : E.IsOmega (j w))
    (pair : L.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CL))) Y w H)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CL))) w Y F)
    (pos : Tree_d F T) (neg : Tree_d F S)
    (cover : Cr_tree_total_d ZE (fun i => [j w,j Y,j F,j T,j S].get i)) :
    Cr_tree_total_d (ZFC.models_zf_l CL) (fun i => [w,Y,F,T,S].get i) := by
  let ZL := ZFC.models_zf_l CL
  intro x real
  have fx := fn0_function_l (ZF.modelsKP ZL) real
  have fe := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j ji jf fx
  have dc := ZFC.dc_l (kp_pair_l (ZF.modelsKP ZL)) CL hw
  exact (cover (j x) (fn0_of_function_l (ZF.modelsKP ZE) fe)).imp
    (tp_projection_reflect_l ZL ZE j ji jf hw hw' dc pair space pos fx)
    (tp_projection_reflect_l ZL ZE j ji jf hw hw' dc pair space neg fx)

variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一个大泛型强迫覆盖时，其在较小传递源里的限制也覆盖。
    只要求实际源的外部可达性。局部扩张由原泛型限制的名字商给出。 -/
theorem cr_tree_local_extension_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (acc : Acc M.mem X)
    (CN : (smdl_structure_l I (R := R) src.1.2.1).Models ZFC)
    (w P Q H Y F T S : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (hw : M.IsOmega w.val)
    (pair : M.IsCartesianProduct I Y.val w.val H.val) (space : Fseq_space_d I w.val Y.val F.val)
    (pos : Tree_d F.val T.val) (neg : Tree_d F.val S.val)
    (O : Cond_order_d M P.val Q.val P.val)
    (O₀ : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) P Q P)
    {G : M.Domain → Prop} (g : Generic_d M P.val Q.val P.val G)
    (e : M.Domain → (extension_l M Z P.val Q.val P.val G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P.val Q.val P.val G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (eg : ∀ a, Gval_d M P.val Q.val P.val G a (e a))
    (cover : Cr_tree_total_d (preserves_zf_l O Z g)
      (fun i => [e w.val,e Y.val,e F.val,e T.val,e S.val].get i)) :
    let N := smdl_structure_l I (R := R) src.1.2.1
    let ZN := ZFC.models_zf_l CN
    let h := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq) (smem_full_l I src tr)
    let L := extension_l N ZN P Q P (G ∘ Subtype.val)
    ∃ k : N.Domain → L.Domain, (∀ a, Gval_d N P Q P (G ∘ Subtype.val) a (k a)) ∧
      Cr_tree_total_d (preserves_zf_l O₀ ZN h) (fun i => [k w,k Y,k F,k T,k S].get i) := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ZN := ZFC.models_zf_l CN
  let J := kp_pair_l (ZF.modelsKP ZN)
  let E := extension_l M Z P.val Q.val P.val G
  let ZE := preserves_zf_l O Z g
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tr
  let h := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf
  let L := extension_l N ZN P Q P (G ∘ Subtype.val)
  let CL := preserves_zfc_l O₀ CN h
  let ZL := ZFC.models_zf_l CL
  have wN : N.IsOmega w := by
    let nX : Nonempty {x // M.mem x X} := ⟨w⟩
    let ρ : Env (rt_model_l X nX) 1 := ⟨fun _ => w,fun _ => w⟩
    exact (Formula.satisfies_isOmega_iff (⟨ρ.bound,ρ.free⟩ : Env N 1) .newest).mp
      ((smem_formula_l I src nX (Formula.isOmega .newest) ρ).mp
        ((Formula.satisfies_isOmega_iff ρ .newest).mpr (rt_omega_l tr nX Z.1 w hw)))
  obtain ⟨Y₀,pair₀⟩ := ZF.exists_cartesianProduct ZN J w H
  have pair' := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) Subtype.val ni nf pair₀
  have eq := ni (Z.1.eq_of_same_members Y₀.val Y.val (fun x => (pair' x).trans (pair x).symm))
  subst Y₀
  obtain ⟨F₀,space₀⟩ := ZF.fseq_space_exists_l J ZN wN Y
  have space' := image_fseq_l ZN Z Subtype.val ni nf wN hw space₀
  have eq := ni (Z.1.eq_of_same_members F₀.val F.val (fun x => (space' x).trans (space x).symm))
  subst F₀
  have tree {U : N.Domain} (t : Tree_d F.val U.val) : Tree_d F U := by
    let m {a b : N.Domain} := image_member_l (M := N) (N := M) Subtype.val ni nf (a := a) (b := b)
    exact ⟨fun a ha => m.mp (t.1 _ (m.mpr ha)),fun a ha b hb below =>
      m.mp (t.2 _ (m.mpr ha) _ (m.mpr hb) ((image_subset_iff_l (M := N) (N := M) Subtype.val ni nf (a := b) (b := a)).mpr below))⟩
  obtain ⟨_,_,j,_,ji,_,jf,values,_⟩ := local_ground_extension_l Z src tr ZN O₀ g e ei ef eg acc
  obtain ⟨b,hb⟩ := h.inhabited
  obtain ⟨k,kc,kf,ki⟩ := check_map_l O₀ ZN h hb
  have kg t := (gval_check_map_l O₀ ZN h hb k kc t (k t)).mpr rfl
  have same t : j (k t) = e t.val := by
    obtain ⟨p,v,hp,cv,vt⟩ := kg t
    exact ((eg t.val).unique_l O Z g ⟨p.val,v.val,hp,
      image_check_l Subtype.val ni nf (ZF.modelsKP ZN) Z.1 cv,values v _ vt⟩).symm
  have wL := image_omega_l (hEN := ZL.1) k ki kf ZN (internal_foundation_l O₀ ZN h) wN
    (fun D => KP.difference_exists_d (ZF.modelsKP ZL) D (k w))
  have wE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z g) hw
    (fun D => KP.difference_exists_d (ZF.modelsKP ZE) D (e w.val))
  have cover' : Cr_tree_total_d ZE (fun i => [j (k w),j (k Y),j (k F),j (k T),j (k S)].get i) := by
    have eq : (fun i => [j (k w),j (k Y),j (k F),j (k T),j (k S)].get i) =
        (fun i => [e w.val,e Y.val,e F.val,e T.val,e S.val].get i) :=
      funext (Fin.cases (same w) (Fin.cases (same Y) (Fin.cases (same F)
        (Fin.cases (same T) (Fin.cases (same S) (fun i => Fin.elim0 i))))))
    exact eq.symm ▸ cover
  exact ⟨k,kg,cover'.reflect_l CL ZE j ji jf wL ((same w).symm ▸ wE)
    (image_product_l k ki kf pair₀) (image_fseq_l ZN ZL k ki kf wN wL space₀)
    (image_tree_l k ki kf (tree pos)) (image_tree_l k ki kf (tree neg))⟩

/-- 任一正条件上的检查名覆盖，在接受它的实际商中成为同一五项参数的真值。 -/
theorem Cr_force_cover_d.truth_l {P Q w Y F T S : M.Domain}
    (h : Cr_force_cover_d P Q w Y F T S) (O : Cond_order_d M P Q P)
    {G : M.Domain → Prop} (g : Generic_d M P Q P G)
    (j : M.Domain → (extension_l M Z P Q P G).Domain)
    (ground : ∀ a, Gval_d M P Q P G a (j a)) :
    Cr_tree_total_d (preserves_zf_l O Z g) (fun i => [j w,j Y,j F,j T,j S].get i) := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨τ,check,force⟩ := h b (g.proper b hb).1 (g.proper b hb).2
  let E := extension_l M Z P Q P G
  let ξ : Env M 5 := ⟨τ,fun _ => b⟩
  let η : Env E 5 := ⟨fun i => j ([w,Y,F,T,S].get i),fun _ => j b⟩
  have value i : Qval_d M P Q P G (τ i) (η.bound i) := by
    obtain ⟨y,vy⟩ := name_value_l (R := Q) (z := P) (U := G)
      (check_name_l M (check_range_l M Z) (g.proper b hb).1 (check i))
    change Qval_d M P Q P G (τ i) (j ([w,Y,F,T,S].get i))
    exact ((ground _).unique_l O Z g ⟨b,τ i,hb,check i,vy⟩).symm ▸ vy
  have sat := (forcing_closed_truth_l Z O g cr_tree_total_m cr_tree_total_m_freeClosed ξ η value).mp ⟨b,hb,force⟩
  have read := (cr_tree_total_sat_l (preserves_zf_l O Z g) η).mp sat
  have eq : η.bound = (fun i => [j w,j Y,j F,j T,j S].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  exact eq ▸ read

/-- 可数背景中，传递源的任何正条件都强迫原树覆盖。
    若某条件失败，先在源中加强至否定，再让背景泛型实际接受该加强。 -/
theorem cr_force_cover_countable_pull_l {c X R : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (acc : Acc M.mem X)
    (CN : (smdl_structure_l I (R := R) src.1.2.1).Models ZFC)
    (w P Q H Y F T S : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (hw : M.IsOmega w.val)
    (pair : M.IsCartesianProduct I Y.val w.val H.val) (space : Fseq_space_d I w.val Y.val F.val)
    (pos : Tree_d F.val T.val) (neg : Tree_d F.val S.val)
    (O : Cond_order_d M P.val Q.val P.val)
    (cover : Cr_force_cover_d P.val Q.val w.val Y.val F.val T.val S.val)
    (e : Nat → M.Domain) (onto : Function.Surjective e) :
    Cr_force_cover_d P Q w Y F T S := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ZN := ZFC.models_zf_l CN
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tr
  have O₀ : Cond_order_d N P Q P := image_cond_order_reflect_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf O
  intro b hb ne
  obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l N ZN hb ([w,Y,F,T,S].get i)).imp fun _ h => h.1)
  let ξ : Env N 5 := ⟨τ,fun _ => b⟩
  refine ⟨τ,check,Classical.byContradiction fun no => ?_⟩
  have names i : Name_d N P (τ i) := check_name_l N (check_range_l N ZN) hb (check i)
  obtain ⟨q,hq,qn⟩ := regular_neg_witness_l
    (forces_closed_regular_l O₀ ZN cr_tree_total_m cr_tree_total_m_freeClosed ξ names) hb ne no
  have qP := (image_member_l Subtype.val ni nf).mpr hq.1
  obtain ⟨G,g,gq⟩ := internal_generic_l O e onto qP (fun eq => hq.2.1 (ni eq))
  let h := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf
  obtain ⟨j,jc,jf,ji⟩ := check_map_l O Z g gq
  have ground t := (gval_check_map_l O Z g gq j jc t (j t)).mpr rfl
  obtain ⟨k,kg,covered⟩ := cr_tree_local_extension_l CM src tr acc CN w P Q H Y F T S
    hw pair space pos neg O O₀ g j ji jf ground (cover.truth_l CM O g j ground)
  have gb : (G ∘ Subtype.val) b := h.upward q b gq hb hq.2.2
  let L := extension_l N ZN P Q P (G ∘ Subtype.val)
  let η : Env L 5 := ⟨fun i => k ([w,Y,F,T,S].get i),fun _ => k b⟩
  have value i : Qval_d N P Q P (G ∘ Subtype.val) (τ i) (η.bound i) := by
    obtain ⟨y,vy⟩ := name_value_l (R := Q) (z := P) (U := G ∘ Subtype.val) (names i)
    change Qval_d N P Q P (G ∘ Subtype.val) (τ i) (k ([w,Y,F,T,S].get i))
    exact ((kg _).unique_l O₀ ZN h ⟨b,τ i,gb,check i,vy⟩).symm ▸ vy
  have eq : η.bound = (fun i => [k w,k Y,k F,k T,k S].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  have sat := (cr_tree_total_sat_l (preserves_zf_l O₀ ZN h) η).mpr (eq.symm ▸ covered)
  exact (Formula.satisfies_neg_iff η cr_tree_total_m).mp
    ((forcing_closed_truth_l ZN O₀ h (.neg cr_tree_total_m) cr_tree_total_m_freeClosed ξ η value).mp
      ⟨q,gq,(forces_neg_l ZN.1 cr_tree_total_m ξ q).mpr qn⟩) sat

end YesMetaZFC.SetTheory.Stationary
