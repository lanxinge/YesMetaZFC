import YesMetaZFC.SetTheory.Pmax.Iteration.MinimalRealized

/-! # 由实际辅助泛型排除原根的坏历史候选 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在具有外部枚举的良基母背景中，满足局部闭性的大根没有合格坏史候选。
    最小候选所指定的非零条件生成辅助泛型，整个提升和首次坏行分析在同一解释扩张中进行。 -/
theorem il_no_original_bad_l {ω N c R : M.Domain}
    (wf : WellFounded M.mem) (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.1.2.1))
    (covers : Il_window_covers_d kp) (theory : Il_section_theory_d Z ω src kp)
    (thN : Sc_theory_d I ω N R) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (κ J γ χ η : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (ideal : Id_ideal_d κ J) (points : Id_nonprincipal_d κ J)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ κ J)
    (uN : Sc_uniform_d I ω N R κ.val) : ¬ Il_original_bad_d kp γ χ η J := by
  intro bad
  let L := smdl_structure_l I (R := R) src.1.2.1
  let j (x : L.Domain) : M.Domain := x.val
  have jf := smem_full_l I src trN
  have ji : Function.Injective j := fun _ _ h => Subtype.ext h
  have wfL : WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I src.1 src.2 _ _).mp h) (InvImage.wf j wf)
  obtain_dep ⟨γ₀,χ₀,η₀,min⟩ := il_min_original_exists_l kp weak.sep bad
  let a : Fin 4 → L.Domain := Fin.cases γ₀ (Fin.cases χ₀ (Fin.cases η₀ (fun _ => J)))
  obtain_dep ⟨s,seed,_⟩ := min.1
  have cert := seed
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,root,_⟩ := cert
  obtain_dep ⟨_,kpD,th,un⟩ := il_window_candidate_root_l CM wf hw src trN kp theory seed root
  obtain_dep ⟨v,G,g,f,CF,h,hs,vals,_,_,history⟩ := il_aux_original_realize_l kp CM weak.sep weak.power weak.enum
    wfL wf j ji jf enumerate onto seed root kpD th un min.1
  obtain_dep ⟨p,pg⟩ := g.inhabited
  obtain_dep ⟨e,ev,ei,ef⟩ := il_weak_ground_image_l K (ZF.separates_l Z) wf (g.proper p pg).1 pg
  have eq : e ∘ j = f := funext fun x => Subtype.ext ((ev (j x)).trans (vals x).symm)
  have wfF := ext_wf_l (il_weak_names_l K wf (j (v 6))) G
  rw [← eq] at history
  exact il_min_realized_false_l CM CF wf wfF h hs e ei ef hw src trN kp weak rank covers theory thN wω
    κ a ideal points prec uN s min seed history

end YesMetaZFC.SetTheory.Pmax
