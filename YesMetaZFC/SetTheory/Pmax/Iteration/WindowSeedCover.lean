import YesMetaZFC.SetTheory.Pmax.Iteration.WindowCover
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryCandidateRoot

/-! # 从真实遗传截面选择规范坏窗口根 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 一个原窗口参数决定某个合格遗传截面。种子、共同幂集及用于后继的全内部闭性
    都在同一根上取得，原临界载体由原理想唯一确定。 -/
theorem il_window_cover_seed_l {ω N c R : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (weak : Mh_weak_ground_d kp)
    (covers : Il_window_covers_d kp) (theory : Il_section_theory_d Z ω src kp) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (δ κ η J : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (oδ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal δ)
    (oκ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal κ)
    (oη : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal η)
    (base : Id_base_d κ J) (points : Id_nonprincipal_d κ J) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∃ (χ P : L.Domain) (s : Fin 10 → L.Domain), Il_window_seed_d kp δ χ η J s ∧
      (s 0).val = ω ∧ s 5 = κ ∧ Il_budget_d κ (s 7) P ∧
      ∃ root : Smem_d I (s 9).val (s 7).val (s 8).val,
        (smdl_structure_l I (R := (s 8).val) root.1.2.1).Models KP ∧
        Sc_theory_d I (s 0).val (s 7).val (s 8).val ∧ Sc_uniform_d I (s 0).val (s 7).val (s 8).val (s 5).val := by
  obtain_dep ⟨χ,D,P,reg,wχ,kχ,ηχ,hD,jD,_,bd⟩ := covers ⟨ω,wN⟩ κ η J wω oκ oη
  obtain_dep ⟨s,seed⟩ := il_window_seed_exists_l kp weak.sep weak.power wω oδ reg wχ kχ ηχ base points hD jD ⟨P,bd⟩
  have data := seed
  obtain_dep ⟨_,_,_,_,_,w,_,_,_,un,_,_,_,hS,_,_,_,_,r,_⟩ := data
  have wEq : (s 0).val = ω := congrArg Subtype.val
    (kp.1.eq_of_same_members _ _ fun x => ⟨w.2 _ wω.1 x,wω.2 _ w.1 x⟩)
  have kEq : s 5 = κ := kp.1.eq_of_same_members _ _ (fun x => (un x).trans ((il_ideal_union_l base points) x).symm)
  have eq : D = s 7 := h_unique_l (kp_pair_l kp) kp.1 hD hS
  obtain_dep ⟨root,kH,th,uH⟩ := il_window_candidate_root_l CM wf hw src trN kp theory seed r
  exact_pack ⟨χ,P,s,seed,wEq,kEq,eq ▸ bd,root,kH,th,uH⟩

end YesMetaZFC.SetTheory.Pmax
