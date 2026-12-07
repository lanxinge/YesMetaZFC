import YesMetaZFC.SetTheory.Pmax.Closure.SuccessorArchive
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveCone

/-! # 每一原始后继行都是原条件迭代的良基末行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在任意一对实际行上，解码旧条件到商末行的全长迭代。 -/
theorem Cl_limit_row_table_d.successor_history_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B β r i j Y W L V Y' W' : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A V → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (old : Wc_iso_d B T β r)
    (ij : M.mem i j) (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J)
    (jw : Rd_entry_d j W N) (jv : Rd_entry_d j V J) (iy' : Rd_entry_d i Y' D) (jw' : Rd_entry_d j W' D) :
    let ne : ∃ x, M.mem x W' := ⟨b,(raw.critical j W' jw').2.1⟩
    let S := smdl_structure_l I (R := T) ne
    ∃ p, ∃ root : Co_pmax_condition_d Z ω Ω z p,
      Rd_entry_d i p E ∧ ∃ w : Fin 19 → S.Domain,
        ∃ e T₀ N₀ G₀ H₀ d R₀ F₀, M.IsLimitOrdinal β ∧
          Co_trans_history_d Z ω z root.c root.k.val root.J.val β T₀ N₀ G₀ H₀ ∧
          Cl_prefix_tables_d Z ne w e N₀ G₀ H₀ ∧
          Res0_d R₀ T Y' Y' ∧ It_cone_d I ω β N₀ G₀ d Y' R₀ F₀ ∧
          Cl_terminal_table_d Z ne w e β N₀ Y' F₀ := by
  have well := il_relation_external_wf_l Z wf (old.well_founded_l K)
  obtain_dep ⟨p,_,root,_,w,ip,_,_,_,_,_,kp,cert,hb,start,lim,carrier,_,_,_,_,_,_,_,_,decoded,_⟩ :=
    h.successor_archive_l CM wf hw zero ef u rel sub norm avoid pool model raw well ij iy il jw jv iy' jw'
  obtain_dep ⟨D₀,V₀,e,scope,ze,ce,ke,je,_,_⟩ := decoded
  obtain_dep ⟨_,_,init,below⟩ := raw.critical j W' jw'
  obtain_dep ⟨_,be,_,blim,_,_⟩ := scope.length_read_l Z kp cert lim init old (fun x =>
    (below x).trans (and_congr_right fun _ => hb.symm ▸ Iff.rfl))
  obtain_dep ⟨_,basis⟩ := root.row_l Z wf hw
  obtain_dep ⟨T₀,N₀,G₀,H₀,hist,pre⟩ := scope.prefix_l Z kp cert hw basis start be ze ke je ce
  obtain_dep ⟨d,R₀,F₀,cut,cone,table⟩ := scope.terminal_cone_l Z kp cert hw be blim lim hist pre carrier
  exact_pack ⟨p,root,ip,w,e,T₀,N₀,G₀,H₀,d,R₀,F₀,blim,hist,pre,cut,cone,table⟩

/-- 给定同一个许可正规超滤子，原始同时后继的所有行都良基。 -/
theorem Cl_limit_row_table_d.raw_well_founded_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B β r : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ j V A, Rd_entry_d j V J → M.mem A V → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (old : Wc_iso_d B T β r) (ord : M.IsOrdinal β) (count : M.CardinalLessOrEqual I β ω) :
    ∀ i Y', Rd_entry_d i Y' D → WellFounded (fun x y : {a // M.mem a Y'} => Rd_entry_d x.val y.val T) := by
  intro i Y' iy'
  have iω := (raw.function.2 i).mpr ⟨Y',iy'⟩
  obtain_dep ⟨j,s,jω⟩ := hw.1.2 i iω
  obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iω
  obtain_dep ⟨W,jw⟩ := (h.models.2 j).mp jω
  obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iω
  obtain_dep ⟨V,jv⟩ := (h.ideals.2 j).mp jω
  obtain_dep ⟨W',jw'⟩ := (raw.function.2 j).mp jω
  have small := (hΩ.2 β ord).mpr count
  obtain_dep ⟨_,root,_,_,_,_,_,_,_,_,_,_,lim,hist,_,cut,cone,_⟩ := h.successor_history_l CM wf hw zero ef u sub norm
    (fun A => avoid j V A jv) rel pool model raw old s.predecessor_mem iy il jw jv iy' jw'
  exact cl_archive_terminal_wf_l Z hw lim hΩ.1 (.inr small) root.iterable hist cone cut

end YesMetaZFC.SetTheory.Pmax
