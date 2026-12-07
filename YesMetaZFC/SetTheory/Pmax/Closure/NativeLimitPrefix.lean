import YesMetaZFC.SetTheory.Pmax.Closure.StageTapeSyntax
import YesMetaZFC.SetTheory.Pmax.Hull.BranchCover

/-! # 实际条件内把相容递归前段合为完整极限图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

private set_predicate Cl_tape_package_value_d / cl_tape_package_value_m (F t p) in M using (Extensional M) :=
  ⟪∃ r s, rd_entry0_sat_l(t,r,F) ∧ ∃ v : 7, ∃ u : 4, ∃ w : 6,
    Cl_tape_slots_d(r,s,v,u,w) ∧ Formula.satisfies_extensionalEq_iff_eq(p,u[1] )⟫

/-- 实际递归前段逐图取并；阶段证书表在每个坐标保留该坐标原来的实际证书码。 -/
theorem cl_tape_prefix_union_l {ω κ z E S F α : M.Domain}
    (hw : M.IsOmega ω) (sep : Sep_schema_d M) (lim : M.IsLimitOrdinal κ) (branch : Mb_branch_schema_d M κ)
    (wκ : M.MemberSubset ω κ) (ακ : M.MemberSubset α κ)
    (tape : M.IsRecursiveSequence I (Cl_tape_next_d K ω κ z E S) F α) :
    ∃ T Qs Gs H As L P, Cl_stage_run_native_d K ω κ z E α T Qs Gs H As L P ∧
      ∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
        Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) P := by
  obtain_dep ⟨D,frames,write⟩ := cl_tape_frames_native_l K tape
  obtain_dep ⟨V,tr,dV⟩ := cl_branch_transitive_cover_l K lim branch D
  have uniform : Sc_uniform_schema_d M κ := co_branch_uniform_l K lim branch
  have unω : Sc_uniform_schema_d M ω := fun φ ρ A sub total =>
    uniform φ ρ A (fun x hx => wκ x (sub x hx)) total
  obtain_dep ⟨T,Q,G,H,As,L,base,keep⟩ := cl_frame_view_union_l K frames hw tape.1.1 sep unω tr dV
  have kept {i r s v u w} (ir : Rd_entry_d i r F) (slot : Cl_tape_slots_d r s v u w) :
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L := by
    have col := write i r s v u w ir slot
    obtain_dep ⟨_,_,tag,_,_⟩ := slot
    exact keep i s col v tag
  let φ : BinarySchema 1 := {code := closedₛ cl_tape_package_value_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat t p : φ.denote ρ t p ↔ Cl_tape_package_value_d F t p := readₛ cl_tape_package_value_sat_l K.1 ..
  obtain_dep ⟨P,_,fn,read⟩ := uniform φ ρ α ακ (by
    intro i hi
    obtain_dep ⟨r,ir⟩ := (tape.1.2.2 i).mp hi
    obtain_dep ⟨_,s,_,v,u,w,slot,_⟩ := cl_tape_next_read_l K tape ir
    exact ⟨u 1,(sat i (u 1)).mpr ⟨r,s,ir,v,u,w,slot,rfl⟩⟩)
  have read_value {i p} (ip : Rd_entry_d i p P) := (sat i p).mp (read i p ip)
  have pf := fn0_function_l K fn
  have packages : Cl_stage_packages_d K ω z E α Q H As P := by
    refine ⟨pf.1,pf.2.1,?_⟩
    intro i p ip
    obtain_dep ⟨r,s,ir,v,u,w,slot,eq⟩ := read_value ip
    obtain_dep ⟨len,old,⟨hi,ha,rows,charts⟩,_,_⟩ := cl_tape_state_read_l K tape ir slot
    have pre := kept ir slot
    obtain_dep ⟨_,_,_,_,tag⟩ := slot
    refine_pack ⟨w,eq.symm ▸ tag,(pre.heights i _ len.predecessor_mem).mpr hi,
      (pre.parameters i _ len.predecessor_mem).mpr ha,rows,?_⟩
    intro j q jq
    have jw := (base.models.2 j).mpr ⟨q,jq⟩
    obtain ⟨q₀,jq₀⟩ := (old.2.1 j).mp jw
    obtain ⟨g₀,jg₀⟩ := (old.2.2.2.1 j).mp jw
    obtain_dep ⟨g,jg⟩ := (base.arrows.2 j).mp jw
    obtain_dep ⟨c,Y,R,iy,ic,sm⟩ := charts j q₀ jq₀
    exact_pack ⟨c,Y,R,iy,((pre.columns j q₀ g₀ q g jq₀ jg₀ jq jg).1 i c len.predecessor_mem).mpr ic,sm⟩
  refine_pack ⟨T,Q,G,H,As,L,P,⟨base.models.1,base.models.2,base.arrows.1,base.arrows.2,
    base.parameters.1,base.parameters.2,base.diagram,packages,base.common,base.carrier,base.move,base.fix,base.parameter,
    base.linear,base.heights.1,base.heights.2,base.common_keys.1,base.common_keys.2,base.diagonal,base.small,base.strict⟩,?_⟩
  intro i r s ir v u w slot
  refine ⟨kept ir slot,?_⟩
  obtain_dep ⟨p,ip⟩ := (pf.2.1 i).mp ((tape.1.2.2 i).mpr ⟨r,ir⟩)
  obtain_dep ⟨r',s',ir',v',u',w',slot',eq⟩ := read_value ip
  have er := tape.1.2.1.2 i r' r ir' ir
  subst r'
  have eu := (cl_tape_slots_unique_l slot' slot).2.2.1
  exact eq.trans (congrFun eu 1) ▸ ip

end YesMetaZFC.SetTheory.Pmax
