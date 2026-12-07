import YesMetaZFC.SetTheory.Pmax.Closure.StageTapeSchedule
import YesMetaZFC.SetTheory.Pmax.Prep.MABookkeeping

/-! # 使用实际 Ulam 任务的全长同时运行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem cl_tape_write_l {ω Ω z E S F i η T Q G H As L κ a F₀ N J X U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (ef : M.IsSetFunction I E)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (dom : M.IsDomainOf I i F) (hη : M.SuccessorOf η i)
    (h : Cl_stage_run_d CM ω Ω z η T Q G H As L E)
    (rows : Cl_limit_row_table_d CM ω Ω z κ a E F₀ N J X) (iκ : Rd_entry_d i κ H) (ia : Rd_entry_d i a As)
    (seed : Cl_tape_seed_d S F i L U) (cont : Cl_tape_continuous_d i κ H)
    (pre : ∀ j r s, Rd_entry_d j r F → ∀ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
      Cl_tape_slots_d r s v u w → Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L) :
    ∃ r, Cl_tape_next_d K ω Ω z E S F r := by
  obtain_dep ⟨P,valid⟩ := h.native_l CM wf hw roots
  have checked := h.package_l CM wf hw zero ef roots iκ ia rows
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Y,iy⟩ := (rows.models.2 o).mp ow
  obtain_dep ⟨V,iv⟩ := (rows.ideals.2 o).mp ow
  obtain_dep ⟨_,_,_,row,_⟩ := rows.theory o Y V iy iv
  have kX := (rows.union κ).mpr ⟨o,ow,Y,iy,row.kappa_mem⟩
  obtain_dep ⟨e,efn,onto⟩ := co_stage_enum_kp_l K rows.count kX
  let v : Fin 7 → M.Domain := fun j => [η,T,Q,G,H,As,L].get j
  let w : Fin 6 → M.Domain := fun j => [κ,a,F₀,N,J,X].get j
  obtain_dep ⟨p,wp⟩ := rt_tuple_exists_l K w
  obtain_dep ⟨r,_,next,_⟩ := cl_tape_pack_l K (v := v) dom hη valid wp checked efn onto seed cont
    (fun j r s jr v' u' w' slots => cl_stage_prefix_native_iff_l.mpr (pre j r s jr v' u' w' slots))
  exact ⟨r,next⟩

/-- 零、后继和可数极限都实际产生递归公式的下一值。 -/
theorem cl_scheduled_tape_step_l {ω Ω z E S i F δ₀ a₀ F₀ N₀ J₀ X₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (initial : Cl_limit_row_table_d CM ω Ω z δ₀ a₀ E F₀ N₀ J₀ X₀) (δΩ : M.mem δ₀ Ω)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ x, M.mem x C → ¬ M.mem x D)
    (iΩ : M.mem i Ω) (tape : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F i) :
    ∃ r, Cl_tape_next_d K ω Ω z E S F r := by
  have oi := tape.1.1
  obtain_dep ⟨D,frames,project⟩ := cl_tape_frames_l CM wf hw roots tape
  obtain_dep ⟨T,Q,G,H,As,L,base,keep⟩ := frames.union_l CM hw oi
  have kept j r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain)
      (jr : Rd_entry_d j r F) (slot : Cl_tape_slots_d r s v u w) :
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L := by
    have js := project j r s v u w jr slot
    obtain_dep ⟨_,_,tag,_,_⟩ := slot
    exact keep j s js v tag
  have preserve {T' Q' G' H' As' L' : M.Domain}
      (tail : Cl_stage_prefix_d i T Q G H As L T' Q' G' H' As' L')
      (j r s : M.Domain) (jr : Rd_entry_d j r F) (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain)
      (w : Fin 6 → M.Domain) (slot : Cl_tape_slots_d r s v u w) :
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T' Q' G' H' As' L' := by
    have state := cl_tape_state_read_l K tape jr slot
    have sub := co_successor_prefix_l Z.1 oi ((tape.1.2.2 j).mpr ⟨r,jr⟩) state.1
    have old := cl_stage_run_native_read_l CM wf hw roots state.2.1
    exact (kept j r s v u w jr slot).trans_l CM tail sub old.models.2 base.toCl_stage_columns_d
  rcases oi.classify Z.1 with empty | ⟨k,_,succ⟩ | lim
  · have eq := Z.1.eq_of_same_members i z (fun x => iff_of_false (empty x) (zero x))
    subst i
    obtain_dep ⟨_,codes⟩ := scode_exists_l I Z hw
    obtain_dep ⟨r,_,_,_,next,_⟩ := cl_tape_root_l K (initial.native_table_l CM) codes (fun φ ρ total => by
      obtain_dep ⟨U,C,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω total
      exact ⟨C,U,fn0_of_function_l K fn,read⟩) hw zero δΩ tape.1.2.2
    exact ⟨r,next⟩
  · obtain_dep ⟨r,kr⟩ := (tape.1.2.2 k).mp succ.predecessor_mem
    obtain_dep ⟨_,s,_,v,u,w,slots,state,_⟩ := cl_tape_next_read_l K tape kr
    obtain_dep ⟨old,kκ,ka,_,_,charts⟩ := base.tape_stage_l CM wf hw roots tape kr slots (kept k r s v u w kr slots)
    obtain_dep ⟨j,Y,V,A,jy,jv,ay,pos,unique⟩ := base.tape_seed_select_l CM (k := k) wf hw roots tape kept old disjoint
    obtain_dep ⟨η,T',Q',G',H',As',L',β,b,F',N',J',X',f,U,len,next,pre,rows,iβ,ib,kf,_,_,aU,avoid,trace⟩ :=
      base.successor_append_l CM wf hw zero hΩ ef succ old kκ ka charts jy jv ay pos
    have seed : Cl_tape_seed_d S F i L' U := by
      intro l sl
      have eq := Prep.successor_predecessor_unique_l (hE := Z.1) oi sl succ
      subst l
      refine_pack ⟨r,s,f,kr,kf,v,u,w,slots,(fun l J jl A AJ => avoid l J A jl AJ),?_,fun A y _ => trace A y⟩
      intro B hB
      have read := cl_tape_request_prefix_l (S := S) (F := F) (κ := w 0) (X := w 5) (J := w 4) (A := B) (fun j g => (pre.common j k g succ.predecessor_mem).symm)
      exact (unique B (read.mpr hB)).symm ▸ aU
    have cont : Cl_tape_continuous_d i β H' := fun h =>
      (it_successor_not_limit_l Z.1 (oi.mem succ.predecessor_mem) succ h).elim
    exact cl_tape_write_l CM wf hw zero ef roots tape.1.2.2 len next rows iβ ib seed cont (preserve pre)
  · obtain_dep ⟨η,T',Q',G',H',As',L',β,b,F',N',J',X',_,len,next,pre,rows,iβ,ib,sup,_,_,_⟩ :=
      base.limit_append_l CM wf hw zero hΩ lim iΩ ef
    have seed : Cl_tape_seed_d S F i L' z := fun k sk =>
      (it_successor_not_limit_l Z.1 (oi.mem sk.predecessor_mem) sk lim).elim
    have cont : Cl_tape_continuous_d i β H' := by
      intro _ x
      refine (sup x).trans ⟨?_,?_⟩
      · rintro ⟨t,k,tk,xk⟩
        have ht := (base.heights.2 t).mpr ⟨k,tk⟩
        exact ⟨t,ht,k,(pre.heights t k ht).mpr tk,xk⟩
      · rintro ⟨t,ht,k,tk,xk⟩
        exact ⟨t,k,(pre.heights t k ht).mp tk,xk⟩
    exact cl_tape_write_l CM wf hw zero ef roots tape.1.2.2 len next rows iβ ib seed cont (preserve pre)

/-- 在背景中从原下降链实际构造直到背景第一不可数序数的 Ulam 调度列。 -/
theorem cl_scheduled_tape_l {ω Ω z E S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal Ω)
    (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ x, M.mem x C → ¬ M.mem x D) :
    ∃ F, M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F Ω := by
  obtain_dep ⟨δ,a,F₀,N,J,X,_,δΩ,root,_,_,_⟩ := cl_descending_limit_table_l CM wf hw zero hΩ ef ed step
  have roots := cl_chain_condition_roots_l CM hw ed step
  let φ : BinarySchema 5 := {
    code := closedₛ cl_tape_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨fun i => [ω,Ω,z,E,S].get i,fun _ => z⟩
  have sat : φ.denote ρ = Cl_tape_next_d K ω Ω z E S := by
    funext F r
    apply propext
    apply (BinarySchema.read_open _ _ ρ F r).trans
    exact cl_tape_next_sat_l K ((ρ.push F).push r) ..
  have installed i F (hi : M.mem i Ω) (seq : M.IsRecursiveSequence I (φ.denote ρ) F i) : ∃ r, φ.denote ρ F r := by
    rw [sat] at seq ⊢
    exact cl_scheduled_tape_step_l CM wf hw zero hΩ ef roots root δΩ disjoint hi seq
  by_cases h : Mb_branch_schema_d M Ω
  · exact sat ▸ cl_branch_recursive_l K lim h φ ρ installed
  · exact sat ▸ ZFC.transfinite_dependent_choice_l I CM hw lim.1 φ ρ installed

end YesMetaZFC.SetTheory.Pmax
