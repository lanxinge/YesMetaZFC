import YesMetaZFC.SetTheory.Pmax.Closure.NativeScheduledTape
import YesMetaZFC.SetTheory.Pmax.Closure.ScheduledTapeEndpoint

/-! # 从原下降链收齐实际条件内的全长运行和临界点俱乐部 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Ideal
universe u
variable {M : Structure.{u}}

/-- 若临界点有界，严格递增图会把整个 κ 注入可数序数。 -/
theorem cl_native_run_critical_l (k : M.Models KP) {ω κ z E S F T Qs Gs H As L U : M.Domain}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber (kp_pair_l k) κ ω)
    (tape : M.IsRecursiveSequence (kp_pair_l k) (Cl_tape_next_d k ω κ z E S) F κ)
    (run : Cl_stage_run_native_d k ω κ z E κ T Qs Gs H As L U)
    (keep : ∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
        Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L) :
    (∀ x, M.mem x κ ↔ ∃ t δ, Rd_entry_d t δ H ∧ M.mem x δ) ∧
      ∃ C, M.IsRangeOf (kp_pair_l k) C H ∧ Oc_club_d κ C := by
  let I := kp_pair_l k
  have lim := co_hartogs_omega_limit_l k hw ht
  have h := cl_stage_run_native_view_l k run
  have hh : Fn0_d κ κ H := fn0_of_function_l k ⟨h.heights.1,h.heights.2,fun t ht => by
    obtain ⟨δ,td⟩ := (h.heights.2 t).mp ht
    exact ⟨δ,h.small t δ td,td⟩⟩
  have inj {x y b : M.Domain} (xb : Rd_entry_d x b H) (yb : Rd_entry_d y b H) : x = y := by
    rcases ht.1.wellOrder.linear.compare x (hh.bound_l xb).1 y (hh.bound_l yb).1 with eq | xy | yx
    · exact k.1.eq_of_same_members x y eq
    · exact (KP.mem_irrefl_d k b (h.strict x y b b xy xb yb)).elim
    · exact (KP.mem_irrefl_d k b (h.strict y x b b yx yb xb)).elim
  have sup x : M.mem x κ ↔ ∃ t δ, Rd_entry_d t δ H ∧ M.mem x δ := by
    refine ⟨fun hx => ?_,fun ⟨t,δ,tδ,xd⟩ => ht.1.transitive δ (h.small t δ tδ) x xd⟩
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨y,hy,xy⟩ := lim.2.2 x hx
    have hh' := hh.retarget_l (C := y) (by
      intro t δ tδ
      rcases ht.1.wellOrder.linear.compare δ (h.small t δ tδ) x hx with eq | dx | xd
      · exact (k.1.eq_of_same_members δ x eq).symm ▸ xy
      · exact (ht.1.mem hy).transitive x xy δ dx
      · exact (no ⟨t,δ,tδ,xd⟩).elim)
    obtain_dep ⟨f,ff⟩ := (ht.2 y (ht.1.mem hy)).mp hy
    have fn := fn0_of_function_l k ff.1
    obtain_dep ⟨g,gg⟩ := cp0_exists_l k hh' fn
    have gi : M.IsSetInjectionFromTo I g κ ω := ⟨fn0_function_l k gg.1,fun a b n an bn => by
      obtain_dep ⟨u,au,un⟩ := (gg.entry_l hh' fn).mp an
      obtain_dep ⟨v,bv,vn⟩ := (gg.entry_l hh' fn).mp bn
      exact inj au (ff.2 u v n un vn ▸ bv)⟩
    exact KP.mem_irrefl_d k κ ((ht.2 κ ht.1).mpr ⟨g,gi⟩)
  exact ⟨sup,cl_tape_critical_club_l k lim tape hh h.strict sup
    (fun i r s v u w ir slots => keep i r s ir v u w slots)⟩

/-- 全长递归逐图取并，并在同一条件中形成实际临界点俱乐部。 -/
theorem cl_native_tape_critical_l (k : M.Models KP) {ω κ z E S F : M.Domain}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber (kp_pair_l k) κ ω)
    (sep : Sep_schema_d M) (branch : Mb_branch_schema_d M κ)
    (tape : M.IsRecursiveSequence (kp_pair_l k) (Cl_tape_next_d k ω κ z E S) F κ) :
    ∃ T Qs Gs H As L U C, Cl_stage_run_native_d k ω κ z E κ T Qs Gs H As L U ∧
      (∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
        Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U) ∧
      (∀ x, M.mem x κ ↔ ∃ t δ, Rd_entry_d t δ H ∧ M.mem x δ) ∧
      M.IsRangeOf (kp_pair_l k) C H ∧ Oc_club_d κ C := by
  have lim := co_hartogs_omega_limit_l k hw ht
  have wκ := cl_omega_below_hartogs_l k hw ht
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,run,keep⟩ := cl_tape_prefix_union_l k hw sep lim branch
    (ht.1.transitive ω wκ) (fun _ h => h) tape
  obtain_dep ⟨sup,C,range,club⟩ := cl_native_run_critical_l k hw ht tape run
    (fun i r s ir v u w slots => (keep i r s ir v u w slots).1)
  exact_pack ⟨T,Qs,Gs,H,As,L,U,C,run,keep,sup,range,club⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原链的同一个实码放入实际条件后，生成其内部 Ulam 调度、全长运行和临界点俱乐部。 -/
theorem cl_descending_native_run_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ b, Bc_binary_d ω b ∧
      ∀ q (P : Co_pmax_condition_d Z ω Ω z q), M.mem b P.D →
        (∀ i p, Rd_entry_d i p E → Kh_counted_in_d P.D ω p) ∧
        let W := smdl_structure_l I (R := P.R) P.src.1.2.1
        ∃ (z₀ E₀ A B S F T Qs Gs H As L U C : W.Domain),
          z₀.val = z ∧ E₀.val = E ∧ W.IsCartesianProduct (kp_pair_l P.kpD) A P.k P.w ∧
          W.IsPowerSetOf B P.k ∧ Fn0_d A B S ∧ (∀ p D, Rd_entry_d p D S → Id_pos_d P.k P.J D) ∧
          W.IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD P.w P.k z₀ E₀ S) F P.k ∧
          Cl_stage_run_native_d P.kpD P.w P.k z₀ E₀ P.k T Qs Gs H As L U ∧
          (∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → W.Domain) (u : Fin 4 → W.Domain) (w : Fin 6 → W.Domain),
            Cl_tape_slots_d r s v u w →
            Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U) ∧
          (∀ x, W.mem x P.k ↔ ∃ t δ, Rd_entry_d t δ H ∧ W.mem x δ) ∧
          W.IsRangeOf (kp_pair_l P.kpD) C H ∧ Oc_club_d P.k C := by
  obtain_dep ⟨δ,a,A,N,J,V,g,d,b,rows,bin,tag,inside⟩ := cl_descending_initial_in_condition_l CM wf hw zero hΩ chain dom step
  refine ⟨b,bin,fun q P bP => ?_⟩
  obtain_dep ⟨_,hc,own,δκ,initial⟩ := inside q P bP
  let W := smdl_structure_l I (R := P.R) P.src.1.2.1
  let v : Fin 10 → W.Domain := fun i => ⟨_,own i⟩
  have eq : v 0 = P.w := Subtype.ext P.omega_eq.symm
  have root : Cl_countable_rows_native_d P.kpD P.w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) :=
    eq ▸ initial
  obtain_dep ⟨A,B,S,prod,power,fn,genuine,disjoint⟩ := P.ulam_l Z hw
  obtain_dep ⟨F,_,_,_,_,tape,_,_⟩ := P.scheduled_tape_l CM P.omega_eq (show (v 1).val = z from rfl) wf hw zero hΩ
    chain (cl_chain_condition_roots_l CM hw dom step) δκ root disjoint
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,C,run,keep,sup,range,club⟩ := cl_native_tape_critical_l P.kpD P.omega P.height
    (Co_zf_core_d.separates_l P.circle.core) P.circle.branch tape
  exact_pack ⟨hc,v 1,v 4,A,B,S,F,T,Qs,Gs,H,As,L,U,C,rfl,rfl,prod,power,fn,
    fun p D pd => (genuine p D pd).1,tape,run,keep,sup,range,club⟩

end YesMetaZFC.SetTheory.Pmax
