import YesMetaZFC.SetTheory.Pmax.Closure.NativeConditionSuccessor

/-! # 原链实数生成实际零值并进入统一后继递归 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际条件从同一原链实数生成零值，经本身的 Ulam 调度和共同坍塌，
    在原载体内将第一个完整后继值写回原递归图。 -/
theorem cl_descending_initial_tape_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ δ a F N J X g d b, Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧ Bc_binary_d ω b ∧
      Rt_tuple_d (fun i : Fin 10 => [ω,z,δ,a,E,F,N,J,X,g].get i) d ∧
      ∀ q (P : Co_pmax_condition_d Z ω Ω z q), M.mem b P.D →
        Kh_counted_in_d P.D ω d ∧ (∀ i p, Rd_entry_d i p E → Kh_counted_in_d P.D ω p) ∧
        ∃ own : ∀ i : Fin 10, M.mem ([ω,z,δ,a,E,F,N,J,X,g].get i) P.D,
          let W := smdl_structure_l I (R := P.R) P.src.1.2.1
          let v : Fin 10 → W.Domain := fun i => ⟨_,own i⟩
          W.mem (v 2) P.k ∧ Cl_countable_rows_native_d P.kpD (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) ∧
          (∀ S : W.Domain, ∃ (r s : W.Domain) (l : Fin 7 → W.Domain) (u : Fin 4 → W.Domain),
            Cl_tape_next_d P.kpD (v 0) P.k (v 1) (v 4) S (v 1) r ∧
            Cl_tape_slots_d r s l u (fun j : Fin 6 => [v 2,v 3,v 5,v 6,v 7,v 8].get j)) ∧
          ∃ (L B S G r s : W.Domain) (l : Fin 7 → W.Domain) (u : Fin 4 → W.Domain),
            W.IsCartesianProduct (kp_pair_l P.kpD) L P.k (v 0) ∧ W.IsPowerSetOf B P.k ∧ Fn0_d L B S ∧
            (∀ q C, Rd_entry_d q C S → Id_pos_d P.k P.J C ∧ Oc_stationary_d P.k C) ∧
            W.SuccessorOf (l 0) (v 1) ∧
            W.IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD (v 0) P.k (v 1) (v 4) S) G (l 0) ∧
            Rd_entry_d (v 1) r G ∧ Cl_tape_slots_d r s l u (fun j : Fin 6 => [v 2,v 3,v 5,v 6,v 7,v 8].get j) ∧
            Cl_condition_successor_d CM P.kpD Subtype.val Ω (v 0) P.k (v 1) (v 4) S G (v 1) l
              (fun i : Fin 6 => [v 2,v 3,v 5,v 6,v 7,v 8].get i) := by
  obtain_dep ⟨δ,a,F,N,J,X,g,d,b,rows,bin,tag,inside⟩ := cl_descending_initial_in_condition_l CM wf hw zero hΩ chain dom step
  refine_pack ⟨δ,a,F,N,J,X,g,d,b,rows,bin,tag,?_⟩
  intro q P bP
  obtain_dep ⟨hc,roots,own,δP,initial⟩ := inside q P bP
  refine_pack ⟨hc,roots,own,δP,initial,?_⟩
  let W := smdl_structure_l I (R := P.R) P.src.1.2.1
  let v : Fin 10 → W.Domain := fun i => ⟨_,own i⟩
  have eq : v 0 = P.w := Subtype.ext P.omega_eq.symm
  have wo : W.IsOmega (v 0) := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l P.kpD) P.k (v 0) := eq.symm ▸ P.height
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  have full := smem_full_l I P.src P.transitive
  obtain_dep ⟨A,_,power,_⟩ := P.circle.double_power
  obtain_dep ⟨C,codes⟩ := co_scode_circle_l Z P.kpD (Subtype.val : W.Domain → M.Domain)
    (fun _ _ h => Subtype.ext h) full wo hw ht power sep
  have zempty x (hx : W.mem x (v 1)) : False := zero x.val ((smem_member_l I P.src.1 P.src.2 x (v 1)).mp hx)
  have dz : W.IsDomainOf (kp_pair_l P.kpD) (v 1) (v 1) := fun x =>
    ⟨fun hx => (zempty x hx).elim,fun ⟨_,p,_,hp⟩ => (zempty p hp).elim⟩
  have lim := co_hartogs_omega_limit_l P.kpD wo ht
  have wκ := cl_omega_below_hartogs_l P.kpD wo ht
  have uniform : Sc_uniform_schema_d W (v 0) := by
    intro n φ ρ A sub total
    exact co_branch_uniform_l P.kpD lim P.circle.branch φ ρ A (fun x hx => ht.1.transitive (v 0) wκ x (sub x hx)) total
  let w : Fin 6 → W.Domain := fun j => [v 2,v 3,v 5,v 6,v 7,v 8].get j
  have root (S : W.Domain) : ∃ (r s : W.Domain) (l : Fin 7 → W.Domain) (u : Fin 4 → W.Domain),
      Cl_tape_next_d P.kpD (v 0) P.k (v 1) (v 4) S (v 1) r ∧ Cl_tape_slots_d r s l u w :=
    cl_tape_root_l P.kpD initial codes (fun φ ρ total => uniform φ ρ (v 0) (fun _ h => h) total) wo zempty δP dz
  refine ⟨root,?_⟩
  obtain_dep ⟨L,B,S,prod,power,fn,genuine,disjoint⟩ := P.ulam_l Z hw
  obtain_dep ⟨r,s,l,u,next,slots⟩ := root S
  obtain_dep ⟨G,len,tape,ir⟩ := cl_tape_root_install_l P.kpD wo zempty next slots
  have chainRoots := cl_chain_condition_roots_l CM hw dom step
  have successor :=
    Co_pmax_condition_d.tape_successor_l CM P rfl rfl wf hw zero hΩ chain chainRoots tape ir slots disjoint
  have prod' : W.IsCartesianProduct (kp_pair_l P.kpD) L P.k (v 0) := eq.symm ▸ prod
  exact_pack ⟨L,B,S,G,r,s,l,u,prod',power,fn,genuine,len,tape,ir,slots,successor⟩

end YesMetaZFC.SetTheory.Pmax
