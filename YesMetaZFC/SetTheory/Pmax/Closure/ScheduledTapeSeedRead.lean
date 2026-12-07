import YesMetaZFC.SetTheory.Pmax.Closure.ScheduledTapeEndpoint

/-! # 从全长运行读回任一实际后继处的滤子与种子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 后继滤子由原递归的相应值读出，并沿原限制运输到全长图。 -/
theorem cl_tape_successor_seed_l (kp : M.Models KP) {ω Ω z E S F T Q G H As L k r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (lim : M.IsLimitOrdinal Ω) (run : M.IsRecursiveSequence (kp_pair_l kp) (Cl_tape_next_d kp ω Ω z E S) F Ω)
    (ord : It_order_d Ω T) (keys : M.IsDomainOf (kp_pair_l kp) T L)
    (pre : ∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
      Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L)
    (kr : Rd_entry_d k r F) (slots : Cl_tape_slots_d r s v u w) :
    ∃ η g U, M.mem η Ω ∧ M.SuccessorOf η k ∧ It_map_d L k η g ∧
      (∀ l V, Rd_entry_d l V (w 4) → ∀ A, M.mem A V → ¬ M.mem A U) ∧
      (∀ A, Cl_tape_request_d S F L k (w 0) (w 5) (w 4) A → M.mem A U) ∧
      ∀ A y, M.mem A (w 5) → M.MemberSubset A (w 0) → Rd_entry_d A y g → (M.mem (w 0) y ↔ M.mem A U) := by
  have kΩ := (run.1.2.2 k).mpr ⟨r,kr⟩
  obtain_dep ⟨η,oη,succ⟩ := KP.ordinal_successor_l kp (lim.1.mem kΩ)
  obtain_dep ⟨γ,γΩ,kγ⟩ := lim.2.2 k kΩ
  have ηΩ := ordinal_down_l kp oη lim.1 (co_successor_prefix_l kp.1 (lim.1.mem γΩ) kγ succ) γΩ
  obtain ⟨b,ηb⟩ := (run.1.2.2 η).mp ηΩ
  obtain_dep ⟨F₀,s',cut,v',u',w',tag,state,seed,_,_⟩ := cl_tape_next_read_l kp run ηb
  obtain_dep ⟨r₀,s₀,g,k₀,kg,v₀,u₀,w₀,slot₀,avoid,request,trace⟩ := seed k succ
  have er := run.1.2.1.2 k r₀ r ((cut.2 k r₀).mp k₀).2 kr
  subst r₀
  obtain_dep ⟨_,_,_,ew⟩ := cl_tape_slots_unique_l slot₀ slots
  change w₀ = w at ew
  subst w₀
  have old := (pre η b s' ηb v' u' w' tag).common
  have ηv := state.1.predecessor_mem
  have kv := (state.1 k).mpr (.inl succ.predecessor_mem)
  refine_pack ⟨η,g,u' 3,ηΩ,succ,(old k η g ηv).mpr kg,avoid,?_,trace⟩
  intro A hA
  obtain_dep ⟨ax,sub,pos,i,n,p,B,c,t,A₀,f,pt,pB,kB,ic,v₁,u₁,w₁,slot,en,ik,fa⟩ := hA
  obtain_dep ⟨q,qtag,qf⟩ := ik
  have qT := (keys q).mpr ⟨f,qf⟩
  have le := ord.forward i k ⟨q,qtag,qT⟩
  have iη := le.elim (fun e => e.symm ▸ succ.predecessor_mem) (fun h => (succ i).mpr (.inl h))
  exact request A ⟨ax,sub,pos,i,n,p,B,c,t,A₀,f,pt,pB,kB,(cut.2 i c).mpr ⟨iη,ic⟩,
    v₁,u₁,w₁,slot,en,(old i k f kv).mp ⟨q,qtag,qf⟩,fa⟩

theorem Cl_scheduled_endpoint_d.successor_seed_l {ω Ω z E P S F T Q G H As L a F' N J X R D C
    k r s : M.Domain} {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (h : Cl_scheduled_endpoint_d CM ω Ω z E P S F T Q G H As L a F' N J X R D C)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal Ω) (kr : Rd_entry_d k r F) (slots : Cl_tape_slots_d r s v u w) :
    ∃ η g U, M.mem η Ω ∧ M.SuccessorOf η k ∧ It_map_d L k η g ∧
      (∀ l V, Rd_entry_d l V (w 4) → ∀ A, M.mem A V → ¬ M.mem A U) ∧
      (∀ A, Cl_tape_request_d S F L k (w 0) (w 5) (w 4) A → M.mem A U) ∧
      ∀ A y, M.mem A (w 5) → M.MemberSubset A (w 0) → Rd_entry_d A y g → (M.mem (w 0) y ↔ M.mem A U) := by
  obtain_dep ⟨l,_,lω⟩ := hw.1.1
  obtain ⟨Q₀,lq⟩ := (h.stages.models.2 l).mp lω
  obtain ⟨G₀,lg⟩ := (h.stages.arrows.2 l).mp lω
  exact cl_tape_successor_seed_l K lim h.run (h.stages.diagram l Q₀ G₀ lq lg).order h.stages.common_keys.2
    (fun i r s ir v u w slots => by
      obtain_dep ⟨j,ij⟩ := (h.legs.2 i).mp ((h.run.1.2.2 i).mpr ⟨r,ir⟩)
      exact (h.stage_leg i r s j v u w ir slots ij).2.2.2.2.2.1) kr slots

end YesMetaZFC.SetTheory.Pmax
