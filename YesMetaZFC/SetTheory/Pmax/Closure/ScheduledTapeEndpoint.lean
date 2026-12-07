import YesMetaZFC.SetTheory.Pmax.Closure.ScheduledStageTape
import YesMetaZFC.SetTheory.Pmax.Condition.CriticalClub
import YesMetaZFC.SetTheory.Pmax.Condition.UlamMatrix

/-! # 全长同时运行的传递极限与临界点俱乐部 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 从同一份运行的实际高度图取值域，并由已存储的极限证书证明闭性。 -/
theorem cl_tape_critical_club_l (kp : M.Models KP) {ω Ω z E S F T Q G H As L : M.Domain}
    (lim : M.IsLimitOrdinal Ω) (run : M.IsRecursiveSequence (kp_pair_l kp) (Cl_tape_next_d kp ω Ω z E S) F Ω)
    (hh : Fn0_d Ω Ω H)
    (strict : ∀ i j a b, M.mem i j → Rd_entry_d i a H → Rd_entry_d j b H → M.mem a b)
    (sup : ∀ x, M.mem x Ω ↔ ∃ t k, Rd_entry_d t k H ∧ M.mem x k)
    (pre : ∀ i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
      Rd_entry_d i r F → Cl_tape_slots_d r s v u w →
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L) :
    ∃ C, M.IsRangeOf (kp_pair_l kp) C H ∧ Oc_club_d Ω C := by
  let I₀ := kp_pair_l kp
  have hf := fn0_function_l kp hh
  have ord : M.IsOrdinalValuedSequence I₀ H Ω :=
    ⟨⟨lim.1,hf.1,hf.2.1⟩,fun i _ a ia => lim.1.mem (hh.bound_l ia).2⟩
  obtain_dep ⟨C,range⟩ := rd_fun_exists_l kp .range H H H
  have cofinal : M.IsCofinalOrdinalSequence I₀ H Ω Ω := by
    refine ⟨lim,⟨ord,fun i _ j _ ij a b ia jb => strict i j a b ij ia jb⟩,
      ⟨lim.1,ord,C,range,fun x => (sup x).trans ?_⟩,fun i _ a ia => (hh.bound_l ia).2⟩
    exact ⟨fun ⟨i,a,ia,xa⟩ => ⟨a,(range a).mpr ⟨i,ia⟩,xa⟩,
      fun ⟨a,ac,xa⟩ => ((range a).mp ac).imp fun i ia => ⟨a,ia,xa⟩⟩
  refine co_critical_club_kp_l kp cofinal ⟨ord,?_⟩
  intro i iΩ a ⟨il,ia⟩
  obtain_dep ⟨r,ir⟩ := (run.1.2.2 i).mp iΩ
  obtain_dep ⟨_,s,_,v,u,w,slots,state,_,cont,_⟩ := cl_tape_next_read_l kp run ir
  have old := (pre i r s v u w ir slots).heights
  have eq := hf.1.2 i (w 0) a ((old i (w 0) state.1.predecessor_mem).mpr state.2.2.1.1) ia
  subst a
  obtain ⟨V,cut₀⟩ := res0_exists_l kp H i Ω
  have cut := res0_restriction_l kp hh cut₀
  obtain_dep ⟨B,range⟩ := rd_fun_exists_l kp .range V V V
  refine ⟨V,B,cut,range,fun x => (cont il x).trans ?_⟩
  constructor
  · rintro ⟨j,ji,b,jb,xb⟩
    have jv := (state.1 j).mpr (.inl ji)
    exact ⟨b,(range b).mpr ⟨j,(cut.2 j b).mpr ⟨ji,(old j b jv).mpr jb⟩⟩,xb⟩
  · rintro ⟨b,bB,xb⟩
    obtain_dep ⟨j,jb⟩ := (range b).mp bB
    obtain_dep ⟨ji,jh⟩ := (cut.2 j b).mp jb
    have jv := (state.1 j).mpr (.inl ji)
    exact ⟨j,ji,b,(old j b jv).mp jh,xb⟩

/-- 同一份内部运行的 Ulam 调度、极限行、逐行初等末腿及其共同值域。 -/
structure Cl_scheduled_endpoint_d (ω Ω z E P S F T Q G H As L a F' N J X R D C : M.Domain) : Prop where
  product : M.IsCartesianProduct I P Ω ω
  schedule : M.IsDomainOf I P S
  stationary : ∀ p A, Rd_entry_d p A S → Oc_stationary_d Ω A
  run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F Ω
  stages : Cl_stage_run_d CM ω Ω z Ω T Q G H As L E
  core : Cl_row_core_d CM ω Ω z Ω a E F' N J X
  range : M.IsRangeOf I C H
  club : Oc_club_d Ω C
  parameters : ∀ x, M.mem x a ↔ ∃ t b, Rd_entry_d t b As ∧ M.mem x b
  cones : M.IsSetFunction I R ∧ M.IsDomainOf I ω R
  cone : ∀ l r q g Y, Rd_entry_d l r R → Rd_entry_d l q Q → Rd_entry_d l g G → Rd_entry_d l Y N →
    ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧
      It_cone_d I ω Ω q g (v 0) Y (v 2) (v 3)
  legs : M.IsSetFunction I D ∧ M.IsDomainOf I Ω D
  stage_leg : ∀ i r s j (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
    Rd_entry_d i r F → Cl_tape_slots_d r s v u w → Rd_entry_d i j D →
    Cl_limit_row_table_d CM ω Ω z (w 0) (w 1) E (w 2) (w 3) (w 4) (w 5) ∧
    Rd_entry_d i (w 0) H ∧ Rd_entry_d i (w 1) As ∧ M.IsSetFunctionFromTo I (u 2) ω (w 5) ∧
    M.IsRangeOf I (w 5) (u 2) ∧ Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L ∧
    M.IsSetInjectionFromTo I j (w 5) X ∧ Rd_entry_d (w 0) Ω j ∧ Rd_entry_d (w 1) a j ∧
    (∀ x, M.mem x (w 0) → Rd_entry_d x x j) ∧
    (∀ l U V, Rd_entry_d l U (w 4) → Rd_entry_d l V J → Rd_entry_d U V j) ∧
    (∀ l q, Rd_entry_d l q Q → ∃ c Y V, Rd_entry_d l Y (w 3) ∧ Rd_entry_d i c q ∧ Smem_d I c Y V) ∧
    ∀ l Y B q g r (c : Fin 4 → M.Domain) f, Rd_entry_d l Y (w 3) → Rd_entry_d l B N →
      Rd_entry_d l q Q → Rd_entry_d l g G → Rd_entry_d l r R → Rt_tuple_d c r → Rd_entry_d i f (c 3) →
      Rd_entry_d Y B j ∧ (∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j)
  cover : ∀ y, M.mem y X ↔ ∃ t j x, Rd_entry_d t j D ∧ Rd_entry_d x y j
/-- 从原下降链和给定的实际 Ulam 调度构造传递极限、共同末腿和临界点俱乐部。
    阶段枚举、模型及理想沿对应的末腿解释，整份末载体并由这些末腿的像覆盖。 -/
theorem cl_scheduled_endpoint_l {ω Ω z E P S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω)
    (ef : M.IsSetFunction I E) (ed : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (A : Co_pmax_condition_d Z ω Ω z p) (B : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z A B)
    (prod : M.IsCartesianProduct I P Ω ω) (sd : M.IsDomainOf I P S)
    (stationary : ∀ p A, Rd_entry_d p A S → Oc_stationary_d Ω A)
    (disjoint : ∀ p q A B, Rd_entry_d p A S → Rd_entry_d q B S → p ≠ q → ∀ x, M.mem x A → ¬ M.mem x B) :
    ∃ F T Q G H As L a F' N J X R D C,
      Cl_scheduled_endpoint_d CM ω Ω z E P S F T Q G H As L a F' N J X R D C := by
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨F,run⟩ := cl_scheduled_tape_l CM (S := S) wf hw zero hΩ lim ef ed step disjoint
  have roots := cl_chain_condition_roots_l CM hw ed step
  obtain_dep ⟨W,frames,project⟩ := cl_tape_frames_l CM wf hw roots run
  obtain_dep ⟨T,Q,G,H,As,L,base,keep⟩ := frames.union_l CM hw lim.1
  have pre i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain)
      (ir : Rd_entry_d i r F) (slot : Cl_tape_slots_d r s v u w) :
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L := by
    have row := project i r s v u w ir slot
    obtain_dep ⟨_,_,tag,_,_⟩ := slot
    exact keep i s row v tag
  obtain_dep ⟨R,table⟩ := base.toCl_stage_columns_d.cones_l CM wf hw zero hΩ lim (.inl rfl) base.linear
    base.heights.1 base.heights.2 base.small base.strict ef
  obtain_dep ⟨D,legs⟩ := cl_limit_legs_zfc_l CM (α := Ω) (C := R)
  obtain_dep ⟨β,a,F',N,J,X,core,_,_,eq,sup,_,params,cones,move,_,cover⟩ :=
    base.toCl_stage_columns_d.simultaneous_limit_l CM wf hw zero hΩ lim base.linear
      base.heights.1 base.heights.2 base.common_keys.1 base.small base.strict ef table legs
  have eβ := eq rfl
  subst β
  have hh : Fn0_d Ω Ω H := fn0_of_function_l K ⟨base.heights.1,base.heights.2,fun i hi => by
    obtain ⟨δ,iδ⟩ := (base.heights.2 i).mp hi
    exact ⟨δ,base.small i δ iδ,iδ⟩⟩
  obtain_dep ⟨C,range,club⟩ := cl_tape_critical_club_l K lim run hh base.strict sup pre
  refine_pack ⟨F,T,Q,G,H,As,L,a,F',N,J,X,R,D,C,⟨prod,sd,stationary,run,base,core,
    range,club,params,⟨table.function,table.domain⟩,?_,⟨legs.function,legs.domain⟩,?_,cover⟩⟩
  · intro l r q g Y lr lq lg ly
    obtain_dep ⟨v,tag,eq,src,cone,_⟩ := cones l r q g Y lr lq lg ly
    exact ⟨v,tag,eq,src,cone⟩
  · intro i r s j v u w ir slots ij
    have kept := pre i r s v u w ir slots
    obtain_dep ⟨rows,ik,ia,en,onto,charts⟩ := base.tape_stage_l CM wf hw roots run ir slots kept
    obtain_dep ⟨jf,jk,ja,fix,ideals,_,read⟩ := move i j ij (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) rows ik ia charts
    refine_pack ⟨rows,ik,ia,en,onto,kept,jf,jk,ja,fix,ideals,charts,?_⟩
    intro l Y B q g r c f ly lb lq lg lr tag fi
    obtain_dep ⟨yb,q',g',r',f',d,V,c',lq',lg',lr',tag',fi',_,_,_,_,_,restriction⟩ := read l Y B ly lb
    have er := table.function.2 l r' r lr' lr
    subst r'
    have ec := rt_tuple_inj_l tag' tag
    subst c'
    obtain_dep ⟨v,vt,_,_,cone,_⟩ := cones l r q g B lr lq lg lb
    have ev := rt_tuple_inj_l vt tag
    subst v
    have ef := cone.function.2 i f' f fi' fi
    exact ⟨yb,ef ▸ restriction⟩

end YesMetaZFC.SetTheory.Pmax
