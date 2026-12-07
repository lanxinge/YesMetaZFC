import YesMetaZFC.SetTheory.Pmax.Closure.NativeStageAppend
import YesMetaZFC.SetTheory.Pmax.Closure.StageTapeSchedule

/-! # 任意后继作为原递归算子的实际值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 写入一个真实后继值时，每个旧位置仍读取完全相同的限制。 -/
theorem cl_recursive_append_l {op : M.Domain → M.Domain → Prop} {G α η r : M.Domain}
    (tape : M.IsRecursiveSequence I op G α) (len : M.SuccessorOf η α) (next : op G r) :
    ∃ G', M.IsRecursiveSequence I op G' η ∧ M.IsRestrictionOf I G G' α ∧ Rd_entry_d α r G' := by
  obtain_dep ⟨G',seq,read⟩ := Structure.IsSequenceOfLength.exists_append (value := r) K I tape.1
    (KP.successor_isOrdinal K tape.1.1 len) len
  have ne := KP.mem_irrefl_d K α
  have old {t y} (ht : M.mem t α) : Rd_entry_d t y G' ↔ Rd_entry_d t y G :=
    (read t y).trans ⟨fun h => h.elim id (fun h => (ne (h.1 ▸ ht)).elim),Or.inl⟩
  have cut : M.IsRestrictionOf I G G' α := ⟨tape.1.2.1.1,fun t y =>
    ⟨fun ty => ⟨(tape.1.2.2 t).mpr ⟨y,ty⟩,(read t y).mpr (.inl ty)⟩,fun h => (old h.1).mp h.2⟩⟩
  refine ⟨G',⟨seq,?_⟩,cut,(read α r).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro t ht y ty
  rcases (len t).mp ht with ht | same
  · obtain_dep ⟨P,hP,step⟩ := tape.2 t ht y ((old ht).mp ty)
    exact ⟨P,⟨hP.1,fun x a => (hP.2 x a).trans (and_congr_right fun hx =>
      (old (tape.1.1.transitive t ht x hx)).symm)⟩,step⟩
  · have eq := K.1.eq_of_same_members t α same
    subst t
    have eq := ((read α y).mp ty).elim (fun h => (ne ((tape.1.2.2 α).mpr ⟨y,h⟩)).elim) And.right
    exact ⟨G,cut,eq.symm ▸ next⟩

/-- 任意实际前段的后继写入同一递归，其滤子就是原调度选出的滤子。 -/
theorem cl_tape_successor_next_l {ω Ω z E S G k r s β b F' N' J' V C H j U : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (hw : M.IsOmega ω) (len : M.SuccessorOf (v 0) k)
    (codes : Scode_d I ω C) (uniform : Sc_uniform_schema_d M ω)
    (tape : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) G (v 0))
    (ir : Rd_entry_d k r G) (slots : Cl_tape_slots_d r s v u w)
    (next : Cl_countable_rows_native_d K ω z β b E F' N' J' V)
    (ord : M.IsOrdinal β) (βΩ : M.mem β Ω) (lt : M.mem (w 0) β) (move : Rd_entry_d (w 0) β j) (param : Rd_entry_d (w 1) b j)
    (fix : ∀ x, M.mem x (w 0) → Rd_entry_d x x j) (jfn : M.IsSetFunctionFromTo I j (w 5) V)
    (hf : M.IsSetFunction I H) (hd : M.IsDomainOf I ω H)
    (image : ∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y (w 3) ∧ Rd_entry_d Y A j)
    (legs : ∀ i Y A f c R d T, Rd_entry_d i Y (w 3) → Rd_entry_d i A N' → Rd_entry_d i f H →
      Smem_d I c Y R → Smem_d I d A T → Smap_d I ω c d Y A f ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j)
    (avoid : ∀ i J A, Rd_entry_d i J (w 4) → M.mem A J → ¬ M.mem A U)
    (meets : ∀ A, Cl_tape_request_d S G (v 6) k (w 0) (w 5) (w 4) A → M.mem A U)
    (trace : ∀ A y, M.MemberSubset A (w 0) → Rd_entry_d A y j → (M.mem (w 0) y ↔ M.mem A U)) :
    ∃ (G' r' s' : M.Domain) (v' : Fin 7 → M.Domain) (u' : Fin 4 → M.Domain),
      M.SuccessorOf (v' 0) (v 0) ∧ Cl_tape_next_d K ω Ω z E S G r' ∧
      M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) G' (v' 0) ∧ M.IsRestrictionOf I G G' (v 0) ∧
      Rd_entry_d (v 0) r' G' ∧ Cl_tape_slots_d r' s' v' u' (fun i : Fin 6 => [β,b,F',N',J',V].get i) ∧
      u' 3 = U ∧ It_map_d (v' 6) k (v 0) j := by
  obtain_dep ⟨_,run,old,_,_⟩ := cl_tape_state_read_l K tape ir slots
  have old' : Cl_stage_package_d K ω z E (v 2) (v 4) (v 5) k
      (fun i : Fin 6 => [w 0,w 1,w 2,w 3,w 4,w 5].get i) := by
    obtain_dep ⟨h,p,rows,chart⟩ := old
    exact ⟨h,p,rows,chart⟩
  obtain_dep ⟨C₀,D₀,incoming,kj⟩ := cl_native_successor_legs_l K hw len uniform run old' next (ord.mem lt)
    jfn move param fix hf hd image legs
  have higher t δ (tδ : Rd_entry_d t δ (v 4)) : M.mem δ β := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hH,dH,_,_,_,_,strict⟩ := run
    rcases (len t).mp ((dH t).mpr ⟨δ,tδ⟩) with tk | eq
    · exact ord.transitive (w 0) lt δ (strict t k δ (w 0) tk tδ old.1)
    · have tk := K.1.eq_of_same_members t k eq
      exact (hH.2 k δ (w 0) (tk ▸ tδ) old.1).symm ▸ lt
  obtain_dep ⟨η,T,Q,A,D,B,L,P,p,hη,run',pre,read,last,tag⟩ :=
    cl_native_run_append_l K hw codes uniform run next βΩ higher incoming
  have zj := (read k j len.predecessor_mem).mpr kj
  let v' : Fin 7 → M.Domain := fun i => [η,T,Q,A,D,B,L].get i
  obtain_dep ⟨_,_,_,nd,_,_,_,_,union⟩ := next.1
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Y,oy⟩ := (nd o).mp ow
  obtain_dep ⟨_,_,_,_,βY,_⟩ := next.root_fields_l K oy
  have βV := (union β).mpr ⟨o,ow,Y,oy,βY⟩
  obtain_dep ⟨g,gi⟩ := next.2
  obtain_dep ⟨e,ef,onto⟩ := co_stage_enum_kp_l K ⟨g,(co_inj0_iff_l K).mp gi⟩ βV
  have ok := tape.1.1.mem len.predecessor_mem
  have seed : Cl_tape_seed_d S G (v 0) L U := by
    intro l hl
    have eq := len.predecessor_eq K.1 ok hl
    subst l
    refine_pack ⟨r,s,j,ir,zj,v,u,w,slots,fun i J h A aJ => avoid i J A h aJ,?_,fun A y _ h₁ h₂ => trace A y h₁ h₂⟩
    intro A req
    exact meets A ((cl_tape_request_prefix_l (fun i f => (pre.common i k f len.predecessor_mem).symm)).mpr req)
  have cont : Cl_tape_continuous_d (v 0) β D := fun lim =>
    (it_successor_not_limit_l K.1 ok len lim).elim
  have oldPre := cl_tape_prefix_last_l K len tape ir slots
  obtain_dep ⟨r',s',step,slot⟩ := cl_tape_pack_l K (v := v') (U := U) tape.1.2.2 hη run' tag last ef onto seed cont (by
    intro i y t iy a b c slot
    have hi := (tape.1.2.2 i).mpr ⟨y,iy⟩
    have before := cl_tape_state_read_l K tape iy slot
    have sub : M.MemberSubset (a 0) (v 0) := fun x hx => ((before.1 x).mp hx).elim
      (tape.1.1.transitive i hi x) (fun same => (K.1.eq_of_same_members x i same).symm ▸ hi)
    have old := cl_stage_prefix_native_iff_l.mp (oldPre i y t iy a b c slot)
    exact cl_stage_prefix_native_iff_l.mpr (old.trans_kp_l K pre sub before.2.1.2.1 run.2.1 run.2.2.2.1))
  obtain_dep ⟨G',tape',cut,edge⟩ := cl_recursive_append_l K tape hη step
  exact_pack ⟨G',r',s',v',_,hη,step,tape',cut,edge,slot,rfl,zj⟩

end YesMetaZFC.SetTheory.Pmax
