import YesMetaZFC.SetTheory.Pmax.Closure.StageTapeSyntax
import YesMetaZFC.SetTheory.Pmax.Closure.NativeRowIdeal

/-! # 到期任务的唯一性、正性和前段不变性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

section Native
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 在保留旧图的新前段中，旧枚举项仍读取同一个阶段载体和原模型码。 -/
theorem cl_tape_stage_native_l {ω Ω z E S F α T Q G H As L P i r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (h : Cl_stage_run_native_d K ω Ω z E α T Q G H As L P)
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α)
    (ir : Rd_entry_d i r F) (slots : Cl_tape_slots_d r s v u w)
    (pre : Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L) :
    Cl_countable_rows_native_d K ω z (w 0) (w 1) E (w 2) (w 3) (w 4) (w 5) ∧
    Rd_entry_d i (w 0) H ∧ Rd_entry_d i (w 1) As ∧
    Fn0_d ω (w 5) (u 2) ∧ (∀ x, M.mem x (w 5) → ∃ n, M.mem n ω ∧ Rd_entry_d n x (u 2)) ∧
    ∀ l q, Rd_entry_d l q Q → ∃ c Y R, Rd_entry_d l Y (w 3) ∧ Rd_entry_d i c q ∧ Smem_d I c Y R := by
  obtain_dep ⟨len,valid,⟨δ,a,rows,chart⟩,en,onto⟩ := cl_tape_state_read_l K run ir slots
  obtain_dep ⟨_,qd,_,gd,_⟩ := h
  obtain_dep ⟨_,q₀d,_,g₀d,_⟩ := valid
  refine_pack ⟨rows,(pre.heights i (w 0) len.predecessor_mem).mpr δ,
    (pre.parameters i (w 1) len.predecessor_mem).mpr a,en,onto,?_⟩
  intro l q lq
  have lw := (qd l).mpr ⟨q,lq⟩
  obtain ⟨q₀,lq₀⟩ := (q₀d l).mp lw
  obtain ⟨g₀,lg₀⟩ := (g₀d l).mp lw
  obtain_dep ⟨g,lg⟩ := (gd l).mp lw
  obtain_dep ⟨c,Y,R,lY,ic,sm⟩ := chart l q₀ lq₀
  exact_pack ⟨c,Y,R,lY,((pre.columns l q₀ g₀ q g lq₀ lg₀ lq lg).1 i c len.predecessor_mem).mpr ic,sm⟩

/-- 比较后继的旧目标处，新增箭头不改变该处的任务集合。 -/
theorem cl_tape_request_prefix_l {S F L L' k κ X J A : M.Domain}
    (arrows : ∀ i f, It_map_d L i k f ↔ It_map_d L' i k f) :
    Cl_tape_request_d S F L k κ X J A ↔ Cl_tape_request_d S F L' k κ X J A := by
  refine ⟨?_,?_⟩
  · rintro ⟨ax,sub,pos,i,n,p,C,r,s,B,f,tag,ps,kc,ir,v,u,w,slots,nB,ik,bA⟩
    exact_pack ⟨ax,sub,pos,i,n,p,C,r,s,B,f,tag,ps,kc,ir,v,u,w,slots,nB,(arrows i f).mp ik,bA⟩
  · rintro ⟨ax,sub,pos,i,n,p,C,r,s,B,f,tag,ps,kc,ir,v,u,w,slots,nB,ik,bA⟩
    exact_pack ⟨ax,sub,pos,i,n,p,C,r,s,B,f,tag,ps,kc,ir,v,u,w,slots,nB,(arrows i f).mpr ik,bA⟩

/-- 任务的唯一性来自原枚举和共同箭头的逐行限制。无到期正集时使用该行的整个临界点。 -/
theorem cl_tape_seed_select_native_l {ω Ω z E S F α T Q G H As L P k κ a F₀ N J X : M.Domain}
    (h : Cl_stage_run_native_d K ω Ω z E α T Q G H As L P) (hw : M.IsOmega ω)
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α)
    (pre : ∀ i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
      Rd_entry_d i r F → Cl_tape_slots_d r s v u w →
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L)
    (old : Cl_countable_rows_native_d K ω z κ a E F₀ N J X)
    (theory : ∀ i Y U, Rd_entry_d i Y N → Rd_entry_d i U J → Cl_ideal_row_d K κ Y U)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ x, M.mem x C → ¬ M.mem x D) :
    ∃ i Y U A, Rd_entry_d i Y N ∧ Rd_entry_d i U J ∧ M.mem A Y ∧ Ideal.Id_pos_d κ U A ∧
      (∀ B, Cl_tape_request_d S F L k κ X J B → B = A) ∧
      (Cl_tape_request_d S F L k κ X J A ∨ A = κ ∧ ¬ ∃ B, Cl_tape_request_d S F L k κ X J B) := by
  classical
  have uniq {A B : M.Domain} (a : Cl_tape_request_d S F L k κ X J A) (b : Cl_tape_request_d S F L k κ X J B) : A = B := by
    obtain_dep ⟨_,_,_,i,n,p,C,r,s,M₀,f,tag,ps,kc,ir,v,u,w,slot,en,ik,fA⟩ := a
    obtain_dep ⟨_,_,_,j,m,q,D,r',s',N₀,g,tag',qs,kd,jr,v',u',w',slot',en',jk,gB⟩ := b
    have eq := Classical.byContradiction (fun pq : p ≠ q => disjoint p q C D ps qs pq κ kc kd)
    subst q
    obtain_dep ⟨eq,eq'⟩ := kpair_injective_l M tag tag'
    subst j m
    have eq := run.1.2.1.2 i r r' ir jr
    subst r'
    obtain_dep ⟨_,_,eu,_⟩ := cl_tape_slots_unique_l slot slot'
    change u = u' at eu
    subst u'
    obtain_dep ⟨rows,_,_,enum,_,chart⟩ := cl_tape_stage_native_l K h run ir slot (pre i r s v u w ir slot)
    have enFn := fn0_function_l K enum
    have e := enFn.1.2 n M₀ N₀ en en'
    subst N₀
    obtain_dep ⟨_,_,nf,_,_,_,_,_,union⟩ := rows.1
    obtain_dep ⟨l,lw,Y,lY,mY⟩ := (union M₀).mp (enFn.output_mem_of_pairMember en)
    obtain_dep ⟨_,qd,_,gd,_,_,diag,_,common,_,_,_,_,_,_,_,lf,ld,_⟩ := h
    obtain_dep ⟨q,lq⟩ := (qd l).mp lw
    obtain ⟨g₀,lg⟩ := (gd l).mp lw
    obtain_dep ⟨c,V,R,lv,ic,src⟩ := chart l q lq
    have eq := nf.2 l Y V lY lv
    obtain_dep ⟨p,ip,pf⟩ := ik
    obtain_dep ⟨p',ip',pg⟩ := jk
    have fg := lf.2 p f g pf (kpair_unique_l M K.1 ip' ip ▸ pg)
    subst g
    let d := diag l q g₀ lq lg
    have edge := (ld p).mpr ⟨f,pf⟩
    obtain_dep ⟨t,pt⟩ := (d.map_domain p).mp edge
    have it : It_map_d g₀ i k t := ⟨p,ip,pt⟩
    obtain_dep ⟨f₀,if₀,read⟩ := common l l q g₀ q g₀ lq lg lq lg i k t t it it
    obtain_dep ⟨n,tag,nf⟩ := if₀
    have e := lf.2 p f f₀ pf (kpair_unique_l M K.1 tag ip ▸ nf)
    subst f₀
    have read := (read c V R c V R ic ic src.1 src.1).1
    obtain_dep ⟨c',kc⟩ := (d.model_domain k).mp (d.order.bound i k ⟨p,ip,edge⟩).2
    obtain_dep ⟨W,R',dst⟩ := d.models k c' kc
    have arrow := d.elementary i k t c V R c' W R' it ic kc src.1 dst
    exact arrow.1.1.1.2 M₀ A B ((read M₀ A).mpr ⟨eq ▸ mY,fA⟩) ((read M₀ B).mpr ⟨eq ▸ mY,gB⟩)
  obtain_dep ⟨_,_,_,nd,_,jd,_,_,union⟩ := old.1
  by_cases req : ∃ A, Cl_tape_request_d S F L k κ X J A
  · obtain_dep ⟨A,r⟩ := req
    obtain_dep ⟨i,iw,Y,iy,ay⟩ := (union A).mp r.1
    obtain_dep ⟨U,iu⟩ := (jd i).mp iw
    exact_pack ⟨i,Y,U,A,iy,iu,ay,⟨r.2.1,r.2.2.1 i U iu⟩,(fun B b => uniq b r),.inl r⟩
  · obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
    obtain_dep ⟨U,iu⟩ := (jd i).mp iw
    obtain_dep ⟨c,R,_,src,_,δ,J₀,eqδ,eqJ,id,_⟩ := theory i Y U iy iu
    have pos : ¬ M.mem κ U := fun h => id.2 ((smem_member_l I src.1 src.2 δ J₀).mpr
      (eqJ.symm ▸ eqδ.symm ▸ h))
    exact_pack ⟨i,Y,U,κ,iy,iu,eqδ ▸ δ.property,⟨fun _ ht => ht,pos⟩,(fun B b => (req ⟨B,b⟩).elim),.inr ⟨rfl,req⟩⟩

/-- 末值的限制证书给出整个前段的保留式，末坐标本身用实际列的函数性。 -/
theorem cl_tape_prefix_last_l {ω Ω z E S F k r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (len : M.SuccessorOf (v 0) k)
    (tape : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F (v 0))
    (kr : Rd_entry_d k r F) (slots : Cl_tape_slots_d r s v u w) :
    ∀ i t p, Rd_entry_d i t F → ∀ (f : Fin 7 → M.Domain) (g : Fin 4 → M.Domain) (h : Fin 6 → M.Domain),
      Cl_tape_slots_d t p f g h → Cl_stage_prefix_native_d f v := by
  obtain_dep ⟨F₀,_,cut,v',u',w',slot',state,_,_,old⟩ := cl_tape_next_read_l K tape kr
  obtain_dep ⟨_,ev,eu,ew⟩ := cl_tape_slots_unique_l slot' slots
  subst v' u' w'
  have qf := state.2.1.1
  have gf := state.2.1.2.2.1
  intro i t p it f g h slot
  rcases (len i).mp ((tape.1.2.2 i).mpr ⟨t,it⟩) with ik | same
  · exact old i t p ((cut.2 i t).mpr ⟨ik,it⟩) f g h slot
  · have ei := K.1.eq_of_same_members i k same
    subst i
    have et := tape.1.2.1.2 k t r it kr
    subst t
    obtain_dep ⟨_,ef,_,_⟩ := cl_tape_slots_unique_l slot slot'
    subst f
    refine ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,?_⟩
    intro i Q G Q' G' iq ig iq' ig'
    have eqQ := qf.2 i Q' Q iq' iq
    have eqG := gf.2 i G' G ig' ig
    subst Q' G'
    exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

/-- 后继时直接读取实际末值及其限制。得到一个共同正规超滤子，包含全部到期任务并避开所有行理想。 -/
theorem cl_tape_last_seed_l (sep : Sep_schema_d M) {ω Ω z E S F α k r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (hw : M.IsOmega ω) (len : M.SuccessorOf α k)
    (tape : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α)
    (kr : Rd_entry_d k r F) (slots : Cl_tape_slots_d r s v u w)
    (theory : ∀ i Y U, Rd_entry_d i Y (w 3) → Rd_entry_d i U (w 4) → Cl_ideal_row_d K (w 0) Y U)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ x, M.mem x C → ¬ M.mem x D) :
    ∃ A U, M.mem A U ∧ M.MemberSubset U (w 5) ∧ FilterZF.Sf_ultra_d (w 5) (w 0) U ∧
      Cl_normal_d (w 5) (w 0) U ∧
      (∀ i J B, Rd_entry_d i J (w 4) → M.mem B J → ¬ M.mem B U) ∧
      (∀ B, Cl_tape_request_d S F (v 6) k (w 0) (w 5) (w 4) B → M.mem B U) ∧
      (Cl_tape_request_d S F (v 6) k (w 0) (w 5) (w 4) A ∨
        A = w 0 ∧ ¬ ∃ B, Cl_tape_request_d S F (v 6) k (w 0) (w 5) (w 4) B) := by
  have state := cl_tape_state_read_l K tape kr slots
  have eq := state.1.eq K.1 len
  have run := state.2.1
  have rows := state.2.2.1.2.2.1
  have nativeTape : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F (v 0) := eq.symm ▸ tape
  have pre := cl_tape_prefix_last_l K state.1 nativeTape kr slots
  obtain_dep ⟨i,Y,J,A,iy,ij,ay,pos,unique,choice⟩ :=
    cl_tape_seed_select_native_l K run hw nativeTape (fun i r s v u w ir slot =>
      cl_stage_prefix_native_iff_l.mp (pre i r s ir v u w slot)) rows theory disjoint
  obtain_dep ⟨_,U,_,au,sub,ultra,normal,avoid⟩ := rows.seed_l K sep hw theory iy ij ay pos
  exact_pack ⟨A,U,au,sub,ultra,normal,avoid,fun B req => (unique B req).symm ▸ au,choice⟩

/-- 把实际零值装入原递归图。其自身在零处的限制就是原空集。 -/
theorem cl_tape_root_install_l {ω Ω z E S r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (next : Cl_tape_next_d K ω Ω z E S z r) (slots : Cl_tape_slots_d r s v u w) :
    ∃ G, M.SuccessorOf (v 0) z ∧ M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) G (v 0) ∧ Rd_entry_d z r G := by
  have original := next
  obtain_dep ⟨i,s',dom,v',u',w',slots',state,_,_,_⟩ := next
  obtain_dep ⟨_,ev,eu,ew⟩ := cl_tape_slots_unique_l slots' slots
  change v' = v at ev
  change u' = u at eu
  change w' = w at ew
  subst v' u' w'
  have eq := K.1.eq_of_same_members i z fun x => iff_of_false
    (fun hx => ((dom x).mp hx).elim fun _ ⟨p,_,pz⟩ => zero p pz) (zero x)
  subst i
  have len := state.1
  have only {t} (ht : M.mem t (v 0)) : t = z :=
    ((len t).mp ht).elim (fun tz => (zero t tz).elim) (K.1.eq_of_same_members t z)
  obtain_dep ⟨o,eo,ow⟩ := hw.1.1
  have oz : M.IsOrdinal z := K.1.eq_of_same_members o z (fun x => iff_of_false (eo x) (zero x)) ▸
    (hw.isOrdinal K).mem ow
  obtain_dep ⟨B,b⟩ := KP.exists_singleton K r
  obtain_dep ⟨G,fn,read⟩ := fn0_constant_l K (A := v 0) ((b r).mpr rfl)
  have gf := fn0_function_l K fn
  have cut : M.IsRestrictionOf I z G z := ⟨fun p pz => (zero p pz).elim,fun x y =>
    ⟨fun ⟨p,_,pz⟩ => (zero p pz).elim,fun h => (zero x h.1).elim⟩⟩
  refine ⟨G,len,⟨⟨KP.successor_isOrdinal K oz len,gf.1,gf.2.1⟩,?_⟩,
    (read z r).mpr ⟨len.predecessor_mem,rfl⟩⟩
  intro t ht y ty
  have tz := only ht
  have yr := ((read t y).mp ty).2
  exact ⟨z,tz.symm ▸ cut,yr.symm ▸ original⟩

end Native

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem Cl_stage_run_d.tape_stage_l {ω Ω z E S F α T Q G H As L i r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Q G H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α)
    (ir : Rd_entry_d i r F) (slots : Cl_tape_slots_d r s v u w)
    (pre : Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L) :
    Cl_limit_row_table_d CM ω Ω z (w 0) (w 1) E (w 2) (w 3) (w 4) (w 5) ∧
    Rd_entry_d i (w 0) H ∧ Rd_entry_d i (w 1) As ∧
    M.IsSetFunctionFromTo I (u 2) ω (w 5) ∧ M.IsRangeOf I (w 5) (u 2) ∧
    ∀ l q, Rd_entry_d l q Q → ∃ c Y R, Rd_entry_d l Y (w 3) ∧ Rd_entry_d i c q ∧ Smem_d I c Y R := by
  obtain_dep ⟨_,valid⟩ := h.native_l CM wf hw roots
  obtain_dep ⟨rows,δ,a,en,onto,charts⟩ := cl_tape_stage_native_l K valid run ir slots pre
  exact_pack ⟨(cl_countable_rows_iff_l CM wf hw roots).mp rows,δ,a,fn0_function_l K en,
    (fun x => ⟨fun hx => (onto x hx).imp fun _ hn => hn.2,fun ⟨_,entry⟩ => (en.bound_l entry).2⟩),charts⟩

/-- 背景运行与传递条件使用同一个到期任务判据。 -/
theorem Cl_stage_run_d.tape_seed_select_l {ω Ω z E S F α T Q G H As L k κ a F₀ N J X : M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Q G H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α)
    (pre : ∀ i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
      Rd_entry_d i r F → Cl_tape_slots_d r s v u w →
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Q G H As L)
    (old : Cl_limit_row_table_d CM ω Ω z κ a E F₀ N J X)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ x, M.mem x C → ¬ M.mem x D) :
    ∃ i Y U A, Rd_entry_d i Y N ∧ Rd_entry_d i U J ∧ M.mem A Y ∧ Ideal.Id_pos_d κ U A ∧
      ∀ B, Cl_tape_request_d S F L k κ X J B → B = A := by
  obtain_dep ⟨_,valid⟩ := h.native_l CM wf hw roots
  obtain_dep ⟨i,Y,U,A,iy,iu,ay,pos,unique,_⟩ := cl_tape_seed_select_native_l K valid hw run pre (old.native_table_l CM)
    (fun j Y L jy jl => by
      obtain_dep ⟨c,R,_,src,_⟩ := old.theory j Y L jy jl
      exact_pack ⟨c,R,src.transitive,src.model,src.kp,⟨κ,src.kappa_mem⟩,⟨L,src.ideal_mem⟩,rfl,rfl,src.ideal,src.normal⟩) disjoint
  exact_pack ⟨i,Y,U,A,iy,iu,ay,pos,unique⟩

end YesMetaZFC.SetTheory.Pmax
