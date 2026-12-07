import YesMetaZFC.SetTheory.Pmax.Closure.StageRunSyntax
import YesMetaZFC.SetTheory.Pmax.Closure.StageFrameSuccessor
import YesMetaZFC.SetTheory.Pmax.Hull.BranchRecursion
import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleSeed

/-! # 同时运行的超限递归值与 Ulam 任务检查 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 主七元组仍是原前段码。附码保存阶段证书表、末阶段证书、枚举和入边滤子。 -/
set_predicate Cl_tape_slots_d / cl_tape_slots_m (r s v:7 u:4 w:6) in M using (Extensional M) :=
  ⟪∃ q, kpair0_sat_l(r,s,q) ∧ rt_tuple_sat_l(v,s) ∧ rt_tuple_sat_l(u,q) ∧ rt_tuple_sat_l(w,u[1] )⟫

set_predicate Cl_stage_prefix_native_d / cl_stage_prefix_m (v:7 w:7) in M using (Extensional M) :=
  ⟪(∀ t s, s ∈ v[0] → (rd_entry0_sat_l(t,s,w[1] ) ↔ rd_entry0_sat_l(t,s,v[1] ))) ∧
    (∀ t k, t ∈ v[0] → (rd_entry0_sat_l(t,k,w[4] ) ↔ rd_entry0_sat_l(t,k,v[4] ))) ∧
    (∀ t a, t ∈ v[0] → (rd_entry0_sat_l(t,a,w[5] ) ↔ rd_entry0_sat_l(t,a,v[5] ))) ∧
    (∀ t s f, s ∈ v[0] → (It_map_d(w[6] ,t,s,f) ↔ It_map_d(v[6] ,t,s,f))) ∧
    ∀ i Q G Q' G', rd_entry0_sat_l(i,Q,v[2] ) → rd_entry0_sat_l(i,G,v[3] ) → rd_entry0_sat_l(i,Q',w[2] ) → rd_entry0_sat_l(i,G',w[3] ) →
      (∀ t c, t ∈ v[0] → (rd_entry0_sat_l(t,c,Q') ↔ rd_entry0_sat_l(t,c,Q))) ∧
      ∀ t s f, s ∈ v[0] → (It_map_d(G',t,s,f) ↔ It_map_d(G,t,s,f))⟫

theorem cl_stage_prefix_native_iff_l {v w : Fin 7 → M.Domain} : Cl_stage_prefix_native_d v w ↔
    Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) :=
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.order,h.heights,h.parameters,h.common,h.columns⟩⟩

theorem cl_tape_slots_unique_l {r s t : M.Domain} {v v' : Fin 7 → M.Domain} {u u' : Fin 4 → M.Domain}
    {w w' : Fin 6 → M.Domain} (a : Cl_tape_slots_d r s v u w) (b : Cl_tape_slots_d r t v' u' w') :
    s = t ∧ v = v' ∧ u = u' ∧ w = w' := by
  obtain_dep ⟨q,tag,vs,uq,wt⟩ := a
  obtain_dep ⟨q',tag',vs',uq',wt'⟩ := b
  obtain_dep ⟨eq,eq'⟩ := kpair_injective_l M tag tag'
  subst t q'
  have eu : u = u' := rt_tuple_inj_l uq uq'
  subst u'
  exact ⟨rfl,rt_tuple_inj_l vs vs',rfl,rt_tuple_inj_l wt wt'⟩

variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

set_predicate Cl_tape_state_d / cl_tape_state_m (ω Ω z E i v:7 u:4 w:6) in M using K,K.1 :=
  ⟪KP.succ0_sat_l(v[0] ,i) ∧ Cl_stage_run_native_d(ω,Ω,z,E,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,u[0] ) ∧
    Cl_stage_package_d(ω,z,E,v[2] ,v[4] ,v[5] ,i,w) ∧ fn0_sat_l(ω,w[5] ,u[2] ) ∧
    ∀ x ∈ w[5] , ∃ n ∈ ω, rd_entry0_sat_l(n,x,u[2] )⟫

/-- 当前载体并里在全部行理想之外的任务。枚举项从实际旧递归值读出。 -/
set_predicate Cl_tape_request_d / cl_tape_request_m (S F L k κ X J A) in M using K.1 :=
  ⟪A ∈ X ∧ A ⊆ κ ∧ (∀ i U, rd_entry0_sat_l(i,U,J) → A ∉ U) ∧
    ∃ i n p C r s B f, kpair0_sat_l(p,i,n) ∧ rd_entry0_sat_l(p,C,S) ∧ κ ∈ C ∧
      rd_entry0_sat_l(i,r,F) ∧ ∃ v : 7, ∃ u : 4, ∃ w : 6, Cl_tape_slots_d(r,s,v,u,w) ∧
        rd_entry0_sat_l(n,B,u[2] ) ∧ It_map_d(L,i,k,f) ∧ rd_entry0_sat_l(B,A,f)⟫

/-- 只有实际后继需要滤子档案。旧临界点在新箭头下的种子成员检验覆盖整行并。 -/
set_predicate Cl_tape_seed_d / cl_tape_seed_m (S F i L U) in M using K,K.1 :=
  ⟪∀ k, KP.succ0_sat_l(i,k) → ∃ r s g, rd_entry0_sat_l(k,r,F) ∧ It_map_d(L,k,i,g) ∧
    ∃ v : 7, ∃ u : 4, ∃ w : 6, Cl_tape_slots_d(r,s,v,u,w) ∧
      (∀ l J, rd_entry0_sat_l(l,J,w[4] ) → ∀ A ∈ J, A ∉ U) ∧
      (∀ A, Cl_tape_request_d(S,F,L,k,w[0] ,w[5] ,w[4] ,A) → A ∈ U) ∧
      ∀ A y, A ∈ w[5] → A ⊆ w[0] → rd_entry0_sat_l(A,y,g) → (w[0] ∈ y ↔ A ∈ U)⟫

set_predicate Cl_tape_continuous_d / cl_tape_continuous_m (i β H) in M using K,K.1 :=
  ⟪KP.limit0_sat_l(i) → ∀ x, x ∈ β ↔ ∃ t ∈ i, ∃ k, rd_entry0_sat_l(t,k,H) ∧ x ∈ k⟫

/-- 递归值本身是实际集合。与全部旧值逐项相容，且后继接到旧枚举的到期任务。 -/
set_predicate Cl_tape_next_d / cl_tape_next_m (ω Ω z E S F r) in M using K,K.1,I :=
  ⟪∃ i s, esp_domain(i,F) ∧ ∃ v : 7, ∃ u : 4, ∃ w : 6, Cl_tape_slots_d(r,s,v,u,w) ∧
    Cl_tape_state_d(ω,Ω,z,E,i,v,u,w) ∧ Cl_tape_seed_d(S,F,i,v[6] ,u[3] ) ∧
    Cl_tape_continuous_d(i,w[0] ,v[4] ) ∧
    ∀ j r' s', rd_entry0_sat_l(j,r',F) → ∀ v' : 7, ∀ u' : 4, ∀ w' : 6,
      Cl_tape_slots_d(r',s',v',u',w') → Cl_stage_prefix_native_d(v',v)⟫

/-- 将已经实际构造的阶段、枚举及滤子写成同一个递归值。 -/
theorem cl_tape_pack_l {ω Ω z E S F i p P e U : M.Domain} {v : Fin 7 → M.Domain} {w : Fin 6 → M.Domain}
    (dom : M.IsDomainOf I i F) (len : M.SuccessorOf (v 0) i)
    (run : Cl_stage_run_native_d K ω Ω z E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) P)
    (tag : Rt_tuple_d w p) (row : Cl_stage_package_d K ω z E (v 2) (v 4) (v 5) i w)
    (fn : Fn0_d ω (w 5) e) (onto : ∀ x, M.mem x (w 5) → ∃ n, M.mem n ω ∧ Rd_entry_d n x e)
    (seed : Cl_tape_seed_d S F i (v 6) U) (cont : Cl_tape_continuous_d i (w 0) (v 4))
    (pre : ∀ j r s, Rd_entry_d j r F → ∀ (v' : Fin 7 → M.Domain) (u' : Fin 4 → M.Domain) (w' : Fin 6 → M.Domain),
      Cl_tape_slots_d r s v' u' w' → Cl_stage_prefix_native_d v' v) :
    ∃ r s, Cl_tape_next_d K ω Ω z E S F r ∧
      Cl_tape_slots_d r s v (fun j : Fin 4 => [P,p,e,U].get j) w := by
  let u : Fin 4 → M.Domain := fun j => [P,p,e,U].get j
  obtain_dep ⟨s,vs⟩ := rt_tuple_exists_l K v
  obtain_dep ⟨q,uq⟩ := rt_tuple_exists_l K u
  obtain_dep ⟨r,rq⟩ := (I).total s q
  have slots : Cl_tape_slots_d r s v u w := ⟨q,rq,vs,uq,tag⟩
  exact ⟨r,s,⟨i,s,dom,v,u,w,slots,⟨len,run,row,fn,onto⟩,seed,cont,pre⟩,slots⟩

/-- 原初始行表实际生成递归的零值，枚举覆盖同一阶段的整个载体并。 -/
theorem cl_tape_root_l {ω Ω z E S F δ a F₀ N J X C : M.Domain}
    (rows : Cl_countable_rows_native_d K ω z δ a E F₀ N J X) (codes : Scode_d I ω C)
    (choose : ∀ (φ : BinarySchema 4) (ρ : Env M 4),
      (∀ i, M.mem i ω → ∃ p, φ.denote ρ i p) →
      ∃ A B, Fn0_d ω B A ∧ ∀ i p, Rd_entry_d i p A → φ.denote ρ i p)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (δΩ : M.mem δ Ω) (dom : M.IsDomainOf I z F) :
    ∃ (r s : M.Domain) (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain), Cl_tape_next_d K ω Ω z E S F r ∧
      Cl_tape_slots_d r s v u (fun j : Fin 6 => [δ,a,F₀,N,J,X].get j) := by
  obtain_dep ⟨η,T,Q,G,H,As,L,_,P,p,len,run,zδ,za,_,tag,_,charts⟩ := cl_root_run_native_l K rows codes choose hw zero δΩ
  obtain_dep ⟨_,_,_,nf,_,_,_,_,union⟩ := rows.1
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Y,oy⟩ := (nf o).mp ow
  obtain_dep ⟨_,_,_,_,δY,_⟩ := rows.root_fields_l K oy
  have δX := (union δ).mpr ⟨o,ow,Y,oy,δY⟩
  obtain_dep ⟨g,hg⟩ := rows.2
  obtain_dep ⟨e,fn,onto⟩ := co_stage_enum_kp_l K ⟨g,(co_inj0_iff_l K).mp hg⟩ δX
  let v : Fin 7 → M.Domain := fun j => [η,T,Q,G,H,As,L].get j
  obtain_dep ⟨r,s,next,slots⟩ := cl_tape_pack_l K (v := v) (U := z) dom len run tag ⟨zδ,za,rows,charts⟩ fn onto
    (fun k sk => (zero k sk.predecessor_mem).elim)
    (fun lim => by obtain_dep ⟨x,xz⟩ := lim.2.1; exact (zero x xz).elim)
    (fun j r _ jr _ _ _ _ => (zero j ((dom j).mpr ⟨r,jr⟩)).elim)
  exact_pack ⟨r,s,v,_,next,slots⟩

/-- 用递归图在当前坐标的实际限制恢复选择时使用的完整旧前段。 -/
theorem cl_tape_next_read_l {ω Ω z E S F α i r : M.Domain}
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α) (ir : Rd_entry_d i r F) :
    ∃ F₀ s, M.IsRestrictionOf I F₀ F i ∧
      ∃ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
        Cl_tape_slots_d r s v u w ∧ Cl_tape_state_d K ω Ω z E i v u w ∧
        Cl_tape_seed_d S F₀ i (v 6) (u 3) ∧ Cl_tape_continuous_d i (w 0) (v 4) ∧
        ∀ j r' s', Rd_entry_d j r' F₀ → ∀ (v' : Fin 7 → M.Domain) (u' : Fin 4 → M.Domain) (w' : Fin 6 → M.Domain),
          Cl_tape_slots_d r' s' v' u' w' → Cl_stage_prefix_native_d v' v := by
  have hi := (run.1.2.2 i).mpr ⟨r,ir⟩
  obtain_dep ⟨F₀,cut,k,s,dom,v,u,w,slots,valid,seed,cont,pre⟩ := run.2 i hi r ir
  have eq := K.1.eq_of_same_members k i fun t => (dom t).trans ((run.1.restriction hi cut).2.2 t).symm
  subst k
  exact_pack ⟨F₀,s,cut,v,u,w,slots,valid,seed,cont,pre⟩

theorem cl_tape_state_read_l {ω Ω z E S F α i r s : M.Domain}
    {v : Fin 7 → M.Domain} {u : Fin 4 → M.Domain} {w : Fin 6 → M.Domain}
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α)
    (ir : Rd_entry_d i r F) (slots : Cl_tape_slots_d r s v u w) : Cl_tape_state_d K ω Ω z E i v u w := by
  obtain_dep ⟨_,s',_,v',u',w',code,state,_⟩ := cl_tape_next_read_l K run ir
  obtain_dep ⟨_,ev,eu,ew⟩ := cl_tape_slots_unique_l code slots
  exact ev ▸ eu ▸ ew ▸ state

theorem cl_stage_run_native_view_l {ω Ω z E α T Qs Gs H As L S : M.Domain}
    (h : Cl_stage_run_native_d K ω Ω z E α T Qs Gs H As L S) :
    Cl_stage_view_d K (fun δ a F N J X => Cl_countable_rows_native_d K ω z δ a E F N J X)
      ω Ω α T Qs Gs H As L := by
  obtain_dep ⟨qf,qd,gf,gd,af,ad,diag,⟨_,sd,packages⟩,common,carrier,move,fix,param,lin,hf,hd,lf,ld,diagonal,small,strict⟩ := h
  refine_pack ⟨⟨⟨qf,qd⟩,⟨gf,gd⟩,⟨af,ad⟩,diag,?_,common,carrier,move,fix,param⟩,
    lin,⟨hf,hd⟩,⟨lf,ld⟩,diagonal,small,strict⟩
  intro t ht
  obtain_dep ⟨r,tr⟩ := (sd t).mp ht
  obtain_dep ⟨v,_,tk,ta,table,charts⟩ := packages t r tr
  exact_pack ⟨v 0,v 1,v 2,v 3,v 4,v 5,table,tk,ta,charts⟩

/-- 从实际递归值读取七元前段列。保留关系全部来自后值的实际限制。 -/
theorem cl_tape_frames_native_l {ω Ω z E S F α : M.Domain}
    (run : M.IsRecursiveSequence I (Cl_tape_next_d K ω Ω z E S) F α) :
    ∃ D, Cl_stage_frame_view_d K (fun δ a F N J X => Cl_countable_rows_native_d K ω z δ a E F N J X) ω Ω α α D ∧
      ∀ i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
        Rd_entry_d i r F → Cl_tape_slots_d r s v u w → Rd_entry_d i s D := by
  obtain_dep ⟨D,df,dd,proj⟩ := cl_pair_column_l K run.1.2.1 run.1.2.2 false
  have write i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain)
      (ir : Rd_entry_d i r F) (slot : Cl_tape_slots_d r s v u w) : Rd_entry_d i s D := by
    obtain_dep ⟨q,tag,_,_,_⟩ := slot
    exact (proj i s).mpr ⟨r,ir,(rp_proj_pair_l K.1 tag false).mpr rfl⟩
  have pick {i s : M.Domain} (is : Rd_entry_d i s D) : ∃ r R, ∃ (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain)
      (w : Fin 6 → M.Domain), Rd_entry_d i r F ∧ M.IsRestrictionOf I R F i ∧ Cl_tape_slots_d r s v u w ∧
        Cl_tape_state_d K ω Ω z E i v u w ∧ ∀ j r' s', Rd_entry_d j r' R →
          ∀ (v' : Fin 7 → M.Domain) (u' : Fin 4 → M.Domain) (w' : Fin 6 → M.Domain),
            Cl_tape_slots_d r' s' v' u' w' → Cl_stage_prefix_native_d v' v := by
    obtain_dep ⟨r,ir,rs⟩ := (proj i s).mp is
    obtain_dep ⟨R,t,cut,v,u,w,slot,state,_,_,pre⟩ := cl_tape_next_read_l K run ir
    have code := slot
    obtain_dep ⟨q,tag,_,_,_⟩ := slot
    have e : s = t := (rp_proj_pair_l K.1 tag false).mp rs
    exact_pack ⟨r,R,v,u,w,ir,cut,e.symm ▸ code,state,pre⟩
  have inside {i j l : M.Domain} (oj : M.IsOrdinal j) (ij : M.mem i j) (len : M.SuccessorOf l i) : M.MemberSubset l j :=
    fun x hx => ((len x).mp hx).elim (oj.transitive i ij x) (fun h => (K.1.eq_of_same_members x i h).symm ▸ ij)
  refine ⟨D,⟨run.1.1,⟨df,dd⟩,?_,?_,?_⟩,write⟩
  · intro i s is
    obtain_dep ⟨r,_,v,u,w,ir,_,slots,valid,_⟩ := pick is
    obtain_dep ⟨_,_,cv,_,_⟩ := slots
    exact ⟨v,cv,inside run.1.1 ((run.1.2.2 i).mpr ⟨r,ir⟩) valid.1,
      cl_stage_run_native_view_l K valid.2.1⟩
  · intro i j p q ij ip jq a b pa qb
    obtain_dep ⟨r,R,v,u,w,ir,_,slots,valid,_⟩ := pick ip
    obtain_dep ⟨r',R',v',u',w',jr,cut,slots',valid',pre⟩ := pick jq
    have slot := slots
    obtain_dep ⟨_,_,vp,_,_⟩ := slots
    obtain_dep ⟨_,_,vq,_,_⟩ := slots'
    have ea := rt_tuple_inj_l pa vp
    have eb := rt_tuple_inj_l qb vq
    subst a b
    have jα := (run.1.2.2 j).mpr ⟨r',jr⟩
    exact ⟨inside (KP.successor_isOrdinal K (run.1.1.mem jα) valid'.1)
      ((valid'.1 i).mpr (.inl ij)) valid.1,
      (cl_stage_prefix_native_iff_l).mp (pre i r p ((cut.2 i r).mpr ⟨ij,ir⟩) v u w slot)⟩
  · intro i hi
    obtain_dep ⟨s,is⟩ := (dd i).mp hi
    obtain_dep ⟨r,_,v,u,w,_,_,slots,valid,_⟩ := pick is
    obtain_dep ⟨_,_,tag,_,_⟩ := slots
    exact_pack ⟨i,s,v,is,tag,valid.1.predecessor_mem⟩

section Reading
variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l K₀

/-- 把递归值的第一坐标解成原前段列。所有旧合法性和逐项保留都来自实际限制。 -/
theorem cl_tape_frames_l {ω Ω z E S F α : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z₀ ω Ω z p))
    (run : M.IsRecursiveSequence I₀ (Cl_tape_next_d K₀ ω Ω z E S) F α) :
    ∃ D, Cl_stage_frame_chain_d CM ω Ω z α E α D ∧
      ∀ i r s (v : Fin 7 → M.Domain) (u : Fin 4 → M.Domain) (w : Fin 6 → M.Domain),
        Rd_entry_d i r F → Cl_tape_slots_d r s v u w → Rd_entry_d i s D := by
  obtain_dep ⟨D,f,write⟩ := cl_tape_frames_native_l K₀ run
  refine ⟨D,⟨f.index,f.frames,?_,f.grows,f.cover⟩,write⟩
  intro i r ir
  obtain_dep ⟨v,tag,sub,h⟩ := f.rows i r ir
  refine ⟨v,tag,sub,⟨⟨h.models,h.arrows,h.parameters,h.diagram,?_,h.common,h.carrier,h.move,h.fix,h.parameter⟩,
    h.linear,h.heights,h.common_keys,h.diagonal,h.small,h.strict⟩⟩
  intro t ht
  obtain_dep ⟨δ,a,F,N,J,X,rows,tk,ta,charts⟩ := h.stage t ht
  exact_pack ⟨δ,a,F,N,J,X,(cl_countable_rows_iff_l CM wf hw roots).mp rows,tk,ta,charts⟩

end Reading

end YesMetaZFC.SetTheory.Pmax
