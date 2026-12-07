import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveValues

/-! # 严格早期后继的实际滤子和商求值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 逐项读回两端模型、原筛选泛型滤子和整个后继商求值。 -/
set_predicate Cl_archive_step0_d / cl_archive_step0_m (v:12) in M using (Extensional M) :=
  ⟪Co_member0_d(v[0] ,v[1] ,v[2] ) ∧ Co_member0_d(v[3] ,v[4] ,v[5] ) ∧
    Il_pos_generic_d(v[1] ,v[2] ,v[8] ,v[9] ,v[11] ,v[10] ) ∧
    Co_succ_graph0_d(v[1] ,v[2] ,v[4] ,v[8] ,v[10] ,v[7] )⟫

private theorem cl_archive_step0_delta_l {n} (v : Fin 12 → Term n) : (cl_archive_step0_m v).IsDelta0 :=
  .conj (co_member0_delta_l ..) (.conj (co_member0_delta_l ..)
    (.conj (il_pos_generic_delta_l ..) (co_succ_graph0_delta_l ..)))

/-- 数组的两端来自原模型表。根腿、后继腿和滤子分别来自原箭头表与滤子表。 -/
structure Cl_archive_step_d (w : Fin 19 → M.Domain) (i j : M.Domain) (v : Fin 12 → M.Domain) : Prop where
  src : Rd_entry_d i (v 0) (w 3)
  dst : Rd_entry_d j (v 3) (w 3)
  root : It_map0_d (w 4) (w 6) i (v 6)
  arrow : It_map0_d (w 4) i j (v 7)
  height : Rd_entry_d (w 7) (v 8) (v 6)
  ideal : Rd_entry_d (w 8) (v 9) (v 6)
  filter : Rd_entry_d j (v 10) (w 5)
  check : Cl_archive_step0_d v

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 第一步的滤子和后继箭头来自原档案，起点的临界点和理想已精确还原。 -/
noncomputable def Cl_first_step_d {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain) (e ω c X S κ J : M.Domain) : Prop :=
  let N := smdl_structure_l I (R := R) ne
  ∃ j : N.Domain, N.mem j (w 10) ∧ N.SuccessorOf j (w 6) ∧
    ∃ v : Fin 12 → N.Domain, ∃ a : Fin 12 → M.Domain,
      Cl_archive_step_d w (w 6) j v ∧ (∀ l, Rd_entry_d (v l).val (a l) e) ∧
      Il_succ_d I ω c X S κ J (a 10) (a 3) (a 4) (a 5) (a 7)

/-- 原后继证书的每个参数都落在共同坍塌域内。因此相同滤子在解码后仍满足原泛型判据，
    原函数池的求值、满覆盖、商核和成员关系也都随之保持。 -/
theorem Cl_prefix_scope_d.step_read_l {W R B D Y e : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D Y e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (checked : Co_strength_check0_d w)
    (start : (smdl_structure_l I (R := R) ne).mem (w 6) (w 10))
    {X S i j : (smdl_structure_l I (R := R) ne).Domain} (root : Co_member0_d (w 9) X S)
    (hi : (smdl_structure_l I (R := R) ne).mem i (w 10))
    (hj : (smdl_structure_l I (R := R) ne).mem j (w 10))
    (succ : (smdl_structure_l I (R := R) ne).SuccessorOf j i) :
    ∃ v : Fin 12 → (smdl_structure_l I (R := R) ne).Domain, ∃ a : Fin 12 → M.Domain,
      Cl_archive_step_d w i j v ∧ (∀ l, Rd_entry_d (v l).val (a l) e) ∧ Cl_archive_step0_d a := by
  let N := smdl_structure_l I (R := R) ne
  have ja := (checked.2.1 j).mpr (.inl hj)
  obtain_dep ⟨c,_,A,_,T,_,d,_,C,_,V,_,p,_,f,_,k,_,J,_,U,_,ic,cm,jd,dm,rp,af,pk,pJ,jU,
    ⟨q,qA,generic⟩,eval⟩ := checked.1.2.2.2.2.1 j ja i succ.predecessor_mem succ
  have first : Rd_entry_d (w 6) (w 9) (w 3) := checked.2.2.1
  have fp := fn0_function_l kp (cl_archive_arrow_l kp checked.1 first root ic cm rp).1
  obtain_dep ⟨cd,ad,td⟩ := scope.chart i c A T hi ic cm
  obtain_dep ⟨dd,yd,vd⟩ := scope.chart j d C V hj jd dm
  have pd := scope.arrow (w 6) i (w 9) X S c A T p start hi first root ic cm rp
  have fd := scope.arrow i j c A T d C V f hi hj ic cm jd dm af
  have of_member (x : N.Domain) (hx : N.mem x A) : M.mem x.val D :=
    scope.subset i c A T x hi ic cm (cm.2.1 x hx)
  have kd := of_member k (fp.output_mem_of_pairMember pk)
  have id := of_member J (fp.output_mem_of_pairMember pJ)
  have ud := scope.subset i c A T U hi ic cm generic.2.1
  have qd := of_member q qA
  let v : Fin 12 → N.Domain := fun l => [c,A,T,d,C,V,p,f,k,J,U,q].get l
  have h₀ : Cl_archive_step0_d v := ⟨cm,dm,generic,eval⟩
  have own : ∀ l, M.mem (v l).val D :=
    Fin.cases cd (Fin.cases ad (Fin.cases td (Fin.cases dd (Fin.cases yd (Fin.cases vd
      (Fin.cases pd (Fin.cases fd (Fin.cases kd (Fin.cases id (Fin.cases ud
        (Fin.cases qd (fun i => i.elim0))))))))))))
  obtain_dep ⟨a,edge,move⟩ := cl_collapse_values_l Z ne scope.initial scope.iso v own
  let φ := cl_archive_step0_m (fun i => .bound i)
  have sat := (cl_archive_step0_sat_l kp.1 (⟨v,fun _ => v 0⟩ : Env N 12) (fun i => .bound i)).mpr h₀
  have dst := (cl_archive_step0_sat_l Z.1 (⟨a,fun _ => a 0⟩ : Env M 12) (fun i => .bound i)).mp
    ((move φ (cl_archive_step0_m_freeClosed _ (fun _ => rfl)) (cl_archive_step0_delta_l _)).mp sat)
  exact ⟨v,a,⟨ic,jd,rp,af,pk,pJ,jU,h₀⟩,edge,dst⟩

/-- 一旦较早的根腿已经初等，该阶段的原有界证书直接构造实际泛型后继。 -/
theorem Cl_prefix_scope_d.succ_l {ω W R B D Y e c X S κ J P : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D Y e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (hw : M.IsOmega ω)
    (root : Co_row_d Z ω c X S κ J P)
    {v : Fin 12 → (smdl_structure_l I (R := R) ne).Domain} {a : Fin 12 → M.Domain}
    {i j : (smdl_structure_l I (R := R) ne).Domain}
    (step : Cl_archive_step_d w i j v) (edges : ∀ l, Rd_entry_d (v l).val (a l) e)
    (check : Cl_archive_step0_d a)
    (ke : Rd_entry_d (w 7).val κ e) (je : Rd_entry_d (w 8).val J e)
    (leg : Smap_d I ω c (a 0) X (a 1) (a 6)) :
    Il_succ_d I ω (a 0) (a 1) (a 2) (a 8) (a 9) (a 10) (a 3) (a 4) (a 5) (a 7) := by
  obtain_dep ⟨s,t,g,f⟩ := check
  obtain_dep ⟨tr,src⟩ := (co_member0_iff_l K).mp s
  have dst := ((co_member0_iff_l K).mp t).2
  obtain_dep ⟨κ',J',Q,kf,jf,_,row⟩ := root.image_l Z hw tr src leg
  have move {x y v' : (smdl_structure_l I (R := R) ne).Domain} {a b g : M.Domain}
      (x' : Rd_entry_d x.val a e) (y' : Rd_entry_d y.val b e) (z' : Rd_entry_d v'.val g e) :=
    cl_collapse_entry_l Z ne kp.1 scope.initial scope.iso x' y' z'
  have k₀ := (move ke (edges 8) (edges 6)).mp step.height
  have j₀ := (move je (edges 9) (edges 6)).mp step.ideal
  have aκ := leg.1.1.1.2 κ κ' (a 8) kf k₀
  have aJ := leg.1.1.1.2 J J' (a 9) jf j₀
  exact co_succ_graph_read_l Z hw (aκ ▸ aJ ▸ row) dst g f

/-- 根的恒等腿从同一档案读取全内部初等性。第一步因此是原条件上使用原滤子的实际泛型后继。 -/
theorem Cl_prefix_scope_d.first_succ_l {ω W R B D Y e c X S κ J P : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D Y e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (hw : M.IsOmega ω) (cert : Co_strength_check0_d w)
    (start : (smdl_structure_l I (R := R) ne).mem (w 6) (w 10))
    (root : Co_row_d Z ω c X S κ J P)
    {A V j : (smdl_structure_l I (R := R) ne).Domain} (chart : Co_member0_d (w 9) A V)
    (ce : Rd_entry_d (w 9).val c e) (ke : Rd_entry_d (w 7).val κ e) (je : Rd_entry_d (w 8).val J e)
    (hj : (smdl_structure_l I (R := R) ne).mem j (w 10))
    (succ : (smdl_structure_l I (R := R) ne).SuccessorOf j (w 6)) :
    ∃ v : Fin 12 → (smdl_structure_l I (R := R) ne).Domain, ∃ a : Fin 12 → M.Domain,
      Cl_archive_step_d w (w 6) j v ∧ (∀ l, Rd_entry_d (v l).val (a l) e) ∧
        Il_succ_d I ω c X S κ J (a 10) (a 3) (a 4) (a 5) (a 7) := by
  have first : Rd_entry_d (w 6) (w 9) (w 3) := cert.2.2.1
  obtain_dep ⟨d,A',V',de,ae,ve,_,sm,_⟩ := scope.chart_read_l Z kp start first chart
  let f := fn0_function_l K scope.iso.function
  have ec := f.1.2 (w 9).val d c de ce
  obtain_dep ⟨xa,vr⟩ := smdl_unique_l I (ec ▸ sm).1 root.model.1
  subst A' V'
  obtain_dep ⟨v,a,step,edges,check⟩ := scope.step_read_l Z kp cert start chart start hj succ
  have cv := (fn0_function_l kp cert.1.1.2.1).1.2 (w 6) (v 0) (w 9) step.src first
  have vchart : Co_member0_d (w 9) (v 1) (v 2) := cv ▸ step.check.1
  obtain_dep ⟨xv,rv⟩ := kpair_injective_l _ ((co_member0_iff_l kp).mp vchart).2.1.1
    ((co_member0_iff_l kp).mp chart).2.1.1
  have ac := f.1.2 _ (a 0) c (cv ▸ edges 0) ce
  have ax := f.1.2 _ (a 1) X (xv ▸ edges 1) ae
  have ar := f.1.2 _ (a 2) S (rv ▸ edges 2) ve
  obtain_dep ⟨idn,idr⟩ := scope.identity_read_l Z kp hw cert (b := c) start first chart step.root ae (edges 6)
  have ak := ((idr κ (a 8)).mp
    ((cl_collapse_entry_l Z ne kp.1 scope.initial scope.iso ke (edges 8) (edges 6)).mp step.height)).2.symm
  have aj := ((idr J (a 9)).mp
    ((cl_collapse_entry_l Z ne kp.1 scope.initial scope.iso je (edges 9) (edges 6)).mp step.ideal)).2.symm
  have old : Smap_d I ω c (a 0) X (a 1) (a 6) := ac.symm ▸ ax.symm ▸ idn
  have next := scope.succ_l Z kp hw root step edges check ke je old
  exact ⟨v,a,step,edges,ac ▸ ax ▸ ar ▸ ak ▸ aj ▸ next⟩

/-- 共同高度是极限序数，故原档案确有严格早于末端的第一步。 -/
theorem Cl_prefix_scope_d.first_l {ω W R B D Y e c X S κ J P : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D Y e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (hw : M.IsOmega ω) (cert : Co_strength_check0_d w)
    (start : (smdl_structure_l I (R := R) ne).mem (w 6) (w 10))
    (lim : (smdl_structure_l I (R := R) ne).IsLimitOrdinal (w 10))
    (root : Co_row_d Z ω c X S κ J P)
    {A V : (smdl_structure_l I (R := R) ne).Domain} (chart : Co_member0_d (w 9) A V)
    (ce : Rd_entry_d (w 9).val c e) (ke : Rd_entry_d (w 7).val κ e) (je : Rd_entry_d (w 8).val J e) :
    Cl_first_step_d Z ne w e ω c X S κ J := by
  let N := smdl_structure_l I (R := R) ne
  obtain_dep ⟨j,oj,sj⟩ := KP.ordinal_successor_l kp (lim.1.mem start)
  obtain_dep ⟨l,lt,zl⟩ := lim.2.2 (w 6) start
  have hj : N.mem j (w 10) := by
    have ol := lim.1.mem lt
    rcases oj.trichotomy kp.1 ol (KP.difference_exists_d kp) (KP.intersection_exists_d kp j l) with e | jl | lj
    · exact (kp.1.eq_of_same_members j l e).symm ▸ lt
    · exact lim.1.transitive l lt j jl
    · rcases (sj l).mp lj with lz | eq
      · exact (KP.mem_irrefl_d kp l (ol.transitive (w 6) zl l lz)).elim
      · exact (KP.mem_irrefl_d kp (w 6) (kp.1.eq_of_same_members l (w 6) eq ▸ zl)).elim
  exact ⟨j,hj,sj,scope.first_succ_l Z kp hw cert start root chart ce ke je hj sj⟩

end YesMetaZFC.SetTheory.Pmax
