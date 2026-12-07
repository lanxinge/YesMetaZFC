import YesMetaZFC.SetTheory.Stationary.FullPartition
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.KP.Natural

/-! # 含全部内部自然数的平稳点

在原有限元闭包函数之外加入零与后继运算。闭于两个函数的点包含整个内部 ω，
所以要求包含 ω 的全部成员仍保留原平稳性。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private theorem fs_fine_of_closed_l (z : M.Models ZF) {ω X S A D T : M.Domain}
    (hw : M.IsOmega ω) (stat : Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S A)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) D S X)
    (all : ∀ a, M.mem a A → Fs_closed_d (kp_pair_l (ZF.modelsKP z)) ω D a → M.MemberSubset T a) :
    ∃ B, Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S B ∧
      ∀ a, M.mem a B ↔ M.mem a A ∧ M.MemberSubset T a := by
  let I := kp_pair_l (ZF.modelsKP z)
  let ψ : UnarySchema 1 := { code := closedₛ Formula.subset (.bound 1) .newest }
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d z ψ ⟨fun _ => T,fun _ => X⟩ A
  have law a : M.mem a B ↔ M.mem a A ∧ M.MemberSubset T a :=
    (sep a).trans (and_congr_right fun _ => readₛ Formula.satisfies_subset_iff ..)
  have joint F (hF : M.IsSetFunctionFromTo I F S X) : ∃ a, M.mem a B ∧ Fs_closed_d I ω F a := by
    obtain_dep ⟨a,ha,cF,cD⟩ := fs_joint_closed_l I z hw stat hF fn
    exact ⟨a,(law a).mpr ⟨ha,all a ha cD⟩,cF⟩
  exact ⟨B,⟨stat.1,fun a ha => stat.2.1 a ((law a).mp ha).1,
    (joint D fn).imp (fun _ h => h.1),joint⟩,law⟩

private set_predicate Fs_nat_step_d / fs_nat_step_m (ω o s y) in M :=
  ⟪(∃ n ∈ ω, rd_entry0_sat_l(o, n, s) ∧ KP.succ0_sat_l(y, n)) ∨
    (¬ (∃ n ∈ ω, rd_entry0_sat_l(o, n, s))) ∧ Formula.satisfies_extensionalEq_iff_eq(y, o)⟫

/-- 在含 ω 的支撑上要求点包含整个内部 ω，仍是原点集的平稳部分。 -/
theorem fs_omega_fine_l (z : M.Models ZF) {ω X S A : M.Domain} (hw : M.IsOmega ω)
    (stat : Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S A) (wX : M.MemberSubset ω X) :
    ∃ T, Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S T ∧
      ∀ a, M.mem a T ↔ M.mem a A ∧ M.MemberSubset ω a := by
  classical
  let K := ZF.modelsKP z
  let I := kp_pair_l K
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨i,oi,iw⟩ := hw.1.2 o ow
  let ρ : Env M 2 := ⟨fun i => [ω,o].get i,fun _ => ω⟩
  let φ : BinarySchema 2 := { code := closedₛ fs_nat_step_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have read s y : φ.denote ρ s y ↔
      (∃ n, M.mem n ω ∧ Rd_entry_d o n s ∧ M.SuccessorOf y n) ∨
      (¬ ∃ n, M.mem n ω ∧ Rd_entry_d o n s) ∧ y = o := readₛ fs_nat_step_sat_l z.1 ..
  obtain_dep ⟨D,fn,step⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := S) (target := X) (by
    intro s _
    by_cases h : ∃ n, M.mem n ω ∧ Rd_entry_d o n s
    · obtain_dep ⟨n,hn,edge⟩ := h
      obtain_dep ⟨y,ny,_⟩ := hw.1.2 n hn
      exact ⟨y,(read s y).mpr (Or.inl ⟨n,hn,edge,ny⟩)⟩
    · exact ⟨o,(read s o).mpr (Or.inr ⟨h,rfl⟩)⟩) (by
      intro s hs y y' h h'
      rcases (read s y).mp h with ⟨n,hn,edge,ny⟩ | ⟨no,rfl⟩ <;>
        rcases (read s y').mp h' with ⟨n',hn',edge',ny'⟩ | ⟨no',rfl⟩
      · obtain_dep ⟨m,_,fs⟩ := (stat.1 s).mp hs
        obtain rfl := fs.1.2 o n n' edge edge'
        exact z.1.eq_of_same_members y y' (fun x => (ny x).trans (ny' x).symm)
      · exact (no' ⟨n,hn,edge⟩).elim
      · exact (no ⟨n',hn',edge'⟩).elim
      · rfl) (by
        intro s y _ hy
        rcases (read s y).mp hy with ⟨n,hn,_,ny⟩ | ⟨_,eq⟩
        · obtain_dep ⟨v,nv,hw⟩ := hw.1.2 n hn
          have eq := z.1.eq_of_same_members y v (fun x => (ny x).trans (nv x).symm)
          exact eq.symm ▸ wX v hw
        · exact eq.symm ▸ wX o ow)
  have all {a} (sub : M.MemberSubset a X) (closed : Fs_closed_d I ω D a) : M.MemberSubset ω a := by
    have f0 (Y : M.Domain) : M.IsSetFunctionFromTo I o o Y :=
      ⟨(Structure.IsSequenceOfLength.empty I empty).2.1,
        (Structure.IsSequenceOfLength.empty I empty).2.2,fun n hn => (empty n hn).elim⟩
    have has0 := closed o o o ow (f0 a) ((step o o).mpr ⟨(stat.1 o).mpr ⟨o,ow,f0 X⟩,
      (read o o).mpr (Or.inr ⟨fun ⟨_,_,_,_,h⟩ => empty _ h,rfl⟩)⟩)
    obtain_dep ⟨W,cut⟩ := KP.intersection_exists_d K ω a
    refine fun n hn => ((cut n).mp (hw.2 W ⟨⟨o,empty,(cut o).mpr ⟨ow,has0⟩⟩,?_⟩ n hn)).2
    intro n hn
    have nw := ((cut n).mp hn).1
    have na := ((cut n).mp hn).2
    obtain_dep ⟨p,np,pw⟩ := hw.1.2 n nw
    obtain_dep ⟨s,fs,edge⟩ := ZF.exists_constantFunction z I (source := i) na
    have fx : M.IsSetFunctionFromTo I s i X := ⟨fs.1,fs.2.1,
      fun k hk => (fs.2.2 k hk).imp fun v hv => ⟨sub v hv.1,hv.2⟩⟩
    have os : Rd_entry_d o n s := (edge o n).mpr ⟨(oi o).mpr (Or.inr fun _ => Iff.rfl),rfl⟩
    have ps := (step s p).mpr ⟨(stat.1 s).mpr ⟨i,iw,fx⟩,(read s p).mpr (Or.inl ⟨n,nw,os,np⟩)⟩
    exact ⟨p,np,(cut p).mpr ⟨pw,closed i s p iw fs ps⟩⟩
  exact fs_fine_of_closed_l z hw stat fn (fun a ha => all (stat.2.1 a ha))

private set_predicate Fs_enum_step_d / fs_enum_step_m (o f s y) in M :=
  ⟪(∃ n, rd_entry0_sat_l(o, n, s) ∧ rd_entry0_sat_l(y, n, f)) ∨
    (¬ (∃ x n, rd_entry0_sat_l(o, n, s) ∧ rd_entry0_sat_l(x, n, f))) ∧
      Formula.satisfies_extensionalEq_iff_eq(y, o)⟫

/-- 点一旦含全部内部自然数，就能由一元闭包函数读出任意指定的可数子集。 -/
theorem fs_countable_fine_l (z : M.Models ZF) {ω X S A T : M.Domain} (hw : M.IsOmega ω)
    (stat : Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S A)
    (wX : M.MemberSubset ω X) (tX : M.MemberSubset T X)
    (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) T ω) :
    ∃ B, Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S B ∧
      ∀ a, M.mem a B ↔ M.mem a A ∧ M.MemberSubset ω a ∧ M.MemberSubset T a := by
  classical
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨A',stat',fine⟩ := fs_omega_fine_l z hw stat wX
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨i,oi,iw⟩ := hw.1.2 o ow
  obtain_dep ⟨f,inj⟩ := size
  let ρ : Env M 2 := ⟨Fin.cases o (fun _ => f),fun _ => o⟩
  let φ : BinarySchema 2 := {code := closedₛ fs_enum_step_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have read s y : φ.denote ρ s y ↔ (∃ n, Rd_entry_d o n s ∧ Rd_entry_d y n f) ∨
      (¬ ∃ x n, Rd_entry_d o n s ∧ Rd_entry_d x n f) ∧ y = o := readₛ fs_enum_step_sat_l z.1 ..
  obtain_dep ⟨D,fn,step⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := S) (target := X) (by
    intro s _
    by_cases h : ∃ x n, Rd_entry_d o n s ∧ Rd_entry_d x n f
    · obtain_dep ⟨x,n,on,xn⟩ := h
      exact ⟨x,(read s x).mpr (.inl ⟨n,on,xn⟩)⟩
    · exact ⟨o,(read s o).mpr (.inr ⟨h,rfl⟩)⟩) (by
      intro s hs a b ha hb
      rcases (read s a).mp ha with ⟨n,on,an⟩ | ⟨h,rfl⟩ <;>
        rcases (read s b).mp hb with ⟨m,om,bm⟩ | ⟨h',rfl⟩
      · obtain_dep ⟨_,_,sf⟩ := (stat.1 s).mp hs
        exact inj.2 a b n an (sf.1.2 o n m on om ▸ bm)
      · exact (h' ⟨a,n,on,an⟩).elim
      · exact (h ⟨b,m,om,bm⟩).elim
      · rfl) (by
        intro s y _ hy
        exact ((read s y).mp hy).elim (fun ⟨_,_,edge⟩ => tX y (inj.1.input_mem_of_pairMember edge))
          (fun ⟨_,eq⟩ => eq.symm ▸ wX o ow))
  obtain_dep ⟨B,hB,law⟩ := fs_fine_of_closed_l z hw stat' fn (by
    intro a ha closed x hx
    obtain_dep ⟨n,nw,xn⟩ := inj.1.2.2 x hx
    obtain_dep ⟨s,fs,graph⟩ := ZF.exists_constantFunction z I (source := i) (((fine a).mp ha).2 n nw)
    have fx : M.IsSetFunctionFromTo I s i X := ⟨fs.1,fs.2.1,fun k hk =>
      (fs.2.2 k hk).imp fun v hv => ⟨stat'.2.1 a ha v hv.1,hv.2⟩⟩
    have on := (graph o n).mpr ⟨oi.predecessor_mem,rfl⟩
    exact closed i s x iw fs ((step s x).mpr ⟨(stat.1 s).mpr ⟨i,iw,fx⟩,
      (read s x).mpr (.inl ⟨n,on,xn⟩)⟩))
  exact ⟨B,hB,fun a => (law a).trans ((and_congr (fine a) Iff.rfl).trans and_assoc)⟩

end YesMetaZFC.SetTheory.Stationary
