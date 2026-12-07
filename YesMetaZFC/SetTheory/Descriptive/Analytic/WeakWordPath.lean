import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 弱模型中有限词下降列的实际并图 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 同一个函数图的两个有类型的限制按定义域包含关系排列。 -/
theorem aw_prefix_mono_l (ext : Extensional M)
    {A B X f s t : M.Domain} (ff : Fn0_d A X f) (fs : Fn0_d B X s)
    {C : M.Domain} (ft : Fn0_d C X t)
    (sf : M.MemberSubset s f) (tf : M.MemberSubset t f) (BC : M.MemberSubset B C) :
    M.MemberSubset s t := by
  intro p ps
  obtain_dep ⟨i,iB,x,_,c⟩ := fs.1 p ps
  obtain_dep ⟨y,_,q,d,qt⟩ := ft.2.1 i (BC i iB)
  have ix : Rd_entry_d i x f := ⟨p,c,sf p ps⟩
  have iy : Rd_entry_d i y f := ⟨q,d,tf q qt⟩
  have eq := ff.2.2 i (ff.bound_l ix).1 x (ff.bound_l ix).2 y (ff.bound_l iy).2 ix iy
  subst y
  exact (kpair_unique_l M ext d c) ▸ qt

private set_predicate Aw_prefix_pair_d / aw_prefix_pair_m (A X p) in M :=
  ⟪∃ i ∈ A, ∃ x ∈ X, kpair0_sat_l(p,i,x)⟫

/-- 从实际函数图分离出给定子定义域上的实际限制。 -/
theorem aw_prefix_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {A B X f : M.Domain} (ff : Fn0_d A X f) (BA : M.MemberSubset B A) :
    ∃ s, Fn0_d B X s ∧ M.MemberSubset s f := by
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => X),fun _ => X⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ aw_prefix_pair_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  obtain_dep ⟨s,hs⟩ := sep φ ρ f
  have read p : M.mem p s ↔ M.mem p f ∧ Aw_prefix_pair_d B X p :=
    (hs p).trans (and_congr_right fun _ => readₛ aw_prefix_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) .newest)
  have sub p hp := ((read p).mp hp).1
  refine ⟨s,⟨fun p hp => ((read p).mp hp).2,?_,?_⟩,sub⟩
  · intro i hi
    obtain_dep ⟨x,hx,p,c,pf⟩ := ff.2.1 i (BA i hi)
    exact ⟨x,hx,p,c,(read p).mpr ⟨pf,i,hi,x,hx,c⟩⟩
  · rintro i hi x hx y hy ⟨p,c,ps⟩ ⟨q,d,qs⟩
    exact ff.2.2 i (BA i hi) x hx y hy ⟨p,c,sub p ps⟩ ⟨q,d,sub q qs⟩

private set_predicate Aw_path_at_d / aw_path_at_m (ω X T H j) in M :=
  ⟪∀ t ∈ T, rd_entry0_sat_l(j,t,H) →
    (∀ n ∈ ω, Fn0_d(n,X,t) → j ⊆ n) ∧
    ∀ i ∈ j, ∀ s ∈ T, rd_entry0_sat_l(i,s,H) → s ⊆ t⟫

/-- 实际逐项延长列在第 j 项的定义域包含 j，并且较早的词包含于该项。 -/
theorem aw_path_length_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω X T H : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (path : Fn0_d ω T H)
    (next : ∀ i j s t, M.SuccessorOf j i → Rd_entry_d i s H → Rd_entry_d j t H → Tb_step_d ω X s t) :
    ∀ j t, Rd_entry_d j t H →
      (∀ n, M.mem n ω → Fn0_d n X t → M.MemberSubset j n) ∧
      ∀ i s, M.mem i j → Rd_entry_d i s H → M.MemberSubset s t := by
  let ρ : Env M 4 := ⟨fun i => [ω,X,T,H].get i,fun _ => ω⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ aw_path_at_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.conj
      (.forallMem _ (.imp (fn0_delta_l ..) (.atom _ _ _)))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom _ _ _)))))) }
  have read j : φ.toUnarySchema.denote ρ j ↔ Aw_path_at_d ω X T H j := readₛ aw_path_at_sat_l ext (ρ.push j) ..
  have all : ∀ j, M.mem j ω → Aw_path_at_d ω X T H j := by
    apply hw.induction (fun j => Aw_path_at_d ω X T H j)
    · obtain_dep ⟨D,hD⟩ := sep φ ρ ω
      exact ⟨D,fun j => (hD j).trans (and_congr_right fun _ => read j)⟩
    · intro z zero t ht zt
      exact ⟨fun _ _ _ p hp => (zero p hp).elim,fun i is iz _ => (zero i is).elim⟩
    · intro i iw ih j ij t ht jt
      obtain_dep ⟨s,sT,is⟩ := path.2.1 i iw
      obtain_dep ⟨n,nw,m,mw,fs,ft,nm,st⟩ := next i j s t ij is jt
      have facts := ih s sT is
      have within := facts.1 n nw fs
      have im : M.mem i m := by
        rcases ord.wellOrder.linear.compare i iw n nw with eq | lt | gt
        · exact (nm i).mpr (.inr eq)
        · exact (nm i).mpr (.inl lt)
        · exact (ord.wellOrder.linear.irrefl n nw (within n gt)).elim
      refine ⟨fun h hw hh p hp => ?_,fun k kji u uT ku => ?_⟩
      · have eq := hh.domain_eq_l ext ft
        subst h
        exact ((ij p).mp hp).elim (fun pI => (nm p).mpr (.inl (within p pI)))
          (fun e => (ext.eq_of_same_members p i e).symm ▸ im)
      · rcases (ij k).mp kji with lt | eq
        · exact fun p hp => st p (facts.2 k lt u uT ku p hp)
        · have e := ext.eq_of_same_members k i eq
          subst k
          exact (path.2.2 i iw s sT u uT is ku) ▸ st
  intro j t jt
  have jT := path.bound_l jt
  obtain_dep ⟨a,b⟩ := all j jT.1 t jT.2 jt
  exact ⟨a,fun i s hi hs => b i hi s (path.bound_l hs).2 hs⟩

private set_predicate Aw_used_d / aw_used_m (ω T H p) in M :=
  ⟪∃ n ∈ ω, ∃ t ∈ T, rd_entry0_sat_l(n,t,H) ∧ p ∈ t⟫

/-- 逐项延长列的全部边在旧乘积上分离成一个实际函数图。
    原列允许从任意内部有限长度开始。 -/
theorem aw_path_union_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω X T H P : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (square : ∀ p, M.mem p P ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x X ∧ KPair_d M p i x)
    (word : ∀ t, M.mem t T → ∃ n, M.mem n ω ∧ Fn0_d n X t)
    (path : Fn0_d ω T H)
    (next : ∀ i j s t, M.SuccessorOf j i → Rd_entry_d i s H → Rd_entry_d j t H → Tb_step_d ω X s t) :
    ∃ f, Fn0_d ω X f ∧ ∀ p, M.mem p f ↔ ∃ n t, Rd_entry_d n t H ∧ M.mem p t := by
  have cols := aw_path_length_l ext sep hw ord path next
  let ρ : Env M 3 := ⟨fun i => [ω,T,H].get i,fun _ => H⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ aw_used_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))) }
  obtain_dep ⟨f,hf⟩ := sep φ ρ P
  have read p : M.mem p f ↔ ∃ n t, Rd_entry_d n t H ∧ M.mem p t := by
    refine (hf p).trans ((and_congr_right fun _ => readₛ aw_used_sat_l ext (ρ.push p) ..).trans ⟨?_,?_⟩)
    · rintro ⟨_,n,_,t,_,nt,pt⟩
      exact ⟨n,t,nt,pt⟩
    · rintro ⟨n,t,nt,pt⟩
      obtain_dep ⟨h,hw,f⟩ := word t (path.bound_l nt).2
      obtain_dep ⟨i,ih,x,xX,c⟩ := f.1 p pt
      exact_pack ⟨(square p).mpr ⟨i,ord.transitive h hw i ih,x,xX,c⟩,n,(path.bound_l nt).1,t,(path.bound_l nt).2,nt,pt⟩
  have edge i x : Rd_entry_d i x f ↔ ∃ n t, Rd_entry_d n t H ∧ Rd_entry_d i x t := by
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨j,t,jt,pt⟩ := (read p).mp hp
      exact_pack ⟨j,t,jt,p,c,pt⟩
    · rintro ⟨j,t,jt,p,c,pt⟩
      exact ⟨p,c,(read p).mpr ⟨j,t,jt,pt⟩⟩
  refine ⟨f,⟨fun p hp => (square p).mp ((hf p).mp hp).1,?_,?_⟩,read⟩
  · intro i iw
    obtain_dep ⟨j,ij,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨t,tT,jt⟩ := path.2.1 j jw
    obtain_dep ⟨m,mw,ft⟩ := word t tT
    obtain_dep ⟨x,xX,ix⟩ := ft.2.1 i ((cols j t jt).1 m mw ft i ij.predecessor_mem)
    exact ⟨x,xX,(edge i x).mpr ⟨j,t,jt,ix⟩⟩
  · intro i _ x _ y _ ix iy
    obtain_dep ⟨j,s,js,is⟩ := (edge i x).mp ix
    obtain_dep ⟨k,t,kt,it⟩ := (edge i y).mp iy
    have sub : M.MemberSubset s t ∨ M.MemberSubset t s := by
      rcases ord.wellOrder.linear.compare j (path.bound_l js).1 k (path.bound_l kt).1 with eq | lt | gt
      · have e := ext.eq_of_same_members j k eq
        subst k
        have h := path.2.2 j (path.bound_l js).1 s (path.bound_l js).2 t (path.bound_l kt).2 js kt
        exact .inl (h ▸ fun _ h => h)
      · exact .inl ((cols k t kt).2 j s lt js)
      · exact .inr ((cols j s js).2 k t gt kt)
    rcases sub with st | ts
    · obtain_dep ⟨n,_,g⟩ := word t (path.bound_l kt).2
      obtain_dep ⟨p,c,hp⟩ := is
      have h : Rd_entry_d i x t := ⟨p,c,st p hp⟩
      exact g.2.2 i (g.bound_l h).1 x (g.bound_l h).2 y (g.bound_l it).2 h it
    · obtain_dep ⟨n,_,g⟩ := word s (path.bound_l js).2
      obtain_dep ⟨p,c,hp⟩ := it
      have h : Rd_entry_d i y s := ⟨p,c,ts p hp⟩
      exact g.2.2 i (g.bound_l is).1 x (g.bound_l is).2 y (g.bound_l h).2 is h

end YesMetaZFC.SetTheory.Descriptive
