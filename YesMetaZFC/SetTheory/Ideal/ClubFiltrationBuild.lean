import YesMetaZFC.SetTheory.Ideal.ClubWindow
import YesMetaZFC.SetTheory.Ideal.ClubFiltration
import YesMetaZFC.SetTheory.InnerModel.Order.HistoryLocal

/-! # Shelah 引理 4.4 的连续小集列 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_predecessors_d / oc_predecessors_m (A) in M :=
  ⟪∀ y ∈ A, ∀ x, Formula.satisfies_isSuccessor_iff(y,x) → x ∈ A⟫

private set_predicate Oc_filtration_set_d / oc_filtration_set_m (κ α A) in M using I :=
  ⟪A ⊆ α ∧ Oc_predecessors_d(A) ∧ ∃ b ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(A,b)⟫

private set_predicate Oc_add_index_d / oc_add_index_m (α e j C D) in M using I :=
  ⟪∀ x, x ∈ D ↔ x ∈ C ∨ (x ∈ α ∧ Formula.satisfies_orderedPairMem_iff(x,j,e))⟫

private set_predicate Oc_filtration_next_d / oc_filtration_next_m (ω α e A₀ F B) in M using I :=
  ⟪∃ i V, Formula.satisfies_isDomain_iff(i,F) ∧
    (∀ x, x ∈ V ↔ ∃ j A, Formula.satisfies_orderedPairMem_iff(j,A,F) ∧ x ∈ A) ∧
    ((Formula.satisfies_isEmpty_iff(i) ∧ Formula.satisfies_extensionalEq_iff_eq(B,A₀)) ∨
      (Formula.satisfies_isLimitOrdinal_iff(i) ∧ Formula.satisfies_extensionalEq_iff_eq(B,V)) ∨
      ∃ j C D, Formula.satisfies_isSuccessor_iff(i,j) ∧ Oc_closure_d(α,V,C) ∧
        Oc_add_index_d(α,e,j,C,D) ∧ Oc_window_hull_d(ω,α,D,B))⟫

private theorem oc_add_index_exists_l (Z : M.Models ZF) {ω κ α e j C μ}
    (hw : M.IsOmega ω) (kc : M.IsCardinal I κ) (wk : M.mem ω κ)
    (ef : M.IsSetInjectionFromTo I e α κ) (sub : M.MemberSubset C α)
    (mκ : M.mem μ κ) (size : M.CardinalLessOrEqual I C μ) :
    ∃ D, Oc_add_index_d I α e j C D ∧ M.MemberSubset D α ∧
      ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I D a := by
  classical
  by_cases hit : ∃ x, M.PairMember I x j e
  · obtain ⟨x,xj⟩ := hit
    obtain ⟨D,dd⟩ := KP.exists_insert (ZF.modelsKP Z) C x
    have eq y : y = x ↔ M.mem y α ∧ M.PairMember I y j e :=
      ⟨fun h => h.symm ▸ ⟨ef.1.input_mem_of_pairMember xj,xj⟩,fun ⟨_,yj⟩ => ef.2 y x j yj xj⟩
    obtain ⟨a,ak,ai,_,ma⟩ := ZF.common_cardinal_l I Z kc.1 wk wk mκ
    obtain ⟨f,ff⟩ := size
    obtain ⟨g,gf⟩ := ma
    exact ⟨D,fun y => (dd y).trans (or_congr_right (eq y)),
      fun y hy => ((dd y).mp hy).elim (sub y) (fun h => ((eq y).mp h).1),
      a,ak,ZF.infinite_insert_l I Z hw ai (ZF.exists_compositionInjection Z I ff gf) dd⟩
  · exact ⟨C,fun y => ⟨Or.inl,fun h => h.resolve_right (fun h => hit ⟨y,h.2⟩)⟩,sub,μ,mκ,size⟩

/-- 从给定小种子出发，在每个后继阶段补闭包和新的编号点，在极限阶段取并。 -/
theorem oc_filtration_create_l (Z : M.Models ZFC) {ω κ α e A₀ μ}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ) (ao : M.IsOrdinal α)
    (ef : M.IsSetInjectionFromTo I e α κ) (aα : M.MemberSubset A₀ α)
    (mκ : M.mem μ κ) (small : M.CardinalLessOrEqual I A₀ μ) :
    ∃ F, Oc_filtration_d I κ α F ∧
      (∀ i A, M.PairMember I i A F → M.MemberSubset A₀ A ∧ Oc_predecessors_d (M := M) A) ∧
      ∀ i j A B, M.SuccessorOf j i → M.PairMember I i A F → M.PairMember I j B F →
        ∀ x, M.mem x α → Oc_acc_d A x → M.mem x B := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ko := reg.isCardinal.1
  obtain ⟨S,sv,seedsub,seedpred,seedk⟩ := oc_window_hull_l I Z hw wk reg ao aα mκ small
  have sα : M.MemberSubset S α := fun x xs => ((sv x).mp xs).1
  obtain ⟨P,pp⟩ := ZF.exists_powerSet h α
  let φ : UnarySchema 2 := {code := closedₛ (oc_filtration_set_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push α
  have sat A : φ.denote ρ A ↔ Oc_filtration_set_d I κ α A := readₛ oc_filtration_set_sat_l I h.1 ..
  obtain ⟨T,tt⟩ := ZF.separation_exists_d h φ ρ P
  have typed A : M.mem A T ↔ Oc_filtration_set_d I κ α A := ⟨fun ha => (sat A).mp ((tt A).mp ha).2,
    fun ha => (tt A).mpr ⟨(pp A).mpr ha.1,(sat A).mpr ha⟩⟩
  let ψ : BinarySchema 4 := {code := closedₛ (oc_filtration_next_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let σ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push α |>.push e |>.push S
  have read F B : ψ.denote σ F B ↔ Oc_filtration_next_d I ω α e S F B :=
    readₛ oc_filtration_next_sat_l I h.1 ..
  have zero_case {i V B} (empty : ∀ x, ¬ M.mem x i)
      (case' : ((∀ x, ¬ M.mem x i) ∧ B = S) ∨ (M.IsLimitOrdinal i ∧ B = V) ∨
        ∃ j C D, M.SuccessorOf i j ∧ Oc_closure_d (M := M) α V C ∧ Oc_add_index_d I α e j C D ∧
          Oc_window_hull_d I ω α D B) : B = S := by
    rcases case' with ⟨_,eq⟩ | ⟨l,_⟩ | ⟨j,_,_,sj,_⟩
    · exact eq
    · exact (l.2.1.elim empty).elim
    · exact (empty j sj.predecessor_mem).elim
  have no_succ {j i} (lim : M.IsLimitOrdinal i) (s : M.SuccessorOf i j) : False :=
    Oc_acc_d.not_successor_l kp lim.1 s
      ⟨lim.2.1.imp fun x hx => ⟨hx,hx⟩,fun x hx => (lim.2.2 x hx).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩
  have exists' F (below : M.IsSequenceInBelow I F κ T) :
      ∃ B, ψ.denote σ F B ∧ M.mem B T ∧ ∀ B', ψ.denote σ F B' → B' = B := by
    obtain ⟨_,i,ik,io,ff⟩ := below
    obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I ff.1 ff.2.1
    obtain ⟨V,vu⟩ := KP.exists_union kp R
    have past x : M.mem x V ↔ ∃ j A, M.PairMember I j A F ∧ M.mem x A :=
      (vu x).trans ⟨fun ⟨A,ar,xa⟩ => ((rr A).mp ar).imp fun j ja => ⟨A,ja,xa⟩,
        fun ⟨j,A,ja,xa⟩ => ⟨A,(rr A).mpr ⟨j,ja⟩,xa⟩⟩
    have decode {B} (hb : ψ.denote σ F B) :
        ((∀ x, ¬ M.mem x i) ∧ B = S) ∨ (M.IsLimitOrdinal i ∧ B = V) ∨
          ∃ j C D, M.SuccessorOf i j ∧ Oc_closure_d (M := M) α V C ∧
            Oc_add_index_d I α e j C D ∧ Oc_window_hull_d I ω α D B := by
      obtain ⟨j,W,jf,wu,c⟩ := (read F B).mp hb
      have e := jf.eq h.1 ff.2.1
      have ev := h.1.eq_of_same_members W V (fun x => (wu x).trans (past x).symm)
      exact e ▸ ev ▸ c
    have va : M.MemberSubset V α := fun x hx => by
      obtain ⟨j,A,ja,xa⟩ := (past x).mp hx
      exact ((typed A).mp (ff.output_mem_of_pairMember ja)).1 x xa
    have vp : Oc_predecessors_d (M := M) V := fun y hy x s => by
      obtain ⟨j,A,ja,ya⟩ := (past y).mp hy
      exact (past x).mpr ⟨j,A,ja,((typed A).mp (ff.output_mem_of_pairMember ja)).2.1 y ya x s⟩
    have rsmall := ZF.ordinal_image_bound_l I h io (ZF.exists_inclusionInjection h I (fun _ => id))
      (show M.IsSetFunctionFromTo I F i R from ⟨ff.1,ff.2.1,fun j ji => (ff.2.2 j ji).imp fun A h =>
        ⟨(rr A).mpr ⟨j,h.2⟩,h.2⟩⟩)
      (fun A ar => ((rr A).mp ar).imp fun j ja => ⟨ff.input_mem_of_pairMember ja,ja⟩)
    have vsmall := ZFC.regular_small_union_l I Z hw wk reg ik rsmall vu (fun A ar =>
      ((rr A).mp ar).elim fun j ja => ((typed A).mp (ff.output_mem_of_pairMember ja)).2.2)
    rcases js_ordinal_cases_l h.1 io with empty | ⟨j,jo,sj⟩ | lim
    · exact ⟨S,(read F S).mpr ⟨i,V,ff.2.1,past,Or.inl ⟨empty,rfl⟩⟩,
        (typed S).mpr ⟨sα,fun y hy x s => seedpred y x hy s,seedk⟩,fun B hb => zero_case empty (decode hb)⟩
    · obtain ⟨a,ak,va'⟩ := vsmall
      obtain ⟨C,cl,closed,b,bk,cs⟩ := oc_small_closure_l I h hw reg.isCardinal wk ao va ak va'
      obtain ⟨D,ad,dα,c,ck,ds⟩ := oc_add_index_exists_l I h hw reg.isCardinal wk ef closed.1 bk cs
      obtain ⟨B,bb,_,bp,bs⟩ := oc_window_hull_l I Z hw wk reg ao dα ck ds
      refine ⟨B,(read F B).mpr ⟨i,V,ff.2.1,past,Or.inr (Or.inr ⟨j,C,D,sj,cl,ad,bb⟩)⟩,
        (typed B).mpr ⟨fun x hx => ((bb x).mp hx).1,(fun y hy x s => bp y x hy s),bs⟩,?_⟩
      intro B' hb
      rcases decode hb with ⟨empty,_⟩ | ⟨lim,_⟩ | ⟨j',C',D',sj',cl',ad',bb'⟩
      · exact (empty j sj.predecessor_mem).elim
      · exact (no_succ lim sj).elim
      · have e := sj.predecessor_eq h.1 (io.mem jo) sj'
        subst j'
        have e := h.1.eq_of_same_members C C' (fun x => (cl x).trans (cl' x).symm)
        subst C'
        have e := h.1.eq_of_same_members D D' (fun x => (ad x).trans (ad' x).symm)
        subst D'
        exact h.1.eq_of_same_members B' B (fun x => (bb' x).trans (bb x).symm)
    · refine ⟨V,(read F V).mpr ⟨i,V,ff.2.1,past,Or.inr (Or.inl ⟨lim,rfl⟩)⟩,
        (typed V).mpr ⟨va,vp,vsmall⟩,?_⟩
      intro B hb
      rcases decode hb with ⟨empty,_⟩ | ⟨_,eq⟩ | ⟨j,_,_,sj,_⟩
      · exact (lim.2.1.elim empty).elim
      · exact eq
      · exact (no_succ lim sj).elim
  obtain ⟨F,run⟩ := ZF.recursiveSequenceIn_exists h I σ ψ ko ko (Or.inl rfl)
    (fun F below => (exists' F below).imp fun B h => ⟨h.1,h.2.2⟩) (fun F B below h => by
      obtain ⟨V,_,vt,eq⟩ := exists' F below
      exact (eq B h).symm ▸ vt)
  let ff := run.1.2
  have stage i A (ia : M.PairMember I i A F) : ∃ V,
      (∀ x, M.mem x V ↔ ∃ j, M.mem j i ∧ ∃ B, M.PairMember I j B F ∧ M.mem x B) ∧
      (((∀ x, ¬ M.mem x i) ∧ A = S) ∨ (M.IsLimitOrdinal i ∧ A = V) ∨
        ∃ j C D, M.SuccessorOf i j ∧ Oc_closure_d (M := M) α V C ∧
          Oc_add_index_d I α e j C D ∧ Oc_window_hull_d I ω α D A) := by
    have ik := ff.input_mem_of_pairMember ia
    obtain ⟨F',res,step⟩ := run.2 i ik A ia
    obtain ⟨j,V,jf,vu,c⟩ := (read F' A).mp step
    have e := jf.eq h.1 (res.isDomainOf ff.2.1 (ko.transitive i ik))
    subst j
    exact ⟨V,fun x => (vu x).trans ⟨fun ⟨j,B,jb,bx⟩ =>
      let js := (res.2 j B).mp jb; ⟨j,js.1,B,js.2,bx⟩,
      fun ⟨j,ji,B,jb,bx⟩ => ⟨j,B,(res.2 j B).mpr ⟨ji,jb⟩,bx⟩⟩,c⟩
  have succRead {i j A} (s : M.SuccessorOf j i) (ja : M.PairMember I j A F) :
      ∃ V C D, (∀ x, M.mem x V ↔ ∃ k, M.mem k j ∧ ∃ B, M.PairMember I k B F ∧ M.mem x B) ∧
        Oc_closure_d (M := M) α V C ∧ Oc_add_index_d I α e i C D ∧ Oc_window_hull_d I ω α D A := by
    obtain ⟨V,vu,c⟩ := stage j A ja
    rcases c with ⟨empty,_⟩ | ⟨lim,_⟩ | ⟨k,C,D,sk,cl,ad,bb⟩
    · exact (empty i s.predecessor_mem).elim
    · exact (no_succ lim s).elim
    · have eq := s.predecessor_eq h.1 (ko.mem (ko.transitive j (ff.input_mem_of_pairMember ja) i s.predecessor_mem)) sk
      exact ⟨V,C,D,vu,cl,eq.symm ▸ ad,bb⟩
  have keep {X D B} (hull : Oc_window_hull_d I ω α D B) (sub : M.MemberSubset X D) (xa : M.MemberSubset X α) :
      M.MemberSubset X B := by
    intro x hx
    obtain ⟨z,_,zw⟩ := hw.1.1
    obtain ⟨j,n,⟨jo,nw,p,pj,xp⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair h I (ao.mem (xa x hx))
      (hw.isOrdinal kp) ⟨z,zw⟩
    exact (hull x).mpr ⟨xa x hx,x,sub x hx,j,jo,⟨n,nw,p,pj,xp⟩,n,nw,p,pj,xp⟩
  have mono i j A B (ij : M.mem i j) (ia : M.PairMember I i A F) (jb : M.PairMember I j B F) :
      M.MemberSubset A B := by
    obtain ⟨V,vu,c⟩ := stage j B jb
    have av : M.MemberSubset A V := fun x hx => (vu x).mpr ⟨i,ij,A,ia,hx⟩
    have aa := ((typed A).mp (ff.output_mem_of_pairMember ia)).1
    rcases c with ⟨empty,_⟩ | ⟨lim,rfl⟩ | ⟨k,C,D,s,cl,ad,bb⟩
    · exact (empty i ij).elim
    · exact av
    · exact keep bb (fun x hx => (ad x).mpr (Or.inl ((cl x).mpr ⟨aa x hx,Or.inl (av x hx)⟩))) aa
  obtain ⟨z,ze,zw⟩ := hw.1.1
  have zk := ko.transitive ω wk z zw
  obtain ⟨S',_,zs⟩ := ff.2.2 z zk
  obtain ⟨_,_,c⟩ := stage z S' zs
  have eq := zero_case ze c
  subst S'
  refine ⟨F,⟨ff.1,ff.2.1,fun i A ia => by
    have h := (typed A).mp (ff.output_mem_of_pairMember ia)
    exact ⟨h.1,h.2.2⟩,mono,?_,?_⟩,?_,?_⟩
  · intro i A lim ia
    obtain ⟨V,vu,c⟩ := stage i A ia
    rcases c with ⟨empty,_⟩ | ⟨_,rfl⟩ | ⟨j,_,_,sj,_⟩
    · exact (lim.2.1.elim empty).elim
    · exact vu
    · exact (no_succ lim sj).elim
  · intro x xα
    obtain ⟨i,ik,xi⟩ := ef.1.2.2 x xα
    obtain ⟨j,sj⟩ := KP.exists_successor kp i
    have ji : M.mem j κ := by
      obtain ⟨b,bk,ib⟩ := reg.isLimitOrdinal.2.2 i ik
      apply ordinal_down_l kp (KP.successor_isOrdinal kp (ko.mem ik) sj) ko
      · exact fun y hy => ((sj y).mp hy).elim (fun yi => (ko.mem bk).transitive i ib y yi)
          (fun e => (h.1.eq_of_same_members y i e).symm ▸ ib)
      · exact bk
    obtain ⟨B,_,jb⟩ := ff.2.2 j ji
    obtain ⟨V,C,D,vu,cl,ad,bb⟩ := succRead sj jb
    exact ⟨j,B,jb,keep bb (fun y hy => hy) (fun y hy =>
      ((ad y).mp hy).elim (fun h => ((cl y).mp h).1) And.left) x ((ad x).mpr (Or.inr ⟨xα,xi⟩))⟩
  · intro i A ia
    have iκ := ff.input_mem_of_pairMember ia
    have inc : M.MemberSubset S A := (ko.compare_eq_l h.1 zk iκ).elim
      (fun eq => fun x hx => ff.1.2 i S A (eq ▸ zs) ia ▸ hx)
      (fun lt => (lt.elim (fun zi => mono z i S A zi zs ia)
        (fun iz => (ze i iz).elim)))
    exact ⟨fun x hx => inc x (seedsub x hx),((typed A).mp (ff.output_mem_of_pairMember ia)).2.1⟩
  · intro i j A B sj ia jb x xα acc
    obtain ⟨V,C,D,vu,cl,ad,bb⟩ := succRead sj jb
    have cv : Oc_acc_d V x := ⟨acc.1.imp (fun k h => ⟨h.1,(vu k).mpr ⟨i,sj.predecessor_mem,A,ia,h.2⟩⟩),
      fun k kx => (acc.2 k kx).imp fun v h => ⟨h.1,h.2.1,(vu v).mpr ⟨i,sj.predecessor_mem,A,ia,h.2.2⟩⟩⟩
    exact keep bb (fun y hy => (ad y).mpr (Or.inl hy)) (fun y hy => ((cl y).mp hy).1)
      x ((cl x).mpr ⟨xα,Or.inr cv⟩)

end YesMetaZFC.SetTheory.Ideal
