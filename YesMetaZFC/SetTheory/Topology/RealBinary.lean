import YesMetaZFC.SetTheory.Combinatorics.FiniteError

/-! # 有限二进小数的首差位次序 -/

namespace YesMetaZFC.SetTheory.Topology

open Definitional.Project Combinatorics

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 两个自然数共用一个严格截断界。 -/
theorem rd_nat_bound_l (K : M.Models KP) {ω a b : M.Domain}
    (hω : M.IsOmega ω) (aw : M.mem a ω) (bw : M.mem b ω) :
    ∃ m, M.mem m ω ∧ ∀ n, M.mem n ω → M.mem m n → M.mem a n ∧ M.mem b n := by
  let o := hω.isOrdinal K
  rcases o.compare_eq_l K.1 aw bw with rfl | lt | gt
  · exact ⟨a,aw,fun _ _ h => ⟨h,h⟩⟩
  · exact ⟨b,bw,fun n nw bn => ⟨(o.mem nw).transitive b bn a lt,bn⟩⟩
  · exact ⟨a,aw,fun n nw an => ⟨an,(o.mem nw).transitive a an b gt⟩⟩

/-- 位 i 记作 2^(-i-1)，每个小数只记录等于一的有限位。 -/
set_predicate Rd_frac_lt_d / rd_frac_lt_m (A B) in M :=
  ⟪∃ i ∈ B, i ∉ A ∧ ∀ j ∈ i, (j ∈ A ↔ j ∈ B)⟫

private set_predicate Rd_diff_bit_d / rd_diff_bit_m (A B i) in M :=
  ⟪(i ∈ A ∧ i ∉ B) ∨ (i ∈ B ∧ i ∉ A)⟫

theorem rd_frac_cmp_l (h : M.Models ZF) {ω A B : M.Domain}
    (o : M.IsOrdinal ω) (aw : M.MemberSubset A ω) (bw : M.MemberSubset B ω) :
    A = B ∨ Rd_frac_lt_d A B ∨ Rd_frac_lt_d B A := by
  classical
  by_cases ab : A = B
  · exact .inl ab
  have d : ∃ i, M.mem i ω ∧ Rd_diff_bit_d A B i := by
    apply Classical.byContradiction
    intro none
    apply ab
    apply h.1.eq_of_same_members
    intro i
    exact ⟨fun ia => Classical.byContradiction fun ib => none ⟨i,aw i ia,.inl ⟨ia,ib⟩⟩,
      fun ib => Classical.byContradiction fun ia => none ⟨i,bw i ib,.inr ⟨ib,ia⟩⟩⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_diff_bit_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => A,fun _ => A⟩ : Env M 1).push B
  have sat i : φ.denote η i ↔ Rd_diff_bit_d A B i := readₛ rd_diff_bit_sat_l ..
  obtain ⟨D,hD⟩ := ZF.separation_exists_d h φ η ω
  have row i := (hD i).trans (and_congr_right fun _ => sat i)
  obtain ⟨i,hi,least⟩ := o.wellOrder.least D (fun i hi => ((row i).mp hi).1)
    (d.imp fun i hi => (row i).mpr hi)
  obtain ⟨iw,diff⟩ := (row i).mp hi
  have before j (ji : M.mem j i) (hj : Rd_diff_bit_d A B j) : False := by
    let K := ZF.modelsKP h
    rcases least j ((row j).mpr ⟨o.transitive i iw j ji,hj⟩) with e | ij
    · exact KP.mem_irrefl_d K i ((h.1.eq_of_same_members i j e).symm ▸ ji)
    · exact KP.mem_irrefl_d K i ((o.mem iw).transitive j ji i ij)
  have agree j (ji : M.mem j i) : M.mem j A ↔ M.mem j B :=
    ⟨fun ja => Classical.byContradiction fun jb => before j ji (.inl ⟨ja,jb⟩),
      fun jb => Classical.byContradiction fun ja => before j ji (.inr ⟨jb,ja⟩)⟩
  exact .inr (diff.elim (fun a => .inr ⟨i,a.1,a.2,fun j ji => (agree j ji).symm⟩)
    (fun b => .inl ⟨i,b.1,b.2,agree⟩))

theorem rd_frac_trans_l {ω A B C : M.Domain}
    (ext : Extensional M) (o : M.IsOrdinal ω) (bw : M.MemberSubset B ω) (cw : M.MemberSubset C ω)
    (ab : Rd_frac_lt_d A B) (bc : Rd_frac_lt_d B C) : Rd_frac_lt_d A C := by
  obtain ⟨i,ib,ia,a⟩ := ab
  obtain ⟨j,jc,jb,b⟩ := bc
  have iw := bw i ib
  have jw := cw j jc
  rcases o.wellOrder.linear.compare i iw j jw with eq | ij | ji
  · exact (jb ((ext.eq_of_same_members i j eq) ▸ ib)).elim
  · exact ⟨i,(b i ij).mp ib,ia,fun k ki => (a k ki).trans (b k ((o.mem jw).transitive i ij k ki))⟩
  · exact ⟨j,jc,fun ja => jb ((a j ji).mp ja),fun k kj => (a k ((o.mem iw).transitive j ji k kj)).trans (b k kj)⟩

/-- 添一个更晚的一位，严格提高小数值并保持指定前缀。 -/
theorem rd_frac_extend_l (h : M.Models ZF) {ω A t : M.Domain}
    (hω : M.IsOmega ω) (aw : M.MemberSubset A ω) (fin : Finite_d I ω A) (tw : M.mem t ω) :
    ∃ B, M.MemberSubset B ω ∧ Finite_d I ω B ∧ Rd_frac_lt_d A B ∧
      ∀ i, M.mem i t ∨ i = t → (M.mem i A ↔ M.mem i B) := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨b,bw,cut⟩ := (fe_fin_iff_bound_l I h hω aw).mp fin
  obtain ⟨m,mw,past⟩ := rd_nat_bound_l K hω bw tw
  obtain ⟨n,mn,nw⟩ := hω.1.2 m mw
  obtain ⟨bn,tn⟩ := past n nw mn.predecessor_mem
  obtain ⟨B,r⟩ := KP.exists_insert K A n
  have before i (in' : M.mem i n) : M.mem i A ↔ M.mem i B :=
    ⟨fun ia => (r i).mpr (.inl ia),fun ib => ((r i).mp ib).elim id
      (fun eq => (KP.mem_irrefl_d K n (eq ▸ in')).elim)⟩
  exact ⟨B,fun i ib => ((r i).mp ib).elim (aw i) (fun eq => eq.symm ▸ nw),ZF.finite_insert_l I h hω fin r,
    ⟨n,(r n).mpr (.inr rfl),fun na => KP.mem_irrefl_d K n ((o.mem nw).transitive b bn n (cut n na)),before⟩,
    fun i it => before i (it.elim ((o.mem nw).transitive t tn i) (fun e => e.symm ▸ tn))⟩

end YesMetaZFC.SetTheory.Topology
