import YesMetaZFC.SetTheory.Collapse.RelationEvaluationExistence

/-! # 用幂集截面枚举界住集合良基关系的秩

按固定旧枚举逐次移去一个极小元。若移除过程耗尽整个序数预算，
把移除次序与幂集截面在同一个下标对角化，得到矛盾。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Wre_live_d / wre_live_m (C F i x) in M :=
  ⟪x ∈ C ∧ ∀ j ∈ i, ¬ rd_entry0_sat_l(j,x,F)⟫

private set_predicate Wre_min_d / wre_min_m (C R F i x) in M :=
  ⟪Wre_live_d(C,F,i,x) ∧ ∀ y ∈ C, rd_entry0_sat_l(y,x,R) → ¬ Wre_live_d(C,F,i,y)⟫

variable (ext : Extensional M) in
private set_predicate Wre_next_d / wre_next_m (C R μ L d F i x) in M using ext :=
  ⟪(∃ k ∈ μ, rd_entry0_sat_l(k,x,L) ∧ Wre_min_d(C,R,F,i,x) ∧
      ∀ j ∈ k, ∀ y, rd_entry0_sat_l(j,y,L) → ¬ Wre_min_d(C,R,F,i,y)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(x,d) ∧ ∀ y ∈ C, ¬ Wre_live_d(C,F,i,y))⟫

/-- 关系表 `K` 的各截面覆盖实际子集。任一预算下标若都取到新元素，
    对角子集便与其自身的编号截面矛盾。因而整张移除图给出下降秩。 -/
theorem wf_enum_rank_l (ext : Extensional M) (memwf : _root_.WellFounded M.mem)
    (pair : ∀ a b, ∃ c, Pair_d M c a b) (sep : Sep_schema_d M)
    (union : ∀ F : M.Domain, ∃ G, ∀ p, M.mem p G ↔ ∃ H, M.mem H F ∧ M.mem p H)
    (insert : ∀ F p : M.Domain, ∃ H, ∀ q, M.mem q H ↔ M.mem q F ∨ q = p)
    {C R A ν D P H μ L K d : M.Domain} (well : Wf_rel_d C R)
    (nu : M.IsOrdinal ν) (mu : M.IsOrdinal μ)
    (enum : Fn0_d μ C L) (onto : ∀ x, M.mem x C → ∃ i, M.mem i μ ∧ Rd_entry_d i x L)
    (dom : ∀ x, M.mem x A ↔ M.mem x C ∨ x = d) (out : ¬ M.mem d C)
    (rel : ∀ i j, Rd_entry_d i j D ↔ M.mem i ν ∧ M.mem j ν ∧ M.mem i j)
    (prod : M.IsCartesianProduct (kpair_interpretation_l M ext pair) P ν A) (power : M.IsPowerSetOf H P)
    (sl : ∀ Y, M.MemberSubset Y C → ∃ i, M.mem i ν ∧ ∀ x, M.mem x C → (Rd_entry_d i x K ↔ M.mem x Y)) :
    ∃ F, Fn0_d ν A F ∧ (∀ x, M.mem x C → ∃ i, M.mem i ν ∧ Rd_entry_d i x F) ∧
      (∀ i j x, M.mem x C → Rd_entry_d i x F → Rd_entry_d j x F → i = j) ∧
      ∀ i j x y, M.mem x C → M.mem y C → Rd_entry_d i x F → Rd_entry_d j y F →
        Rd_entry_d x y R → M.mem i j := by
  classical
  have least (p : M.Domain → Prop) (k : M.Domain) (h : p k) :
      ∃ j, p j ∧ ∀ v, M.mem v j → ¬ p v := by
    induction k using memwf.induction with
    | h k ih =>
      by_cases q : ∃ v, M.mem v k ∧ p v
      · obtain_dep ⟨v,vk,hv⟩ := q
        exact ih v vk hv
      · exact ⟨k,h,fun v vk hv => q ⟨v,vk,hv⟩⟩
  let I := kpair_interpretation_l M ext pair
  let ρ : Env M 5 := ⟨fun j => [C,R,μ,L,d].get j,fun _ => d⟩
  let φ : BinarySchema 6 := {
    code := closedₛ wre_next_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest }
  have sat F i x : φ.denote (ρ.push F) i x ↔ Wre_next_d C R μ L d F i x :=
    readₛ wre_next_sat_l ext (((ρ.push F).push i).push x) ..
  have live (F i : M.Domain) : ∃ Y, ∀ x, M.mem x Y ↔ Wre_live_d C F i x := by
    let η : Env M 3 := ⟨fun j => [C,F,i].get j,fun _ => d⟩
    let ψ : UnarySchema 3 := {code := closedₛ wre_live_m (.bound 1) (.bound 2) (.bound 3) .newest}
    have rd x : ψ.denote η x ↔ Wre_live_d C F i x := readₛ wre_live_sat_l ext (η.push x) ..
    obtain_dep ⟨Y,hY⟩ := sep ψ η C
    exact ⟨Y,fun x => ((hY x).trans (and_congr_right fun _ => rd x)).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩
  have total F i : ∃ x, M.mem x A ∧ φ.denote (ρ.push F) i x := by
    by_cases h : ∃ x, Wre_live_d C F i x
    · obtain_dep ⟨Y,hY⟩ := live F i
      obtain_dep ⟨x,hx,m⟩ := well Y (fun x hx => ((hY x).mp hx).1)
        (h.imp fun x hx => (hY x).mpr hx)
      have mn : Wre_min_d C R F i x := ⟨(hY x).mp hx,fun y _ hy yl => m y ((hY y).mpr yl) hy⟩
      let good k := M.mem k μ ∧ ∃ y, Rd_entry_d k y L ∧ Wre_min_d C R F i y
      obtain_dep ⟨k,hk,kx⟩ := onto x mn.1.1
      obtain_dep ⟨k,⟨hk,y,ky,hm⟩,min⟩ := least good k ⟨hk,x,kx,mn⟩
      exact ⟨y,(dom y).mpr (.inl hm.1.1),(sat F i y).mpr (.inl ⟨k,hk,ky,hm,
        fun j jk z jz h => min j jk ⟨mu.transitive k hk j jk,z,jz,h⟩⟩)⟩
    · exact ⟨d,(dom d).mpr (.inr rfl),(sat F i d).mpr (.inr ⟨rfl,fun x _ hx => h ⟨x,hx⟩⟩)⟩
  have unique i F G x y (hi : M.mem i ν)
      (eq : ∀ j z, M.mem j ν → Rd_entry_d j i D → (Rd_entry_d j z F ↔ Rd_entry_d j z G))
      (hx : φ.denote (ρ.push F) i x) (hy : φ.denote (ρ.push G) i y) : x = y := by
    have move z : Wre_live_d C F i z ↔ Wre_live_d C G i z :=
      and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun h =>
        not_congr (eq j z (nu.transitive i hi j h) ((rel j i).mpr ⟨nu.transitive i hi j h,hi,h⟩))
    have min z : Wre_min_d C R F i z ↔ Wre_min_d C R G i z :=
      and_congr (move z) (forall_congr' fun a => imp_congr_right fun _ => imp_congr_right fun _ => not_congr (move a))
    rcases (sat F i x).mp hx with ⟨k,hk,kx,xm,kl⟩ | ⟨rfl,hd⟩
    · rcases (sat G i y).mp hy with ⟨j,hj,jy,ym,jl⟩ | ⟨rfl,hd⟩
      · rcases mu.wellOrder.linear.compare k hk j hj with e | kj | jk
        · exact enum.2.2 k hk x xm.1.1 y ym.1.1 kx ((ext.eq_of_same_members _ _ e).symm ▸ jy)
        · exact (jl k kj x kx ((min x).mp xm)).elim
        · exact (kl j jk y jy ((min y).mpr ym)).elim
      · exact (hd x xm.1.1 ((move x).mp xm.1)).elim
    · rcases (sat G i y).mp hy with ⟨j,hj,jy,ym,jl⟩ | ⟨rfl,_⟩
      · exact (hd y ym.1.1 ((move y).mpr ym.1)).elim
      · rfl
  have wfD : Wf_rel_d ν D := by
    rintro X _ ⟨i,hi⟩
    obtain_dep ⟨j,hj,hm⟩ := least (fun j => M.mem j X) i hi
    exact ⟨j,hj,fun k hk h => hm k ((rel k j).mp h).2.2 hk⟩
  obtain_dep ⟨F,fn,law⟩ := wf_bounded_recursion_ops_l I
    (fun i G _ _ _ => total G i) (fun i F G x y h _ _ => unique i F G x y h)
    ext sep union insert prod power wfD
  have step {i x} (e : Rd_entry_d i x F) := (sat F i x).mp (law i x e)
  have same {i j x} (hx : M.mem x C) (ei : Rd_entry_d i x F) (ej : Rd_entry_d j x F) : i = j := by
    have first {i j} (ei : Rd_entry_d i x F) (ej : Rd_entry_d j x F) (ij : M.mem i j) : False := by
      rcases step ej with ⟨_,_,_,h,_⟩ | ⟨e,_⟩
      · exact h.1.2 i ij ei
      · exact out (e ▸ hx)
    rcases nu.wellOrder.linear.compare i (fn.input_mem_of_pairMember ei) j (fn.input_mem_of_pairMember ej) with h | h | h
    · exact ext.eq_of_same_members _ _ h
    · exact (first ei ej h).elim
    · exact (first ej ei h).elim
  have all x (hx : M.mem x C) : ∃ i, M.mem i ν ∧ Rd_entry_d i x F := by
    apply Classical.byContradiction
    intro no
    have inC {i y} (e : Rd_entry_d i y F) : M.mem y C := by
      rcases step e with ⟨_,_,_,m,_⟩ | ⟨_,bad⟩
      · exact m.1.1
      · exact (bad x hx ⟨hx,fun j ji je => no ⟨j,nu.transitive i (fn.input_mem_of_pairMember e) j ji,je⟩⟩).elim
    let η : Env M 3 := ⟨fun j => [ν,F,K].get j,fun _ => d⟩
    let ψ : UnarySchema 3 := {
      code := closedₛ Formula.existsMem (.bound 1)
        (.conj (rd_entry0_m .newest (.bound 1) (.bound 3)) (.neg (rd_entry0_m .newest (.bound 1) (.bound 4)))) }
    have rd y : ψ.denote η y ↔ ∃ i, M.mem i ν ∧ Rd_entry_d i y F ∧ ¬ Rd_entry_d i y K := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        Formula.satisfies_neg_iff,rd_entry0_sat_l ext]
      rfl
    obtain_dep ⟨Y,hY⟩ := sep ψ η C
    obtain_dep ⟨i,hi,read⟩ := sl Y (fun y hy => ((hY y).mp hy).1)
    obtain_dep ⟨y,_,e⟩ := fn.2.2 i hi
    have eq := read y (inC e)
    by_cases k : Rd_entry_d i y K
    · obtain_dep ⟨j,_,ej,nj⟩ := (rd y).mp ((hY y).mp (eq.mp k)).2
      exact nj (same (inC e) e ej ▸ k)
    · exact k (eq.mpr ((hY y).mpr ⟨inC e,(rd y).mpr ⟨i,hi,e,k⟩⟩))
  refine ⟨F,⟨?_,fn.2.2,fun i _ x _ y _ ex ey => fn.1.2 i x y ex ey⟩,all,fun _ _ _ => same,?_⟩
  · intro p hp
    obtain_dep ⟨i,x,c⟩ := fn.1.1 p hp
    have e : M.PairMember I i x F := ⟨p,c,hp⟩
    exact ⟨i,fn.input_mem_of_pairMember e,x,fn.output_mem_of_pairMember e,c⟩
  · intro i j x y hx hy ex ey xy
    rcases step ey with ⟨_,_,_,m,_⟩ | ⟨e,_⟩
    · apply Classical.byContradiction
      intro n
      apply m.2 x hx xy
      exact ⟨hx,fun k kj kx => n (same hx kx ex ▸ kj)⟩
    · exact (out (e ▸ hy)).elim

end YesMetaZFC.SetTheory
