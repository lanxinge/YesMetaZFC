import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingDense
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointTaskIndex

/-! # 在原模型内收集全部 MA 编码任务 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)

/-- 对序数定义域的实际图取最小原像，把可能有重复的值域单射回原定义域。 -/
theorem co_code_range_count_l {κ A G : M.Domain} (ord : M.IsOrdinal κ)
    (ran : M.IsRangeOf (kp_pair_l K) A G) (fn : Fn0_d κ A G) :
    M.CardinalLessOrEqual (kp_pair_l K) A κ := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .conj (rd_entry0_m .newest (.bound 1) (.bound 2))
      (Formula.forallMem .newest (.neg (rd_entry0_m .newest (.bound 2) (.bound 3))))
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..) (.forallMem _ (.neg (rd_entry0_delta_l ..))) }
  let ψ := S1_binary.of_delta0 φ
  let ρ : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have read d i : ψ.schema.denote ρ d i ↔ Rd_entry_d i d G ∧ ∀ j, M.mem j i → ¬ Rd_entry_d j d G := by
    rw [S1_binary.of_delta0_sat_l]
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff,rd_entry0_sat_l K.1]
    rfl
  have total d (dA : M.mem d A) : ∃ i, ψ.schema.denote ρ d i := by
    let χ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
    obtain ⟨C,hC⟩ := KP.separation_exists_d K χ (ρ.push d) κ
    have mem j : M.mem j C ↔ M.mem j κ ∧ Rd_entry_d j d G :=
      (hC j).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ((ρ.push d).push j) .newest (.bound 1) (.bound 2))
    obtain ⟨i,id⟩ := (ran d).mp dA
    obtain ⟨j,jC,least⟩ := ord.wellOrder.least C (fun a ha => ((mem a).mp ha).1)
      ⟨i,(mem i).mpr ⟨(fn.bound_l id).1,id⟩⟩
    refine ⟨j,(read d j).mpr ⟨((mem j).mp jC).2,fun r rj rd => ?_⟩⟩
    rcases least r ((mem r).mpr ⟨(fn.bound_l rd).1,rd⟩) with eq | jr
    · exact KP.mem_irrefl_d K j ((K.1.eq_of_same_members j r eq).symm ▸ rj)
    · exact KP.mem_irrefl_d K r ((ord.mem (fn.bound_l rd).1).transitive j jr r rj)
  have unique d (_ : M.mem d A) i j (di : ψ.schema.denote ρ d i) (dj : ψ.schema.denote ρ d j) : i = j := by
    obtain ⟨id,mi⟩ := (read d i).mp di
    obtain ⟨jd,mj⟩ := (read d j).mp dj
    rcases ord.wellOrder.linear.compare i (fn.bound_l id).1 j (fn.bound_l jd).1 with eq | ij | ji
    · exact K.1.eq_of_same_members i j eq
    · exact (mj i ij id).elim
    · exact (mi j ji jd).elim
  obtain ⟨H,hH,edge⟩ := s1_function_l K ψ ρ A κ total unique
    (fun d _ i h => (fn.bound_l ((read d i).mp h).1).1)
  exact ⟨H,fn0_function_l K hH,fun d e i di ei => (fn0_function_l K fn).1.2 i d e
    ((read d i).mp ((edge d i).mp di).2).1 ((read e i).mp ((edge e i).mp ei).2).1⟩

set_predicate Co_code_key0_d / co_code_key0_m (κ ω X C j) in M :=
  ⟪∃ p ∈ X, ∃ i ∈ κ, ∃ n ∈ ω, kpair0_sat_l(p,i,n) ∧ rd_entry0_sat_l(p,j,C)⟫

theorem co_code_key0_delta_l {d} (κ ω X C j : Term d) : (co_code_key0_m κ ω X C j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))

set_predicate Co_code_index_task_d / co_code_index_task_m (κ ω X C V B Y Z P j D) in M using (Extensional M) :=
  ⟪(∃ p ∈ X, ∃ i ∈ κ, ∃ n ∈ ω, kpair0_sat_l(p,i,n) ∧ rd_entry0_sat_l(p,j,C) ∧
       Co_code_task0_d(V,B,Y,Z,P,i,n,D)) ∨
    (¬ Co_code_key0_d(κ,ω,X,C,j) ∧ Formula.satisfies_extensionalEq_iff_eq(D,P))⟫

theorem co_code_index_task_delta_l {d} (κ ω X C V B Y Z P j D : Term d) :
    (co_code_index_task_m κ ω X C V B Y Z P j D).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (co_code_task0_delta_l ..))))))
    (.conj (.neg (co_code_key0_delta_l ..)) (.atom ..))

/-- 用实际配对图压入 κ。每个编号的任务由同一个有界公式唯一确定，故可用 KP 的 Σ₁ 收集。
    空编号用整个偏序填充，重复任务用最小原像消去。 -/
theorem co_code_tasks_l {ω κ B V Y Z P R X C : M.Domain}
    (O : Co_code_poset_d K ω κ B Y Z P R) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (wκ : M.MemberSubset ω κ) (ord : M.IsOrdinal κ) (pow : M.IsPowerSetOf V κ)
    (fn : Fn0_d κ Y Z) (rows : Co_ad_rows_d ω Z)
    (grid : Oc_grid_d κ X) (idx : M.IsSetInjectionFromTo (kp_pair_l K) C X κ) :
    ∃ A, M.CardinalLessOrEqual (kp_pair_l K) A κ ∧
      (∀ D, M.mem D A → Dense_set_d M P R P D) ∧
      ∀ i, M.mem i κ → ∀ n, M.mem n ω → ∃ D, M.mem D A ∧ Co_code_task0_d V B Y Z P i n D := by
  let I := kp_pair_l K
  let φ : Delta0BinarySchema 9 := {
    code := closedₛ co_code_index_task_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
    delta0 := deltaₛ co_code_index_task_delta_l .. }
  let ψ := S1_binary.of_delta0 φ
  let ρ : Env M 9 := ⟨fun a => [κ,ω,X,C,V,B,Y,Z,P].get a,fun _ => P⟩
  have read j D : ψ.schema.denote ρ j D ↔ Co_code_index_task_d κ ω X C V B Y Z P j D := by
    apply (S1_binary.of_delta0_sat_l φ ρ j D).trans
    apply (BinarySchema.read_open _ _ ρ j D).trans
    exact co_code_index_task_sat_l K.1 ((ρ.push j).push D) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
  have tasks_eq {i n D E} (a : Co_code_task0_d V B Y Z P i n D) (b : Co_code_task0_d V B Y Z P i n E) : D = E :=
    K.1.eq_of_same_members D E fun p => ⟨fun h => (b.2 p (a.1 p h)).mpr ((a.2 p (a.1 p h)).mp h),
      fun h => (a.2 p (b.1 p h)).mpr ((b.2 p (b.1 p h)).mp h)⟩
  have total j (_ : M.mem j κ) : ∃ D, ψ.schema.denote ρ j D := by
    classical
    by_cases h : Co_code_key0_d κ ω X C j
    · obtain ⟨p,pX,i,iκ,n,nw,tag,pj⟩ := h
      obtain ⟨D,task,_⟩ := co_code_task_l K O wf hw wκ pow fn rows iκ nw
      exact ⟨D,(read j D).mpr (.inl ⟨p,pX,i,iκ,n,nw,tag,pj,task⟩)⟩
    · exact ⟨P,(read j P).mpr (.inr ⟨h,rfl⟩)⟩
  have single j (_ : M.mem j κ) D E (a : ψ.schema.denote ρ j D) (b : ψ.schema.denote ρ j E) : D = E := by
    rcases (read j D).mp a with h | ⟨h,de⟩ <;> rcases (read j E).mp b with g | ⟨g,ee⟩
    · obtain ⟨p,_,i,_,n,_,tag,pj,task⟩ := h
      obtain ⟨q,_,l,_,m,_,pair,qj,task'⟩ := g
      have pq := idx.2 p q j pj qj
      subst q
      obtain ⟨rfl,rfl⟩ := I.injective tag pair
      exact tasks_eq task task'
    · obtain ⟨p,pX,i,iκ,n,nw,tag,pj,_⟩ := h
      exact (g ⟨p,pX,i,iκ,n,nw,tag,pj⟩).elim
    · obtain ⟨p,pX,i,iκ,n,nw,tag,pj,_⟩ := g
      exact (h ⟨p,pX,i,iκ,n,nw,tag,pj⟩).elim
    · exact de.trans ee.symm
  obtain ⟨D,collect⟩ := KP.s1_collection_l K ψ ρ κ total
  obtain ⟨G,fg,graph⟩ := s1_function_l K ψ ρ κ D total single (by
    intro j jκ E je
    obtain ⟨F,fD,W,_,proof⟩ := collect j jκ
    exact single j jκ F E ((ψ.sat_l ρ j F).mpr ⟨W,proof⟩) je ▸ fD)
  have values j E (h : Rd_entry_d j E G) := ((graph j E).mp h).2
  obtain ⟨A,ran⟩ := rd_fun_exists_l K .range G G G
  have range : M.IsRangeOf I A G := ran
  have fA : Fn0_d κ A G := fg.retarget_l fun j E h => (range E).mpr ⟨j,h⟩
  refine ⟨A,co_code_range_count_l K ord range fA,?_,?_⟩
  · intro E hE
    obtain ⟨j,jE⟩ := (range E).mp hE
    rcases (read j E).mp (values j E jE) with h | ⟨_,eq⟩
    · obtain ⟨p,pX,i,iκ,n,nw,tag,pj,t⟩ := h
      obtain ⟨F,hF,dense⟩ := co_code_task_l K O wf hw wκ pow fn rows iκ nw
      have eq := tasks_eq t hF
      exact eq.symm ▸ dense
    · subst E
      exact ⟨fun p hp => ⟨hp,fun e => KP.mem_irrefl_d K P (e ▸ hp)⟩,
        fun p hp ne => ⟨p,⟨hp,ne,O.order.refl p hp⟩,hp⟩⟩
  · intro i iκ n nw
    obtain ⟨p,pX,tag⟩ := grid.2 i iκ n (wκ n nw)
    obtain ⟨j,jκ,pj⟩ := idx.1.2.2 p pX
    obtain ⟨E,eA,jE⟩ := fA.2.1 j jκ
    refine ⟨E,eA,?_⟩
    rcases (read j E).mp (values j E jE) with h | ⟨no,_⟩
    · obtain ⟨q,qX,a,aκ,b,bw,pair,qj,t⟩ := h
      have eq := idx.2 p q j pj qj
      subst q
      obtain ⟨rfl,rfl⟩ := I.injective tag pair
      exact t
    · exact (no ⟨p,pX,i,iκ,n,nw,tag,pj⟩).elim

end YesMetaZFC.SetTheory.Pmax
