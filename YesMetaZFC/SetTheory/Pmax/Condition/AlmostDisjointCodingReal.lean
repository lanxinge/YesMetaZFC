import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingDense
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointTaskIndex
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingCCC
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationHereditaryMA

section _merged_0_AlmostDisjointCodingTasks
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
    obtain_dep ⟨C,hC⟩ := KP.separation_exists_d K χ (ρ.push d) κ
    have mem j : M.mem j C ↔ M.mem j κ ∧ Rd_entry_d j d G :=
      (hC j).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ((ρ.push d).push j) .newest (.bound 1) (.bound 2))
    obtain_dep ⟨i,id⟩ := (ran d).mp dA
    obtain_dep ⟨j,jC,least⟩ := ord.wellOrder.least C (fun a ha => ((mem a).mp ha).1)
      ⟨i,(mem i).mpr ⟨(fn.bound_l id).1,id⟩⟩
    refine ⟨j,(read d j).mpr ⟨((mem j).mp jC).2,fun r rj rd => ?_⟩⟩
    rcases least r ((mem r).mpr ⟨(fn.bound_l rd).1,rd⟩) with eq | jr
    · exact KP.mem_irrefl_d K j ((K.1.eq_of_same_members j r eq).symm ▸ rj)
    · exact KP.mem_irrefl_d K r ((ord.mem (fn.bound_l rd).1).transitive j jr r rj)
  have unique d (_ : M.mem d A) i j (di : ψ.schema.denote ρ d i) (dj : ψ.schema.denote ρ d j) : i = j := by
    obtain_dep ⟨id,mi⟩ := (read d i).mp di
    obtain_dep ⟨jd,mj⟩ := (read d j).mp dj
    rcases ord.wellOrder.linear.compare i (fn.bound_l id).1 j (fn.bound_l jd).1 with eq | ij | ji
    · exact K.1.eq_of_same_members i j eq
    · exact (mj i ij id).elim
    · exact (mi j ji jd).elim
  obtain_dep ⟨H,hH,edge⟩ := s1_function_l K ψ ρ A κ total unique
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
    · obtain_dep ⟨p,pX,i,iκ,n,nw,tag,pj⟩ := h
      obtain_dep ⟨D,task,_⟩ := co_code_task_l K O wf hw wκ pow fn rows iκ nw
      exact ⟨D,(read j D).mpr (.inl ⟨p,pX,i,iκ,n,nw,tag,pj,task⟩)⟩
    · exact ⟨P,(read j P).mpr (.inr ⟨h,rfl⟩)⟩
  have single j (_ : M.mem j κ) D E (a : ψ.schema.denote ρ j D) (b : ψ.schema.denote ρ j E) : D = E := by
    rcases (read j D).mp a with h | ⟨h,de⟩ <;> rcases (read j E).mp b with g | ⟨g,ee⟩
    · obtain_dep ⟨p,_,i,_,n,_,tag,pj,task⟩ := h
      obtain_dep ⟨q,_,l,_,m,_,pair,qj,task'⟩ := g
      have pq := idx.2 p q j pj qj
      subst q
      obtain ⟨rfl,rfl⟩ := I.injective tag pair
      exact tasks_eq task task'
    · obtain_dep ⟨p,pX,i,iκ,n,nw,tag,pj,_⟩ := h
      exact (g ⟨p,pX,i,iκ,n,nw,tag,pj⟩).elim
    · obtain_dep ⟨p,pX,i,iκ,n,nw,tag,pj,_⟩ := g
      exact (h ⟨p,pX,i,iκ,n,nw,tag,pj⟩).elim
    · exact de.trans ee.symm
  obtain_dep ⟨D,collect⟩ := KP.s1_collection_l K ψ ρ κ total
  obtain_dep ⟨G,fg,graph⟩ := s1_function_l K ψ ρ κ D total single (by
    intro j jκ E je
    obtain_dep ⟨F,fD,W,_,proof⟩ := collect j jκ
    exact single j jκ F E ((ψ.sat_l ρ j F).mpr ⟨W,proof⟩) je ▸ fD)
  have values j E (h : Rd_entry_d j E G) := ((graph j E).mp h).2
  obtain_dep ⟨A,ran⟩ := rd_fun_exists_l K .range G G G
  have range : M.IsRangeOf I A G := ran
  have fA : Fn0_d κ A G := fg.retarget_l fun j E h => (range E).mpr ⟨j,h⟩
  refine ⟨A,co_code_range_count_l K ord range fA,?_,?_⟩
  · intro E hE
    obtain_dep ⟨j,jE⟩ := (range E).mp hE
    rcases (read j E).mp (values j E jE) with h | ⟨_,eq⟩
    · obtain_dep ⟨p,pX,i,iκ,n,nw,tag,pj,t⟩ := h
      obtain_dep ⟨F,hF,dense⟩ := co_code_task_l K O wf hw wκ pow fn rows iκ nw
      have eq := tasks_eq t hF
      exact eq.symm ▸ dense
    · subst E
      exact ⟨fun p hp => ⟨hp,fun e => KP.mem_irrefl_d K P (e ▸ hp)⟩,
        fun p hp ne => ⟨p,⟨hp,ne,O.order.refl p hp⟩,hp⟩⟩
  · intro i iκ n nw
    obtain_dep ⟨p,pX,tag⟩ := grid.2 i iκ n (wκ n nw)
    obtain_dep ⟨j,jκ,pj⟩ := idx.1.2.2 p pX
    obtain_dep ⟨E,eA,jE⟩ := fA.2.1 j jκ
    refine ⟨E,eA,?_⟩
    rcases (read j E).mp (values j E jE) with h | ⟨no,_⟩
    · obtain_dep ⟨q,qX,a,aκ,b,bw,pair,qj,t⟩ := h
      have eq := idx.2 p q j pj qj
      subst q
      obtain ⟨rfl,rfl⟩ := I.injective tag pair
      exact t
    · exact (no ⟨p,pX,i,iκ,n,nw,tag,pj⟩).elim

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AlmostDisjointCodingTasks

section _merged_1_AlmostDisjointCodingReal
/-! # Martin 公理给出的实际编码实数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal Internal Prep
universe u
variable {M : Structure.{u}} (K : M.Models KP)

set_predicate Co_code_cofinal0_d / co_code_cofinal0_m (ω y z) in M :=
  ⟪∀ n ∈ ω, ∃ m ∈ y, n ∈ m ∧ m ∈ z⟫

theorem co_code_cofinal0_delta_l {d} (ω y z : Term d) : (co_code_cofinal0_m ω y z).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (.mem ..) (.mem ..)))

set_predicate Co_code_real_d / co_code_real_m (ω B Z y) in M :=
  ⟪y ⊆ ω ∧ ∀ i z, rd_entry0_sat_l(i,z,Z) → (i ∈ B ↔ Co_code_cofinal0_d(ω,y,z))⟫

set_predicate Co_code_real_member0_d / co_code_real_member0_m (V H m) in M :=
  ⟪∃ p ∈ H, ∃ s ∈ V, ∃ F ∈ V, kpair0_sat_l(p,s,F) ∧ m ∈ s⟫

/-- 滤子的实数是所有有限干的并。正任务给无界性，负任务把交限制在一个固定有限干。 -/
theorem co_code_filter_real_l {ω κ B V Y Z P R A H : M.Domain}
    (O : Co_code_poset_d K ω κ B Y Z P R) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (wκ : M.MemberSubset ω κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y Z)
    (tasks : ∀ i, M.mem i κ → ∀ n, M.mem n ω → ∃ D, M.mem D A ∧ Co_code_task0_d V B Y Z P i n D)
    (filter : Poset_filter_d M P R P H) (meet : ∀ D, M.mem D A → ∃ p, M.mem p H ∧ M.mem p D) :
    ∃ y, Co_code_real_d ω B Z y := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ co_code_real_member0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..)))) }
  let ρ : Env M 2 := ⟨fun i => [V,H].get i,fun _ => H⟩
  obtain_dep ⟨y,hy⟩ := KP.separation_exists_d K φ ρ ω
  have read m : M.mem m y ↔ M.mem m ω ∧ Co_code_real_member0_d V H m :=
    (hy m).trans (and_congr_right fun _ => readₛ co_code_real_member0_sat_l (hE := K.1) (ρ.push m) (.bound 1) (.bound 2) .newest)
  have hit i (iκ : M.mem i κ) n (nw : M.mem n ω) :
      ∃ p s F, M.mem p H ∧ KPair_d M p s F ∧ Co_code_cond_d K ω κ B s F ∧ Co_code_hit0_d B Y Z i n s F := by
    obtain_dep ⟨D,dA,task⟩ := tasks i iκ n nw
    obtain_dep ⟨p,pH,pD⟩ := meet D dA
    have pp := (filter.1 p pH).1
    obtain_dep ⟨s,_,F,_,tag,h⟩ := (task.2 p pp).mp pD
    obtain_dep ⟨t,G,tag',c⟩ := (O.point p).mp pp
    obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective tag tag'
    exact_pack ⟨p,s,F,pH,tag,c,h⟩
  refine ⟨y,fun m my => ((read m).mp my).1,?_⟩
  intro i z iz
  have iκ := (fn.bound_l iz).1
  constructor
  · intro iB n nw
    obtain_dep ⟨p,s,F,pH,tag,c,h⟩ := hit i iκ n nw
    rcases h with ⟨no,_⟩ | ⟨_,t,_,it,m,ms,nm,mt⟩
    · exact (no iB).elim
    · have eq := (fn0_function_l K fn).1.2 i t z it iz
      have sV := (pow s).mpr (fun r rs => wκ r (c.1 r rs))
      have FV := (pow F).mpr (fun a aF => (c.2.2.1 a aF).1)
      exact ⟨m,(read m).mpr ⟨c.1 m ms,p,pH,s,sV,F,FV,tag,ms⟩,nm,eq ▸ mt⟩
  · intro cof
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨n,_,nw⟩ := hw.1.1
    obtain_dep ⟨p,s,F,pH,tag,c,h⟩ := hit i iκ n nw
    rcases h with ⟨_,iF⟩ | ⟨iB,_⟩
    · obtain_dep ⟨L,hL⟩ := kp_finite_list_l K wf hw c.2.1
      obtain_dep ⟨b,bw,bound⟩ := kp_list_omega_bound_l K hw L
      obtain_dep ⟨m,my,bm,mz⟩ := cof b bw
      obtain_dep ⟨mw,q,qH,t,_,J,_,qtag,mt⟩ := (read m).mp my
      obtain_dep ⟨u,uH,up,uq⟩ := filter.2.2.2 p q pH qH
      have hu := (filter.1 u uH).1
      obtain_dep ⟨a,G,utag,_⟩ := (O.point u).mp hu
      have hp := (filter.1 p pH).1
      have hq := (filter.1 q qH).1
      have ma := ((O.edge hu hq utag qtag).mp uq).1 m mt
      have ms : M.mem m s := by
        apply Classical.byContradiction
        intro mS
        exact ((O.edge hu hp utag tag).mp up).2.2 m ma mS i iF z (fn.bound_l iz).2 iz mz
      have mb := bound m ((hL m).mp ms) mw
      exact KP.mem_irrefl_d K b (((hw.isOrdinal K).mem bw).transitive m mb b bm)
    · exact no iB

/-- 在原模型内调用 MA，得到任意源模型序数子集的实际 U2 编码。 -/
theorem co_ad_ma_code_l (sep : Sep_schema_d M) (wf : WellFounded M.mem)
    {ω κ B V Y Z X C : M.Domain} (hw : M.IsOmega ω) (wκ : M.MemberSubset ω κ)
    (ord : M.IsOrdinal κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y Z) (rows : Co_ad_rows_d ω Z)
    (grid : Oc_grid_d κ X)
    (idx : M.IsSetInjectionFromTo (kp_pair_l K) C X κ)
    (ma : Co_ma_le_d (kp_pair_l K) ω κ) :
    ∃ y, Co_code_real_d ω B Z y := by
  obtain_dep ⟨P,R,O⟩ := co_code_poset_l K sep (B := B) (Y := Y) (Z := Z) hw wκ pow
  have ccc := co_code_ccc_l K O sep wf hw wκ pow
  obtain_dep ⟨A,count,dense,tasks⟩ := co_code_tasks_l K O wf hw wκ ord pow fn rows grid idx
  obtain_dep ⟨H,fil,meet⟩ := ma P R A O.inhabited O.order ccc count dense
  exact co_code_filter_real_l K O wf hw wκ pow fn tasks fil meet

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AlmostDisjointCodingReal
