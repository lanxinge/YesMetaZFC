import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingPoset

/-! # 编码偏序的中心性与逐任务稠密性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)

/-- 同一有限实数干的两个条件有共同加强，合并有限禁止集即可。 -/
theorem Co_code_poset_d.stem_compatible_l {ω κ B Y Z P R : M.Domain}
    (O : Co_code_poset_d K ω κ B Y Z P R) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    {p q s F H : M.Domain} (hp : M.mem p P) (hq : M.mem q P)
    (tag : KPair_d M p s F) (tag' : KPair_d M q s H) : Cmp_d M P R P p q := by
  obtain_dep ⟨s₀,F₀,a,c⟩ := (O.point p).mp hp
  obtain_dep ⟨s₁,H₀,b,d⟩ := (O.point q).mp hq
  obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective tag a
  obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective tag' b
  obtain_dep ⟨J,hJ⟩ := KP.exists_unionOfTwo K F H
  obtain_dep ⟨r,rp⟩ := (kp_pair_l K).total s J
  have hr := (O.point r).mpr ⟨s,J,rp,c.1,c.2.1,
    fun i iJ => ((hJ i).mp iJ).elim (c.2.2.1 i) (d.2.2.1 i),
    kp_finite_union_l K wf hw c.2.2.2 d.2.2.2 hJ⟩
  have e₀ := (O.edge hr hp rp tag).mpr ⟨fun _ h => h,fun i h => (hJ i).mpr (.inl h),fun _ h n => (n h).elim⟩
  have e₁ := (O.edge hr hq rp tag').mpr ⟨fun _ h => h,fun i h => (hJ i).mpr (.inr h),fun _ h n => (n h).elim⟩
  exact ⟨r,⟨hr,fun eq => KP.mem_irrefl_d K P (eq ▸ hr),e₀⟩,e₁⟩

/-- 给定有限禁止集，只用两两几乎不交性和逐项无界性找出一个可加的新点。 -/
theorem co_code_gap_l {ω κ Y Z F i z n : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (fn : Fn0_d κ Y Z) (rows : Co_ad_rows_d ω Z)
    (f : Finite_d (kp_pair_l K) ω F) (sub : M.MemberSubset F κ)
    (iz : Rd_entry_d i z Z) (ni : ¬ M.mem i F) (nw : M.mem n ω) :
    ∃ m, M.mem m ω ∧ M.mem m z ∧ M.mem n m ∧ Co_code_avoid_d Y Z F m := by
  have ow := hw.isOrdinal K
  obtain_dep ⟨L,hL⟩ := kp_finite_list_l K wf hw f
  have bound (Q : List M.Domain) (incl : ∀ j ∈ Q, M.mem j F) :
      ∃ b, M.mem b ω ∧ M.MemberSubset n b ∧
        ∀ j ∈ Q, ∀ t, Rd_entry_d j t Z → ∀ m, M.mem m z → M.mem m t → M.mem m b := by
    induction Q with
    | nil => exact ⟨n,nw,fun _ h => h,fun j hj => (List.not_mem_nil hj).elim⟩
    | cons j Q ih =>
      obtain_dep ⟨b,bw,nb,old⟩ := ih (fun r hr => incl r (List.mem_cons_of_mem _ hr))
      have jF := incl j (List.mem_cons_self ..)
      obtain_dep ⟨t,tY,jt⟩ := fn.2.1 j (sub j jF)
      obtain_dep ⟨c,cw,new⟩ := rows.2 i j z t iz jt (fun eq => ni (eq.symm ▸ jF))
      obtain_dep ⟨d,dw,bd,cd⟩ : ∃ d, M.mem d ω ∧ M.MemberSubset b d ∧ M.MemberSubset c d := by
        rcases ow.wellOrder.linear.compare b bw c cw with eq | bc | cb
        · exact ⟨c,cw,fun v h => (eq v).mp h,fun _ h => h⟩
        · exact ⟨c,cw,(ow.mem cw).transitive b bc,fun _ h => h⟩
        · exact ⟨b,bw,fun _ h => h,(ow.mem bw).transitive c cb⟩
      refine ⟨d,dw,fun v h => bd v (nb v h),?_⟩
      intro a aQ v av m mz mv
      rcases List.mem_cons.mp aQ with rfl | aQ
      · have eq := (fn0_function_l K fn).1.2 a v t av jt
        exact cd m (new m mz (eq ▸ mv))
      · exact bd m (old a aQ v av m mz mv)
  obtain_dep ⟨b,bw,nb,h⟩ := bound L (fun j hj => (hL j).mpr hj)
  have inf := rows.1 i z iz
  obtain_dep ⟨m,mz,bm⟩ := inf.2 b bw
  have mw := inf.1 m mz
  refine ⟨m,mw,mz,ordinal_down_l K (ow.mem nw) (ow.mem mw) nb bm,?_⟩
  intro j jF t _ jt mt
  exact KP.mem_irrefl_d K b ((ow.mem bw).transitive m (h j ((hL j).mp jF) t jt m mz mt) b bm)

set_predicate Co_code_hit0_d / co_code_hit0_m (B Y Z i n s F) in M :=
  ⟪(i ∉ B ∧ i ∈ F) ∨ (i ∈ B ∧ ∃ z ∈ Y, rd_entry0_sat_l(i,z,Z) ∧ ∃ m ∈ s, n ∈ m ∧ m ∈ z)⟫

theorem co_code_hit0_delta_l {d} (B Y Z i n s F : Term d) : (co_code_hit0_m B Y Z i n s F).IsDelta0 :=
  .disj (.conj (.neg (.mem ..)) (.mem ..)) (.conj (.mem ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (.mem ..) (.mem ..))))))

set_predicate Co_code_member0_d / co_code_member0_m (V B Y Z i n p) in M :=
  ⟪∃ s ∈ V, ∃ F ∈ V, kpair0_sat_l(p,s,F) ∧ Co_code_hit0_d(B,Y,Z,i,n,s,F)⟫

theorem co_code_member0_delta_l {d} (V B Y Z i n p : Term d) : (co_code_member0_m V B Y Z i n p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (co_code_hit0_delta_l ..)))

set_predicate Co_code_task0_d / co_code_task0_m (V B Y Z P i n D) in M :=
  ⟪D ⊆ P ∧ ∀ p ∈ P, p ∈ D ↔ Co_code_member0_d(V,B,Y,Z,i,n,p)⟫

theorem co_code_task0_delta_l {d} (V B Y Z P i n D : Term d) : (co_code_task0_m V B Y Z P i n D).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (co_code_member0_delta_l ..)))

/-- 每个原任务生成实际稠密集。负指标加入禁止集，正指标加入一个足够大的允许点。 -/
theorem co_code_task_l {ω κ B V Y Z P R i n : M.Domain} (O : Co_code_poset_d K ω κ B Y Z P R)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.MemberSubset ω κ)
    (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y Z) (rows : Co_ad_rows_d ω Z)
    (iκ : M.mem i κ) (nw : M.mem n ω) :
    ∃ D, Co_code_task0_d V B Y Z P i n D ∧ Dense_set_d M P R P D := by
  let ψ : Delta0UnarySchema 6 := {
    code := closedₛ co_code_member0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ co_code_member0_delta_l .. }
  let ρ : Env M 6 := ⟨fun h => [V,B,Y,Z,i,n].get h,fun _ => V⟩
  obtain_dep ⟨D,hd⟩ := KP.separation_exists_d K ψ ρ P
  have mem p : M.mem p D ↔ M.mem p P ∧ Co_code_member0_d V B Y Z i n p :=
    (hd p).trans (and_congr_right fun _ => readₛ co_code_member0_sat_l (hE := K.1) (ρ.push p)
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest)
  have subset p (pD : M.mem p D) := ((mem p).mp pD).1
  refine ⟨D,⟨subset,fun p pP => (mem p).trans (and_iff_right pP)⟩,⟨?_,?_⟩⟩
  · exact fun p pD => ⟨subset p pD,fun eq => KP.mem_irrefl_d K P (eq ▸ subset p pD)⟩
  · intro p hp _
    obtain_dep ⟨s,F,tag,cond⟩ := (O.point p).mp hp
    have ins {t H : M.Domain} (c : Co_code_cond_d K ω κ B t H) (ext : Co_code_extend_d Y Z s F t H)
        (hit : Co_code_hit0_d B Y Z i n t H) : ∃ q, Below_d M P R P q p ∧ M.mem q D := by
      obtain_dep ⟨q,qtag⟩ := (kp_pair_l K).total t H
      have hq := (O.point q).mpr ⟨t,H,qtag,c⟩
      have dt := (pow t).mpr (fun v vt => wκ v (c.1 v vt))
      have dH := (pow H).mpr (fun a ha => (c.2.2.1 a ha).1)
      exact ⟨q,⟨hq,fun eq => KP.mem_irrefl_d K P (eq ▸ hq),(O.edge hq hp qtag tag).mpr ext⟩,
        (mem q).mpr ⟨hq,t,dt,H,dH,qtag,hit⟩⟩
    classical
    by_cases iB : M.mem i B
    · obtain_dep ⟨z,zY,iz⟩ := fn.2.1 i iκ
      have no : ¬ M.mem i F := fun hi => (cond.2.2.1 i hi).2 iB
      obtain_dep ⟨m,mw,mz,nm,avoid⟩ := co_code_gap_l K wf hw fn rows cond.2.2.2
        (fun j jF => (cond.2.2.1 j jF).1) iz no nw
      obtain_dep ⟨t,ht⟩ := KP.exists_insert K s m
      apply ins (t := t) (H := F)
      · exact ⟨fun a aT => ((ht a).mp aT).elim (cond.1 a) (fun eq => eq.symm ▸ mw),
          kp_finite_insert_l K hw cond.2.1 ht,cond.2.2⟩
      · exact ⟨fun a aS => (ht a).mpr (.inl aS),fun _ v => v,fun a aT no => (((ht a).mp aT).resolve_left no).symm ▸ avoid⟩
      · exact .inr ⟨iB,z,zY,iz,m,(ht m).mpr (.inr rfl),nm,mz⟩
    · obtain_dep ⟨H,hH⟩ := KP.exists_insert K F i
      exact ins ⟨cond.1,cond.2.1,fun a aH => ((hH a).mp aH).elim (cond.2.2.1 a)
        (fun eq => eq.symm ▸ ⟨iκ,iB⟩),kp_finite_insert_l K hw cond.2.2.2 hH⟩
        ⟨fun _ h => h,fun a h => (hH a).mpr (.inl h),fun _ h no => (no h).elim⟩
        (.inl ⟨iB,(hH i).mpr (.inr rfl)⟩)

end YesMetaZFC.SetTheory.Pmax
