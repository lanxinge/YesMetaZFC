import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingDense
import YesMetaZFC.SetTheory.Ord.Code.Admissible

/-! # 有限实数干的内部可数性与编码偏序的 CCC -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)

private theorem co_list_least_l {A : Type u} {P : A → Prop} {r : A → A → Prop}
    (cmp : ∀ a b, P a → P b → a = b ∨ r a b ∨ r b a)
    (trans : ∀ a b c, P a → P b → P c → r a b → r b c → r a c)
    (L : List A) (ne : ∃ a ∈ L, P a) :
    ∃ a ∈ L, P a ∧ ∀ b ∈ L, P b → a = b ∨ r a b := by
  classical
  induction L with
  | nil =>
    obtain_dep ⟨a,ha,_⟩ := ne
    exact (List.not_mem_nil ha).elim
  | cons a L ih =>
    by_cases h : ∃ b ∈ L, P b
    · obtain_dep ⟨b,bL,bP,bl⟩ := ih h
      have choose_b (ba : P a → b = a ∨ r b a) :
          ∃ z ∈ a :: L, P z ∧ ∀ w ∈ a :: L, P w → z = w ∨ r z w := by
        refine ⟨b,List.mem_cons_of_mem _ bL,bP,fun w hw wP => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ba wP
        · exact bl w hw wP
      by_cases aP : P a
      · rcases cmp a b aP bP with eq | ab | ba
        · exact choose_b (fun _ => .inl eq.symm)
        · refine ⟨a,List.mem_cons_self ..,aP,fun w hw wP => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · exact .inl rfl
          · exact .inr ((bl w hw wP).elim (fun e => e ▸ ab) (trans a b w aP bP wP ab))
        · exact choose_b (fun _ => .inr ba)
      · exact choose_b (fun ha => (aP ha).elim)
    · obtain_dep ⟨b,hb,bP⟩ := ne
      have eq := (List.mem_cons.mp hb).resolve_right (fun bL => h ⟨b,bL,bP⟩)
      subst b
      exact ⟨a,List.mem_cons_self ..,bP,fun w hw wP =>
        .inl ((List.mem_cons.mp hw).resolve_right (fun wL => h ⟨w,wL,wP⟩)).symm⟩

set_predicate Co_stem_lt0_d / co_stem_lt0_m (ω s t) in M :=
  ⟪∃ n ∈ t, n ∉ s ∧ ∀ m ∈ ω, n ∈ m → (m ∈ s ↔ m ∈ t)⟫

theorem co_stem_lt0_delta_l {n} (ω s t : Term n) : (co_stem_lt0_m ω s t).IsDelta0 :=
  .existsMem _ (.conj (.neg (.mem ..)) (.forallMem _ (.imp (.mem ..) (.iff (.mem ..) (.mem ..)))))

include K in
theorem co_stem_lt_bound_l {ω n s t : M.Domain} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (sw : M.MemberSubset s ω) (tn : M.MemberSubset t n) (lt : Co_stem_lt0_d ω s t) : M.MemberSubset s n := by
  have ow := hw.isOrdinal K
  obtain_dep ⟨a,aT,_,agree⟩ := lt
  have an := tn a aT
  intro b bs
  have bw := sw b bs
  rcases ow.wellOrder.linear.compare b bw n nw with eq | bn | nb
  · have e := K.1.eq_of_same_members b n eq
    subst b
    exact tn n ((agree n nw an).mp bs)
  · exact bn
  · have bt := (agree b bw ((ow.mem bw).transitive n nb a an)).mp bs
    exact tn b bt

/-- 最大不同位给出有限干的内部良序。每个有界初段的全部子集都有实际有限表。 -/
theorem co_stem_well_l (wf : WellFounded M.mem) {ω S : M.Domain} (hw : M.IsOmega ω)
    (space : ∀ s, M.mem s S ↔ ∃ n, M.mem n ω ∧ M.MemberSubset s n) :
    ∃ R, M.IsSetCodedWellOrder (kp_pair_l K) R S ∧
      ∀ s t, M.mem s S → M.mem t S → (Rd_entry_d s t R ↔ Co_stem_lt0_d ω s t) := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ co_stem_lt0_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ co_stem_lt0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  obtain_dep ⟨R,rel⟩ := rw_rel_exists_l K φ ρ S
  have read s t (sS : M.mem s S) (tS : M.mem t S) : Rd_entry_d s t R ↔ Co_stem_lt0_d ω s t :=
    (rel.entry_l K).trans ((and_iff_right sS).trans ((and_iff_right tS).trans
      (co_stem_lt0_sat_l ((ρ.push s).push t) (.bound 2) (.bound 1) .newest)))
  have ow := hw.isOrdinal K
  have sub {s} (sS : M.mem s S) : M.MemberSubset s ω := by
    obtain_dep ⟨n,nw,h⟩ := (space s).mp sS
    exact fun a ha => ow.transitive n nw a (h a ha)
  have trans s t u (sS : M.mem s S) (tS : M.mem t S) (uS : M.mem u S)
      (h : Co_stem_lt0_d ω s t) (g : Co_stem_lt0_d ω t u) : Co_stem_lt0_d ω s u := by
    obtain_dep ⟨a,aT,an,h⟩ := h
    obtain_dep ⟨b,bU,bn,g⟩ := g
    have aw := sub tS a aT
    have bw := sub uS b bU
    rcases ow.wellOrder.linear.compare a aw b bw with eq | ab | ba
    · exact (bn (K.1.eq_of_same_members a b eq ▸ aT)).elim
    · exact ⟨b,bU,fun bs => bn ((h b bw ab).mp bs),fun c cw bc =>
        (h c cw ((ow.mem cw).transitive b bc a ab)).trans (g c cw bc)⟩
    · exact ⟨a,(g a aw ba).mp aT,an,fun c cw ac =>
        (h c cw ac).trans (g c cw ((ow.mem cw).transitive a ac b ba))⟩
  have cmp s t (sS : M.mem s S) (tS : M.mem t S) :
      s = t ∨ Co_stem_lt0_d ω s t ∨ Co_stem_lt0_d ω t s := by
    classical
    by_cases e : s = t
    · exact .inl e
    obtain_dep ⟨n,nw,bs⟩ := (space s).mp sS
    obtain_dep ⟨m,mw,bt⟩ := (space t).mp tS
    obtain_dep ⟨L,hL⟩ := kp_natural_list_l K wf hw n nw
    obtain_dep ⟨Q,hQ⟩ := kp_natural_list_l K wf hw m mw
    have pList a (h : ¬ (M.mem a s ↔ M.mem a t)) : a ∈ L ++ Q := by
      by_cases as' : M.mem a s
      · exact List.mem_append.mpr (.inl ((hL a).mp (bs a as')))
      · by_cases aT : M.mem a t
        · exact List.mem_append.mpr (.inr ((hQ a).mp (bt a aT)))
        · exact (h (iff_of_false as' aT)).elim
    let P a := M.mem a ω ∧ ¬ (M.mem a s ↔ M.mem a t)
    have ne : ∃ a ∈ L ++ Q, P a := by
      apply Classical.byContradiction
      intro no
      apply e
      apply K.1.eq_of_same_members
      intro a
      apply Classical.byContradiction
      intro h
      have aw : M.mem a ω := by
        rcases List.mem_append.mp (pList a h) with aL | aQ
        · exact ow.transitive n nw a ((hL a).mpr aL)
        · exact ow.transitive m mw a ((hQ a).mpr aQ)
      exact no ⟨a,pList a h,aw,h⟩
    obtain_dep ⟨a,aL,ha,largest⟩ := co_list_least_l (P := P) (r := fun u v => M.mem v u)
      (fun u v hu hv => by
        rcases ow.wellOrder.linear.compare u hu.1 v hv.1 with eq | uv | vu
        · exact .inl (K.1.eq_of_same_members u v eq)
        · exact .inr (.inr uv)
        · exact .inr (.inl vu))
      (fun u v w hu hv hw vu wv => (ow.mem hu.1).transitive v vu w wv) (L ++ Q) ne
    have agree v (vw : M.mem v ω) (av : M.mem a v) : M.mem v s ↔ M.mem v t := by
      apply Classical.byContradiction
      intro h
      rcases largest v (pList v h) ⟨vw,h⟩ with eq | va
      · exact KP.mem_irrefl_d K v (eq ▸ av)
      · exact KP.mem_irrefl_d K a ((ow.mem ha.1).transitive v va a av)
    by_cases as' : M.mem a s
    · exact .inr (.inr ⟨a,as',fun at' => ha.2 (iff_of_true as' at'),fun v vw av => (agree v vw av).symm⟩)
    · have at' : M.mem a t := Classical.byContradiction fun no => ha.2 (iff_of_false as' no)
      exact .inr (.inl ⟨a,at',as',agree⟩)
  refine ⟨R,⟨⟨?_,⟨?_,?_⟩,?_⟩,?_⟩,read⟩
  · intro p pR
    obtain_dep ⟨s,_,t,_,tag,_⟩ := (rel p).mp pR
    exact ⟨s,t,tag⟩
  · intro s sS ss
    obtain_dep ⟨a,h,n,_⟩ := (read s s sS sS).mp ss
    exact n h
  · intro s sS t tS u uS st tu
    exact (read s u sS uS).mpr (trans s t u sS tS uS ((read s t sS tS).mp st) ((read t u tS uS).mp tu))
  · intro s sS t tS
    rcases cmp s t sS tS with e | st | ts
    · subst t
      exact .inl (fun _ => Iff.rfl)
    · exact .inr (.inl ((read s t sS tS).mpr st))
    · exact .inr (.inr ((read t s tS sS).mpr ts))
  · intro A AS ⟨s,sA⟩
    obtain_dep ⟨n,nw,sn⟩ := (space s).mp (AS s sA)
    obtain_dep ⟨L,hL⟩ := kp_natural_list_l K wf hw n nw
    obtain_dep ⟨Q,hQ⟩ := kp_subset_list_l K L
    obtain_dep ⟨t,tQ,tA,min⟩ := co_list_least_l (P := fun v => M.mem v A) (r := Co_stem_lt0_d ω)
      (fun a b aA bA => cmp a b (AS a aA) (AS b bA))
      (fun a b c aA bA cA => trans a b c (AS a aA) (AS b bA) (AS c cA))
      Q ⟨s,(hQ s).mpr (fun a as' => (hL a).mp (sn a as')),sA⟩
    refine ⟨t,tA,fun u uA => ?_⟩
    classical
    by_cases uq : u ∈ Q
    · rcases min u uq uA with e | lt
      · subst u
        exact .inl (fun _ => Iff.rfl)
      · exact .inr ((read t u (AS t tA) (AS u uA)).mpr lt)
    · rcases cmp t u (AS t tA) (AS u uA) with eq | lt | gt
      · exact (uq (eq ▸ tQ)).elim
      · exact .inr ((read t u (AS t tA) (AS u uA)).mpr lt)
      · have tn : M.MemberSubset t n := fun a ha => (hL a).mpr ((hQ t).mp tQ a ha)
        have un := co_stem_lt_bound_l K hw nw (sub (AS u uA)) tn gt
        exact (uq ((hQ u).mpr fun a ha => (hL a).mp (un a ha))).elim

/-- 良序的坍塌图实际落在 ω 中，因为任意严格前驱都是同一有限自然数段的子集。 -/
theorem co_stem_count_l (sep : Sep_schema_d M) (wf : WellFounded M.mem) {ω κ V : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.MemberSubset ω κ) (pow : M.IsPowerSetOf V κ) :
    ∃ S C, (∀ s, M.mem s S ↔ ∃ n, M.mem n ω ∧ M.MemberSubset s n) ∧
      M.IsSetInjectionFromTo (kp_pair_l K) C S ω := by
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.subset (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (.atom ..) }
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => V⟩
  obtain_dep ⟨S,hS⟩ := KP.separation_exists_d K φ ρ V
  have ow := hw.isOrdinal K
  have sat s : φ.toUnarySchema.denote ρ s ↔ ∃ n, M.mem n ω ∧ M.MemberSubset s n := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_subset_iff]
    rfl
  have space s : M.mem s S ↔ ∃ n, M.mem n ω ∧ M.MemberSubset s n := by
    refine (hS s).trans ⟨fun h => (sat s).mp h.2,?_⟩
    rintro ⟨n,nw,sn⟩
    exact ⟨(pow s).mpr (fun a ha => wκ a (ow.transitive n nw a (sn a ha))),(sat s).mpr ⟨n,nw,sn⟩⟩
  obtain_dep ⟨R,wo,read⟩ := co_stem_well_l K wf hw space
  obtain_dep ⟨δ,C,oδ,bj,cmp⟩ := wc_wellorder_l K sep wo
  have output {s c} (sc : Rd_entry_d s c C) : M.mem c ω := by
    have sS := bj.1.1.input_mem_of_pairMember sc
    obtain_dep ⟨n,nw,sn⟩ := (space s).mp sS
    obtain_dep ⟨L,hL⟩ := kp_natural_list_l K wf hw n nw
    obtain_dep ⟨Q,hQ⟩ := kp_subset_list_l K L
    have qS q (hq : q ∈ Q) : M.mem q S :=
      (space q).mpr ⟨n,nw,fun a aq => (hL a).mpr ((hQ q).mp hq a aq)⟩
    obtain_dep ⟨A,hA⟩ := finite_list_image_l (fun s c => Rd_entry_d s c C) Q
      (fun q hq => (bj.1.1.2.2 q (qS q hq)).imp (fun _ h => h.2))
      (fun q _ a b qa qb => bj.1.1.1.2 q a b qa qb)
    have all v (vc : M.mem v c) : v ∈ A := by
      have vδ := oδ.transitive c (bj.1.1.output_mem_of_pairMember sc) v vc
      obtain_dep ⟨t,tS,tv⟩ := bj.2 v vδ
      have ts := (read t s tS sS).mp ((cmp t s v c tv sc).mpr vc)
      obtain_dep ⟨m,mw,tm⟩ := (space t).mp tS
      have tn := co_stem_lt_bound_l K hw nw (fun a aT => ow.transitive m mw a (tm a aT)) sn ts
      exact (hA v).mpr ⟨t,(hQ t).mpr (fun a aT => (hL a).mp (tn a aT)),tv⟩
    obtain_dep ⟨b,bw,bound⟩ := kp_list_omega_bound_l K hw A
    have notB : ¬ M.mem b c := fun bc => KP.mem_irrefl_d K b (bound b (all b bc) bw)
    rcases (oδ.mem (bj.1.1.output_mem_of_pairMember sc)).trichotomy K.1 ow (KP.difference_exists_d K)
        (KP.intersection_exists_d K c ω) with eq | cw | wc
    · exact (notB ((eq b).mpr bw)).elim
    · exact cw
    · exact (notB ((oδ.mem (bj.1.1.output_mem_of_pairMember sc)).transitive ω wc b bw)).elim
  have fc : Fn0_d S ω C := (fn0_of_function_l K bj.1.1).retarget_l (fun _ _ h => output h)
  exact ⟨S,C,space,fn0_function_l K fc,bj.1.2⟩

set_predicate Co_stem_color0_d / co_stem_color0_m (S V C p n) in M :=
  ⟪∃ s ∈ S, ∃ F ∈ V, kpair0_sat_l(p,s,F) ∧ rd_entry0_sat_l(s,n,C)⟫

theorem co_stem_color0_delta_l {d} (S V C p n : Term d) : (co_stem_color0_m S V C p n).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))

/-- 每个反链的实际颜色图注入 ω，两个同色条件必具有同一有限干。 -/
theorem co_code_ccc_l {ω κ B V Y Z P R : M.Domain}
    (O : Co_code_poset_d K ω κ B Y Z P R) (sep : Sep_schema_d M) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (wκ : M.MemberSubset ω κ) (pow : M.IsPowerSetOf V κ) :
    Ccc_d M (kp_pair_l K) ω P R P := by
  obtain_dep ⟨S,C,space,code⟩ := co_stem_count_l K sep wf hw wκ pow
  intro A ant
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ co_stem_color0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ co_stem_color0_delta_l .. }
  let ψ := S1_binary.of_delta0 φ
  let ρ : Env M 3 := ⟨fun j => [S,V,C].get j,fun _ => V⟩
  have sat p n : ψ.schema.denote ρ p n ↔ Co_stem_color0_d S V C p n :=
    (S1_binary.of_delta0_sat_l φ ρ p n).trans (readₛ co_stem_color0_sat_l (hE := K.1) ..)
  have total p (pA : M.mem p A) : ∃ n, ψ.schema.denote ρ p n := by
    obtain_dep ⟨s,F,tag,c⟩ := (O.point p).mp (ant.1 p pA).1
    obtain_dep ⟨L,hL⟩ := kp_finite_list_l K wf hw c.2.1
    obtain_dep ⟨n,nw,h⟩ := kp_list_omega_bound_l K hw L
    have sS := (space s).mpr ⟨n,nw,fun a as' => h a ((hL a).mp as') (c.1 a as')⟩
    obtain_dep ⟨j,_,sj⟩ := code.1.2.2 s sS
    exact ⟨j,(sat p j).mpr ⟨s,sS,F,(pow F).mpr (fun i hi => (c.2.2.1 i hi).1),tag,sj⟩⟩
  obtain_dep ⟨H,fn,edge⟩ := s1_function_l K ψ ρ A ω total (by
    intro p _ n m pn pm
    obtain_dep ⟨s,_,F,_,tag,sn⟩ := (sat p n).mp pn
    obtain_dep ⟨t,_,G,_,tag',tm⟩ := (sat p m).mp pm
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact code.1.1.2 s n m sn tm) (by
    intro p _ n h
    obtain_dep ⟨s,_,F,_,tag,sn⟩ := (sat p n).mp h
    exact code.1.output_mem_of_pairMember sn)
  refine ⟨H,fn0_function_l K fn,?_⟩
  intro p q n pn qn
  obtain_dep ⟨s,_,F,_,tag,sn⟩ := (sat p n).mp ((edge p n).mp pn).2
  obtain_dep ⟨t,_,G,_,tag',tn⟩ := (sat q n).mp ((edge q n).mp qn).2
  have e := code.2 s t n sn tn
  subst t
  have pA := (fn.bound_l pn).1
  have qA := (fn.bound_l qn).1
  exact ant.2 p q pA qA (O.stem_compatible_l K wf hw (ant.1 p pA).1 (ant.1 q qA).1 tag tag')

end YesMetaZFC.SetTheory.Pmax
