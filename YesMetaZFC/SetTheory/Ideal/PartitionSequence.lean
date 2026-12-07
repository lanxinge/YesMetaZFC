import YesMetaZFC.SetTheory.Ideal.Precipitous

/-! # 用有界递归构造实际可数细化分割列 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

private set_predicate Part_next_d / part_next_m (ω D J S H G n W) in M using hE :=
  ⟪Id_part_d(D,J,S,W) ∧ (∀ E, rd_entry0_sat_l(n,E,H) → W ⊆ E) ∧
    ∀ i ∈ ω, ∀ V,
      Formula.satisfies_isSuccessor_iff(n,i) ∧ rd_entry0_sat_l(i,V,G) ∧ Id_part_d(D,J,S,V) →
      ∀ b ∈ W, ∃ a ∈ V, b ⊆ a⟫

private set_predicate Part_first_d / part_first_m (ω D J S H ν t G n W) in M using hE :=
  ⟪∃ i ∈ ν, rd_entry0_sat_l(i,W,t) ∧ Part_next_d(ω,D,J,S,H,G,n,W) ∧
    ∀ j ∈ i, ∀ V, rd_entry0_sat_l(j,V,t) → ¬ Part_next_d(ω,D,J,S,H,G,n,V)⟫

private set_predicate Part_index_d / part_index_m (ω D J S H t G n i) in M using hE :=
  ⟪∃ W, rd_entry0_sat_l(i,W,t) ∧ Part_next_d(ω,D,J,S,H,G,n,W)⟫

end

/-- 每层从当前稠密族选取首个可细化的分割。所有输出均在同一个 P(Q) 中，
    内部 ω 递归和候选选择只用分离、幂集及给定的实际序数枚举原则。 -/
theorem id_part_seq_of_dense_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    {ω D J S Q P H : M.Domain} (hw : M.IsOmega ω) (hP : M.IsPowerSetOf P Q)
    (hQ : Id_pos_carrier_d D J Q) (hS : M.mem S Q)
    (hH : M.IsSetFunctionFromTo (kp_pair_l kp) H ω P)
    (dense : ∀ n E, M.mem n ω → Rd_entry_d n E H → ∀ B, M.mem B Q → M.MemberSubset B S →
      ∃ a, M.mem a E ∧ M.MemberSubset a B) :
    ∃ F, Id_part_seq_d ω D J S F ∧
      ∀ n W E, M.mem n ω → Rd_entry_d n W F → Rd_entry_d n E H → M.MemberSubset W E := by
  classical
  let I := kp_pair_l kp
  have ow := hw.isOrdinal kp
  obtain_dep ⟨ν,t,oν,ft,onto⟩ := enum P
  let μ : Delta0BinarySchema 0 := {
    code := .mem 1 0
    delta0 := by apply Formula.IsDelta0.mem }
  obtain_dep ⟨R,hR⟩ := rw_rel_exists_l kp μ ⟨Fin.elim0,fun _ => ω⟩ ω
  have edge i j : Rd_entry_d i j R ↔ M.mem i ω ∧ M.mem j ω ∧ M.mem i j := by
    refine hR.entry_l kp |>.trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    simp only [μ,schema_eval,Formula.satisfies_mem_iff]
    rfl
  have wf : Wf_rel_d ω R := by
    intro A _ h
    obtain_dep ⟨i,hi,least⟩ := KP.mem_minimal_exists_d kp h
    exact ⟨i,hi,fun j hj e => least j hj ((edge j i).mp e).2.2⟩
  have partition {E} (sub : M.MemberSubset E Q)
      (d : ∀ B, M.mem B Q → M.MemberSubset B S → ∃ a, M.mem a E ∧ M.MemberSubset a B) :
      ∃ W, M.MemberSubset W E ∧ Id_part_d D J S W := by
    obtain_dep ⟨α,f,oα,ff,fo⟩ := enum E
    exact id_part_of_enum_l kp sep power oα ff fo hQ hS sub d
  let ρ : Env M 7 := ⟨fun i => [ω,D,J,S,H,ν,t].get i,fun _ => ω⟩
  let φ : BinarySchema 8 := {
    code := closedₛ part_first_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 2) (.bound 1) .newest }
  have read G n W : φ.denote (ρ.push G) n W ↔ Part_first_d ω D J S H ν t G n W :=
    readₛ part_first_sat_l kp.1 (((ρ.push G).push n).push W) ..
  have total n G (hn : M.mem n ω) (fg : M.IsSetFunction I G)
      (_ : ∀ i, M.mem i ω → Rd_entry_d i n R → ∃ W, M.mem W P ∧ M.PairMember I i W G) :
      ∃ W, M.mem W P ∧ φ.denote (ρ.push G) n W := by
    obtain_dep ⟨E,eP,nE⟩ := hH.2.2 n hn
    have subE := (hP E).mp eP
    have d := dense n E hn nE
    have candidates : ∃ W, M.mem W P ∧ Part_next_d ω D J S H G n W := by
      have base {W} (p : Id_part_d D J S W) (s : M.MemberSubset W E) :
          M.mem W P ∧ (∀ V, Rd_entry_d n V H → M.MemberSubset W V) :=
        ⟨(hP W).mpr (fun a ha => (hQ a).mpr (p.2.1 a ha).1),
          fun V nV => hH.1.2 n E V nE nV ▸ s⟩
      by_cases h : ∃ i, M.mem i ω ∧ ∃ V,
          M.SuccessorOf n i ∧ Rd_entry_d i V G ∧ Id_part_d D J S V
      · obtain_dep ⟨i,hi,V,s,iv,p⟩ := h
        let ψ : UnarySchema 1 := { code := closedₛ Formula.existsMem (.bound 1) (Formula.subset (.bound 1) .newest) }
        let η : Env M 1 := ⟨fun _ => V,fun _ => V⟩
        obtain_dep ⟨C,hC⟩ := sep ψ η E
        have cut a : M.mem a C ↔ M.mem a E ∧ ∃ b, M.mem b V ∧ M.MemberSubset a b := by
          refine (hC a).trans (and_congr_right fun _ => ?_)
          simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_subset_iff]
          rfl
        have dC B (bQ : M.mem B Q) (bS : M.MemberSubset B S) :
            ∃ a, M.mem a C ∧ M.MemberSubset a B := by
          obtain_dep ⟨b,U,bV,uP,ub,uB⟩ := p.2.2.2 B ((hQ B).mp bQ) bS
          obtain_dep ⟨a,aE,au⟩ := d U ((hQ U).mpr uP) (fun x hx => bS x (uB x hx))
          exact ⟨a,(cut a).mpr ⟨aE,b,bV,fun x hx => ub x (au x hx)⟩,fun x hx => uB x (au x hx)⟩
        obtain_dep ⟨W,wC,pW⟩ := partition (fun a ha => subE a ((cut a).mp ha).1) dC
        obtain_dep ⟨wP,wE⟩ := base pW (fun a ha => ((cut a).mp (wC a ha)).1)
        refine ⟨W,wP,pW,wE,fun j _ U ⟨sj,ju,_⟩ b hb => ?_⟩
        have eq : i = j := Structure.SuccessorOf.predecessor_eq kp.1 (ow.mem hi) s sj
        subst j
        have eq := fg.2 i V U iv ju
        exact eq ▸ ((cut b).mp (wC b hb)).2
      · obtain_dep ⟨W,wE,p⟩ := partition subE d
        obtain_dep ⟨wP,wH⟩ := base p wE
        exact ⟨W,wP,p,wH,fun i hi V hV => (h ⟨i,hi,V,hV⟩).elim⟩
    let η : Env M 8 := ⟨fun i => [ω,D,J,S,H,t,G,n].get i,fun _ => ω⟩
    let χ : UnarySchema 8 := {
      code := closedₛ part_index_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
        (.bound 6) (.bound 7) (.bound 8) .newest }
    obtain_dep ⟨C,hC⟩ := sep χ η ν
    have index i : M.mem i C ↔ M.mem i ν ∧ ∃ W, Rd_entry_d i W t ∧ Part_next_d ω D J S H G n W :=
      (hC i).trans (and_congr_right fun _ => readₛ part_index_sat_l kp.1 (η.push i) ..)
    obtain_dep ⟨W,wP,wG⟩ := candidates
    obtain_dep ⟨i,hi,iw⟩ := onto W wP
    obtain_dep ⟨j,hj,least⟩ := oν.wellOrder.least C (fun a ha => ((index a).mp ha).1)
      ⟨i,(index i).mpr ⟨hi,W,iw,wG⟩⟩
    obtain_dep ⟨hjν,V,jv,vG⟩ := (index j).mp hj
    refine ⟨V,ft.output_mem_of_pairMember jv,(read G n V).mpr ⟨j,hjν,jv,vG,fun k kj U ku hu => ?_⟩⟩
    have hkν := oν.transitive j hjν k kj
    rcases least k ((index k).mpr ⟨hkν,U,ku,hu⟩) with eq | jk
    · exact oν.wellOrder.linear.irrefl j hjν ((kp.1.eq_of_same_members _ _ eq).symm ▸ kj)
    · exact oν.wellOrder.linear.irrefl j hjν (oν.wellOrder.linear.trans j hjν k hkν j hjν jk kj)
  have unique n G K W V (hn : M.mem n ω) (_ : M.IsSetFunction I G) (_ : M.IsSetFunction I K)
      (same : ∀ i A, M.mem i ω → Rd_entry_d i n R → (M.PairMember I i A G ↔ M.PairMember I i A K))
      (hw : φ.denote (ρ.push G) n W) (hv : φ.denote (ρ.push K) n V) : W = V := by
    have next A : Part_next_d ω D J S H G n A ↔ Part_next_d ω D J S H K n A := by
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
      refine forall_congr' fun hi => forall_congr' fun U => ?_
      exact ⟨fun h ⟨s,e,p⟩ => h ⟨s,(same i U hi ((edge i n).mpr ⟨hi,hn,s.predecessor_mem⟩)).mpr e,p⟩,
        fun h ⟨s,e,p⟩ => h ⟨s,(same i U hi ((edge i n).mpr ⟨hi,hn,s.predecessor_mem⟩)).mp e,p⟩⟩
    obtain_dep ⟨i,hi,iw,wG,mi⟩ := (read G n W).mp hw
    obtain_dep ⟨j,hj,jv,vK,mj⟩ := (read K n V).mp hv
    rcases oν.wellOrder.linear.compare i hi j hj with eq | ij | ji
    · exact ft.1.2 i W V iw ((kp.1.eq_of_same_members _ _ eq).symm ▸ jv)
    · exact (mj i ij W iw ((next W).mp wG)).elim
    · exact (mi j ji V jv ((next V).mpr vK)).elim
  obtain_dep ⟨Z,hZ⟩ := KP.kprod_exists_l kp ω P
  obtain_dep ⟨K,hK⟩ := power Z
  obtain_dep ⟨F,ff,step⟩ := wf_bounded_recursion_sep_l I total unique kp sep hZ hK wf
  have selected {n W} (e : Rd_entry_d n W F) : Part_next_d ω D J S H F n W := by
    obtain_dep ⟨_,_,_,h,_⟩ := (read F n W).mp (step n W e)
    exact h
  refine ⟨F,⟨(hQ S).mp hS,?_,?_,ff.1.2,fun _ _ _ e => (selected e).1,?_⟩,
    fun _ _ _ _ e d => (selected e).2.1 _ d⟩
  · intro p hp
    obtain_dep ⟨n,W,h⟩ := ff.1.1 p hp
    exact ⟨n,W,ff.input_mem_of_pairMember ⟨p,h,hp⟩,h⟩
  · intro n hn
    exact (ff.2.2 n hn).imp fun _ h => h.2
  · exact fun n m Wn Wm b hn s en em hb => (selected em).2.2 n hn Wn ⟨s,en,(selected en).1⟩ b hb

end YesMetaZFC.SetTheory.Ideal
