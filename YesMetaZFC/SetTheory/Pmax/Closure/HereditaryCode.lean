import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointTaskIndex
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.Hereditary

/-! # 遗传大小至多 Ω 的带根关系码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 以一个实际单射见证遗传大小至多 κ。 -/
set_predicate Cl_hsmall_d / cl_hsmall_m (κ x) in M using (kp_pair_l K), K.1 :=
  ⟪∃ V, Tc_d(x,V) ∧ Formula.satisfies_cardinalLessOrEqual_iff(V,κ)⟫

set_predicate Cl_hmark0_d / cl_hmark0_m (L F B i j) in M using (Extensional M) :=
  ⟪∃ p ∈ L, ∃ n ∈ B, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,n,F)⟫

theorem cl_hmark0_delta_l {m} (L F B i j : Term m) : (cl_hmark0_m L F B i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))

/-- 对角位给出载体，非对角位给出原关系，空序数行给出唯一指定根。 -/
set_predicate Cl_hread_d / cl_hread_m (κ z L F B D R r) in M using (Extensional M) :=
  ⟪D ⊆ κ ∧ (∀ i ∈ κ, i ∈ D ↔ Cl_hmark0_d(L,F,B,i,i)) ∧
    R ⊆ L ∧ (∀ p ∈ L, p ∈ R ↔ ∃ i ∈ D, ∃ j ∈ D,
      ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ kpair0_sat_l(p,i,j) ∧ Cl_hmark0_d(L,F,B,i,j)) ∧
    r ∈ D ∧ Cl_hmark0_d(L,F,B,z,r) ∧ (∀ i ∈ D, Cl_hmark0_d(L,F,B,z,i) →
      Formula.satisfies_extensionalEq_iff_eq(i,r))⟫

theorem cl_hread_delta_l {m} (κ z L F B D R r : Term m) : (cl_hread_m κ z L F B D R r).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.iff (.mem ..) (cl_hmark0_delta_l ..)))
    (.conj (.atom ..) (.conj (.forallMem _ (.iff (.mem ..) (.existsMem _ (.existsMem _
      (.conj (.neg (.atom ..)) (.conj (kpair0_delta_l ..) (cl_hmark0_delta_l ..)))))))
      (.conj (.mem ..) (.conj (cl_hmark0_delta_l ..) (.forallMem _ (.imp (cl_hmark0_delta_l ..) (.atom ..))))))))

/-- 不同模型里的实际方块使用同一个全局序数代码。 -/
theorem cl_hmark_square_l (Z : M.Models ZF) {κ B L F η L' F' η' : M.Domain}
    (h : Oc_square_d κ L η F) (h' : Oc_square_d κ L' η' F') {i j : M.Domain} :
    Cl_hmark0_d L F B i j ↔ Cl_hmark0_d L' F' B i j := by
  have move {L F η L' F' η' : M.Domain} (a : Oc_square_d κ L η F) (b : Oc_square_d κ L' η' F')
      (hit : Cl_hmark0_d L F B i j) : Cl_hmark0_d L' F' B i j := by
    obtain_dep ⟨p,pL,n,nB,pij,pn⟩ := hit
    have code := ((a.codes_l Z i j n).mpr ⟨p,pL,pij,pn⟩).1
    obtain_dep ⟨s,si,t,tj,tag⟩ := a.2.1.1 p pL
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pij
    obtain_dep ⟨q,qL,qij⟩ := b.2.1.2 s si t tj
    obtain_dep ⟨m,_,qm⟩ := b.2.2.2.1.2.1 q qL
    have eq := oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z ((b.codes_l Z s t m).mpr ⟨q,qL,qij,qm⟩).1 code
    exact_pack ⟨q,qL,n, nB,qij,eq ▸ qm⟩
  exact ⟨move h h',move h' h⟩

section Encode
variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem cl_hindex_l {ω κ z V : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (zero : ∀ x, ¬ M.mem x z) (size : M.CardinalLessOrEqual I V κ) :
    ∃ D F, M.MemberSubset D κ ∧ ¬ M.mem z D ∧ M.IsSetBijectionFromTo I F D V := by
  have lim := co_hartogs_omega_limit_l K hw hκ
  let φ : BinarySchema 0 := {code := closedₛ KP.succ0_m .newest (.bound 1)}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => z⟩
  have sat a b : φ.denote ρ a b ↔ M.SuccessorOf b a := readₛ KP.succ0_sat_l Z.1 ..
  have fits a b (aκ : M.mem a κ) (ab : M.SuccessorOf b a) : M.mem b κ := by
    obtain_dep ⟨t,tκ,at'⟩ := lim.2.2 a aκ
    have sub : M.MemberSubset b t := fun i ib => ((ab i).mp ib).elim
      ((lim.1.mem tκ).transitive a at' i) (fun h => (Z.1.eq_of_same_members i a h).symm ▸ at')
    exact ordinal_down_l K (KP.successor_isOrdinal K (lim.1.mem aκ) ab) lim.1 sub tκ
  obtain_dep ⟨S,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := κ) (target := κ)
    (fun a _ => (KP.exists_successor K a).imp fun b h => (sat a b).mpr h)
    (fun a _ b c hb hc => Structure.SuccessorOf.eq Z.1 ((sat a b).mp hb) ((sat a c).mp hc))
    (fun a b ha h => fits a b ha ((sat a b).mp h))
  have injective : M.IsSetInjective I S := by
    intro a b s as bs
    have sa := (sat a s).mp ((read a s).mp as).2
    have sb := (sat b s).mp ((read b s).mp bs).2
    have sκ := fn.output_mem_of_pairMember as
    have os := lim.1.mem sκ
    rcases os.wellOrder.linear.compare a sa.predecessor_mem b sb.predecessor_mem with same | ab | ba
    · exact Z.1.eq_of_same_members a b same
    · rcases (sa b).mp sb.predecessor_mem with ba | eq
      · exact (KP.mem_irrefl_d K a ((os.mem sa.predecessor_mem).transitive b ba a ab)).elim
      · exact (KP.mem_irrefl_d K a (Z.1.eq_of_same_members b a eq ▸ ab)).elim
    · rcases (sb a).mp sa.predecessor_mem with ab | eq
      · exact (KP.mem_irrefl_d K b ((os.mem sb.predecessor_mem).transitive a ab b ba)).elim
      · exact (KP.mem_irrefl_d K b (Z.1.eq_of_same_members a b eq ▸ ba)).elim
  obtain_dep ⟨f,hf⟩ := size
  obtain_dep ⟨g,gf,comp⟩ := ZF.exists_compositionFunction Z I hf.1 fn
  have hg : M.IsSetInjectionFromTo I g V κ := ⟨gf,fun a b n an bn => by
    obtain_dep ⟨_,i,ai,in'⟩ := (comp a n).mp an
    obtain_dep ⟨_,j,bj,jn⟩ := (comp b n).mp bn
    exact hf.2 a b i ai ((injective i j n in' jn).symm ▸ bj)⟩
  obtain_dep ⟨D,range⟩ := ZF.exists_range_of_setFunction Z I hg.1.1 hg.1.2.1
  have sub : M.MemberSubset D κ := fun n hn => by
    obtain_dep ⟨v,vn⟩ := (range n).mp hn
    exact hg.1.output_mem_of_pairMember vn
  have no : ¬ M.mem z D := by
    intro h
    obtain_dep ⟨v,vz⟩ := (range z).mp h
    obtain_dep ⟨_,n,_,nz⟩ := (comp v z).mp vz
    exact zero n ((sat n z).mp ((read n z).mp nz).2).predecessor_mem
  have bij : M.IsSetBijectionFromTo I g V D := ⟨⟨⟨hg.1.1,hg.1.2.1,
    fun v hv => (hg.1.2.2 v hv).imp fun n hn => ⟨(range n).mpr ⟨v,hn.2⟩,hn.2⟩⟩,hg.2⟩,
    fun n hn => by
      obtain_dep ⟨v,vn⟩ := (range n).mp hn
      exact ⟨v,hg.1.input_mem_of_pairMember vn,vn⟩⟩
  obtain_dep ⟨F,hF⟩ := ZF.exists_inverseBijection Z I bij
  exact ⟨D,F,sub,no,hF⟩

private set_predicate Cl_hedge0_d / cl_hedge0_m (V f i j) in M using (Extensional M) :=
  ⟪∃ a ∈ V, ∃ b ∈ V, rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(j,b,f) ∧ a ∈ b⟫

private set_predicate Cl_hbit0_d / cl_hbit0_m (L F D R z r n) in M using (Extensional M) :=
  ⟪∃ p ∈ L, rd_entry0_sat_l(p,n,F) ∧ (p ∈ R ∨ (∃ i ∈ D, kpair0_sat_l(p,i,i)) ∨ kpair0_sat_l(p,z,r))⟫

/-- 一个 Ω 子集同时编码传递闭包的载体、实际成员关系和指定根。 -/
theorem cl_hsmall_encode_l {ω κ z x : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (zero : ∀ a, ¬ M.mem a z) (small : Cl_hsmall_d K κ x) :
    ∃ B L η F D R r V f, M.MemberSubset B κ ∧ Oc_square_d κ L η F ∧ Cl_hread_d κ z L F B D R r ∧
      Wc_iso_d D R V f ∧ Rd_entry_d r x f ∧ Tc_d x V := by
  obtain_dep ⟨V,tc,size⟩ := small
  obtain_dep ⟨D,f,sub,no,bij⟩ := cl_hindex_l Z hw hκ zero size
  obtain_dep ⟨r,rD,rx⟩ := bij.2 x tc.2.1
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ cl_hedge0_m (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => f),fun _ => V⟩
  obtain_dep ⟨R,read⟩ := rw_rel_exists_l K φ ρ D
  have val i j : φ.toBinarySchema.denote ρ i j ↔ Cl_hedge0_d V f i j := readₛ cl_hedge0_sat_l (hE := Z.1) ..
  have edge i j : Rd_entry_d i j R ↔ M.mem i D ∧ M.mem j D ∧ Cl_hedge0_d V f i j :=
    (read.entry_l K).trans (and_congr_right fun _ => and_congr_right fun _ => val i j)
  have iso : Wc_iso_d D R V f := by
    refine ⟨tc.1,fn0_of_function_l K bij.1.1,bij.2,fun i _ j _ a _ => bij.1.2 i j a,?_⟩
    intro i iD j jD a aV b bV ia jb
    refine ⟨fun ij => ?_,fun ab => (edge i j).mpr ⟨iD,jD,a,aV,b,bV,ia,jb,ab⟩⟩
    obtain_dep ⟨s,_,t,_,is,jt,st⟩ := ((edge i j).mp ij).2.2
    exact bij.1.1.1.2 i s a is ia ▸ bij.1.1.1.2 j t b jt jb ▸ st
  obtain_dep ⟨L,η,F,sq,bound,fL⟩ := co_ad_task_square_l Z K (ZF.separates_l Z) id
    (fun _ _ h => h) (fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨a,h,eq⟩ => eq ▸ h⟩) hw hw hκ
  have zκ := hκ.1.empty_mem_of_nonempty K (co_hartogs_omega_limit_l K hw hκ).2.1 zero
  have rκ := sub r rD
  let ψ : UnarySchema 6 := {
    code := closedₛ cl_hbit0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest }
  let σ : Env M 6 := ⟨fun i => [L,F,D,R,z,r].get i,fun _ => z⟩
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z ψ σ κ
  have bits n : M.mem n B ↔ M.mem n κ ∧ Cl_hbit0_d L F D R z r n :=
    (sep n).trans (and_congr_right fun _ => readₛ cl_hbit0_sat_l (hE := Z.1) ..)
  have mark {i j p} (pL : M.mem p L) (pij : KPair_d M p i j) :
      Cl_hmark0_d L F B i j ↔ M.mem p R ∨ (i = j ∧ M.mem i D) ∨ (i = z ∧ j = r) := by
    constructor
    · rintro ⟨q,_,n,nB,qij,qn⟩
      obtain_dep ⟨t,tL,tn,hit⟩ := ((bits n).mp nB).2
      have eq := (I).unique qij pij
      subst q
      have eq := fL.1.2 t p n tn qn
      subst t
      rcases hit with pR | ⟨a,aD,tag⟩ | tag
      · exact .inl pR
      · obtain ⟨rfl,rfl⟩ := (I).injective pij tag
        exact .inr (.inl ⟨rfl,aD⟩)
      · exact .inr (.inr ((I).injective pij tag))
    · intro hit
      obtain_dep ⟨n,nη,pn⟩ := fL.1.1.2.2 p pL
      have hn : Cl_hbit0_d L F D R z r n := by
        refine ⟨p,pL,pn,?_⟩
        rcases hit with pR | ⟨rfl,iD⟩ | ⟨rfl,rfl⟩
        · exact .inl pR
        · exact .inr (.inl ⟨_,iD,pij⟩)
        · exact .inr (.inr pij)
      exact_pack ⟨p,pL,n,(bits n).mpr ⟨bound n nη,hn⟩,pij,pn⟩
  have rL : M.MemberSubset R L := fun p pR => by
    obtain_dep ⟨i,iD,j,jD,tag,_⟩ := (read p).mp pR
    obtain_dep ⟨q,qL,pair⟩ := sq.2.1.2 i (sub i iD) j (sub j jD)
    exact (I).unique pair tag ▸ qL
  have irrefl i (ii : Rd_entry_d i i R) : False := by
    obtain_dep ⟨iD,_,a,aV,b,bV,ia,ib,ab⟩ := (edge i i).mp ii
    exact KP.mem_irrefl_d K b (bij.1.1.1.2 i a b ia ib ▸ ab)
  refine_pack ⟨B,L,η,F,D,R,r,V,f,fun n hn => ((bits n).mp hn).1,sq,⟨sub,?_,rL,?_,rD,?_,?_⟩,iso,rx,tc⟩
  · intro i iκ
    obtain_dep ⟨p,pL,tag⟩ := sq.2.1.2 i iκ i iκ
    refine ⟨fun iD => (mark pL tag).mpr (.inr (.inl ⟨rfl,iD⟩)),fun hit => ?_⟩
    rcases (mark pL tag).mp hit with pR | ⟨_,iD⟩ | ⟨iz,ir⟩
    · exact (irrefl i ⟨p,tag,pR⟩).elim
    · exact iD
    · exact (no ((ir.symm.trans iz) ▸ rD)).elim
  · intro p pL
    refine ⟨fun hp => ?_,fun ⟨i,iD,j,jD,ne,tag,hit⟩ => ?_⟩
    · obtain_dep ⟨i,iD,j,jD,tag,_⟩ := (read p).mp hp
      have ne : i ≠ j := by
        rintro rfl
        exact irrefl i ⟨p,tag,hp⟩
      exact_pack ⟨i,iD,j,jD,ne,tag,(mark pL tag).mpr (.inl hp)⟩
    · rcases (mark pL tag).mp hit with pR | ⟨eq,_⟩ | ⟨eq,_⟩
      · exact pR
      · exact (ne eq).elim
      · exact (no (eq ▸ iD)).elim
  · obtain_dep ⟨p,pL,tag⟩ := sq.2.1.2 z zκ r rκ
    exact (mark pL tag).mpr (.inr (.inr ⟨rfl,rfl⟩))
  · intro i iD hit
    obtain_dep ⟨p,pL,tag⟩ := sq.2.1.2 z zκ i (sub i iD)
    rcases (mark pL tag).mp hit with pR | ⟨eq,_⟩ | ⟨_,eq⟩
    · exact (no ((read.bounded_l.entry_l ⟨p,tag,pR⟩).1)).elim
    · exact (no (eq.symm ▸ iD)).elim
    · exact eq

end Encode
end YesMetaZFC.SetTheory.Pmax
