import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointPrefix
import YesMetaZFC.SetTheory.Card.FiniteAdmissible
import YesMetaZFC.Model.Forcing.CCC.Basic

/-! # 几乎不交编码的实际有限条件偏序 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Co_code_cond_d / co_code_cond_m (ω κ B s F) in M using (kp_pair_l K), K.1 :=
  ⟪s ⊆ ω ∧ Finite_d(ω,s) ∧ (∀ i ∈ F, i ∈ κ ∧ i ∉ B) ∧ Finite_d(ω,F)⟫

set_predicate Co_code_avoid_d / co_code_avoid_m (Y Z F m) in M :=
  ⟪∀ i ∈ F, ∀ z ∈ Y, rd_entry0_sat_l(i,z,Z) → m ∉ z⟫

set_predicate Co_code_extend_d / co_code_extend_m (Y Z t H s F) in M :=
  ⟪t ⊆ s ∧ H ⊆ F ∧ ∀ m ∈ s, m ∉ t → Co_code_avoid_d(Y,Z,H,m)⟫

theorem co_code_extend_delta_l {n} (Y Z t H s F : Term n) : (co_code_extend_m Y Z t H s F).IsDelta0 :=
  .conj (.atom ..) (.conj (.atom ..) (.forallMem _ (.imp (.neg (.mem ..))
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (.mem ..))))))))

structure Co_code_poset_d (K : M.Models KP) (ω κ B Y Z P R : M.Domain) : Prop where
  point : ∀ p, M.mem p P ↔ ∃ s F, KPair_d M p s F ∧ Co_code_cond_d K ω κ B s F
  edge : ∀ {p q s F t H}, M.mem p P → M.mem q P → KPair_d M p s F → KPair_d M q t H →
    (Rd_entry_d p q R ↔ Co_code_extend_d Y Z t H s F)
  order : Cond_order_d M P R P
  inhabited : ∃ p, M.mem p P

/-- 原有限条件与顺序都是 KP 乘积中的实际分离集。一个相对 P(κ) 已足够。 -/
theorem co_code_poset_l (K : M.Models KP) (sep : Sep_schema_d M) {ω κ B V Y Z : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.MemberSubset ω κ) (pow : M.IsPowerSetOf V κ) :
    ∃ P R, Co_code_poset_d K ω κ B Y Z P R := by
  let I := kp_pair_l K
  obtain_dep ⟨W,pr⟩ := KP.kprod_exists_l K V V
  let φ : UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 5)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (co_code_cond_m (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest))) }
  let ρ : Env M 4 := ⟨fun i => [ω,κ,B,V].get i,fun _ => V⟩
  have sat p : φ.denote ρ p ↔ ∃ s, M.mem s V ∧ ∃ F, M.mem F V ∧ KPair_d M p s F ∧ Co_code_cond_d K ω κ B s F := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l K.1,co_code_cond_sat_l K]
    rfl
  obtain_dep ⟨P,hP⟩ := sep φ ρ W
  have point p : M.mem p P ↔ ∃ s F, KPair_d M p s F ∧ Co_code_cond_d K ω κ B s F := by
    refine (hP p).trans ⟨?_,?_⟩
    · intro h
      obtain_dep ⟨s,_,F,_,tag,c⟩ := (sat p).mp h.2
      exact ⟨s,F,tag,c⟩
    · rintro ⟨s,F,tag,c⟩
      have sV := (pow s).mpr (fun a as => wκ a (c.1 a as))
      have fV := (pow F).mpr (fun i iF => (c.2.2.1 i iF).1)
      exact ⟨(pr p).mpr ⟨s,sV,F,fV,tag⟩,(sat p).mpr ⟨s,sV,F,fV,tag,c⟩⟩
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 5) (Formula.existsMem (.bound 6)
      (Formula.existsMem (.bound 7) (.conj (kpair0_m (.bound 5) (.bound 3) (.bound 2))
        (.conj (kpair0_m (.bound 4) (.bound 1) .newest)
          (co_code_extend_m (.bound 6) (.bound 7) (.bound 1) .newest (.bound 3) (.bound 2)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (co_code_extend_delta_l ..)))))) }
  let τ : Env M 3 := ⟨fun i => [Y,Z,V].get i,fun _ => V⟩
  have rel p q : ψ.toBinarySchema.denote τ p q ↔
      ∃ s, M.mem s V ∧ ∃ F, M.mem F V ∧ ∃ t, M.mem t V ∧ ∃ H, M.mem H V ∧
        KPair_d M p s F ∧ KPair_d M q t H ∧ Co_code_extend_d Y Z t H s F := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l K.1,co_code_extend_sat_l (hE := K.1)]
    rfl
  obtain_dep ⟨R,hR⟩ := rw_rel_exists_l K ψ τ P
  have edge {p q s F t H} (hp : M.mem p P) (hq : M.mem q P)
      (tag : KPair_d M p s F) (tag' : KPair_d M q t H) :
      Rd_entry_d p q R ↔ Co_code_extend_d Y Z t H s F := by
    refine (hR.entry_l K).trans ⟨?_,?_⟩
    · rintro ⟨_,_,h⟩
      obtain_dep ⟨s',_,F',_,t',_,H',_,a,b,ext⟩ := (rel p q).mp h
      obtain ⟨rfl,rfl⟩ := I.injective tag a
      obtain ⟨rfl,rfl⟩ := I.injective tag' b
      exact ext
    · intro h
      obtain_dep ⟨s',F',a,c⟩ := (point p).mp hp
      obtain_dep ⟨t',H',b,d⟩ := (point q).mp hq
      obtain ⟨rfl,rfl⟩ := I.injective tag a
      obtain ⟨rfl,rfl⟩ := I.injective tag' b
      exact ⟨hp,hq,(rel p q).mpr ⟨s,(pow s).mpr (fun n ns => wκ n (c.1 n ns)),F,
        (pow F).mpr (fun i iF => (c.2.2.1 i iF).1),t,(pow t).mpr (fun n nt => wκ n (d.1 n nt)),
        H,(pow H).mpr (fun i iH => (d.2.2.1 i iH).1),tag,tag',h⟩⟩
  refine_pack ⟨P,R,point,@edge,⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain_dep ⟨s,F,tag,_⟩ := (point p).mp hp
    exact (edge hp hp tag tag).mpr ⟨fun _ h => h,fun _ h => h,fun _ h no => (no h).elim⟩
  · intro p q r hp hq hr pq qr
    obtain_dep ⟨s,F,a,_⟩ := (point p).mp hp
    obtain_dep ⟨t,H,b,_⟩ := (point q).mp hq
    obtain_dep ⟨u,J,c,_⟩ := (point r).mp hr
    obtain_dep ⟨ts,HF,h⟩ := (edge hp hq a b).mp pq
    obtain_dep ⟨ut,JH,g⟩ := (edge hq hr b c).mp qr
    refine (edge hp hr a c).mpr ⟨fun i hi => ts i (ut i hi),fun i hi => HF i (JH i hi),?_⟩
    intro m ms nu i iJ z zY iz
    classical
    by_cases mt : M.mem m t
    · exact g m mt nu i iJ z zY iz
    · exact h m ms mt i (JH i iJ) z zY iz
  · intro p _ pP
    exact (KP.mem_irrefl_d K P ((hR.entry_l K).mp pP).2.1).elim
  · obtain_dep ⟨s,s0⟩ := KP.exists_empty K
    obtain_dep ⟨p,tag⟩ := I.total s s
    have f := kp_finite_empty_l K hw s0
    exact ⟨p,(point p).mpr ⟨s,s,tag,fun n ns => (s0 n ns).elim,f,fun i hi => (s0 i hi).elim,f⟩⟩

end YesMetaZFC.SetTheory.Pmax
