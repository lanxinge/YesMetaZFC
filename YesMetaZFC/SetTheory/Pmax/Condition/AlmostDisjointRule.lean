import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointDiagonal
import YesMetaZFC.SetTheory.InnerModel.Relative.OrderedMinimumCertificate
import YesMetaZFC.SetTheory.InnerModel.Recursion.OrdinalPrefix

/-! # 规范几乎不交族的部分 Σ₁ 递归规则 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

private theorem co_ad_least0_sat_l (K : M.Models KP) {n} (ρ : Env M n) (ω F S s r W : Term n) :
    Formula.satisfies ρ (ja_order_least0_m co_ad_next_s (Fin.cases F (fun _ => ω)) S s r W) ↔
      Ja_order_least0_d co_ad_next_s
        ⟨Fin.cases (F.eval ρ) (fun _ => ω.eval ρ),ρ.free⟩ (S.eval ρ) (s.eval ρ) (r.eval ρ) (W.eval ρ) := by
  rw [ja_order_least0_sat_l co_ad_next_s K]
  have env : (fun i : Fin 2 => (Fin.cases (motive := fun _ : Fin 2 => Term n) F (fun _ => ω) i).eval ρ) =
      Fin.cases (F.eval ρ) (fun _ : Fin 1 => ω.eval ρ) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [env]

def co_ad_step0_m {n} (S s ω κ B G r W : Term n) : Formula 1 n :=
  Formula.existsMem W <| Formula.existsMem W.weaken <|
  .conj (.mem (.bound 1) κ.weaken.weaken) <| .conj (KP.ord0_m (.bound 1)) <|
  .conj (fn0_m (.bound 1) .newest G.weaken.weaken) <|
  .conj (rd_graph_m .range G.weaken.weaken G.weaken.weaken G.weaken.weaken .newest) <|
  .disj (.conj (.mem (.bound 1) ω.weaken.weaken) (rd_entry0_m (.bound 1) r.weaken.weaken B.weaken.weaken))
    (.conj (.neg (.mem (.bound 1) ω.weaken.weaken))
      (ja_order_least0_m co_ad_next_s (Fin.cases .newest (fun _ => ω.weaken.weaken)) S.weaken.weaken
        s.weaken.weaken r.weaken.weaken W.weaken.weaken))

def Co_ad_step0_d (S s ω κ B G r W : M.Domain) : Prop :=
  ∃ i, M.mem i W ∧ ∃ F, M.mem F W ∧ M.mem i κ ∧ M.IsOrdinal i ∧ Fn0_d i F G ∧ Rd_fun_d .range G G G F ∧
    ((M.mem i ω ∧ Rd_entry_d i r B) ∨
      (¬ M.mem i ω ∧ Ja_order_least0_d co_ad_next_s (co_ad_env_l ω F) S s r W))

theorem co_ad_step0_delta_l {n} (S s ω κ B G r W : Term n) : (co_ad_step0_m S s ω κ B G r W).IsDelta0 := by
  unfold co_ad_step0_m
  exact .existsMem _ <| .existsMem _ <| .conj (.mem ..) <| .conj (KP.ord0_delta_l _) <| .conj (fn0_delta_l ..) <|
    .conj (rd_graph_delta_l ..) <| .disj (.conj (.mem ..) (rd_entry0_delta_l ..))
      (.conj (.neg (.mem ..)) (ja_order_least0_delta_l ..))

def co_ad_step_s : S1_binary 5 :=
  let p : Formula 1 8 := co_ad_step0_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
    (.bound 2) (.bound 1) .newest
  have c : p.FreeClosed := by
    simp -implicitDefEqProofs [p, co_ad_step0_m, Definitional.Formula.FreeClosed,
      ja_order_least0_m_freeClosed, Fin.forall_fin_succ]
  { matrix := {
    code := closedₛ[c] p
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact co_ad_step0_delta_l .. } }

def co_ad_step_env_l (S s ω κ B : M.Domain) : Env M 5 := ⟨fun i => [S,s,ω,κ,B].get i,fun _ => ω⟩

theorem co_ad_step_sat_l (K : M.Models KP) (S s ω κ B G r : M.Domain) :
    co_ad_step_s.schema.denote (co_ad_step_env_l S s ω κ B) G r ↔
    ∃ i F, M.mem i κ ∧ M.IsOrdinal i ∧ Fn0_d i F G ∧ Rd_fun_d .range G G G F ∧
      ((M.mem i ω ∧ Rd_entry_d i r B) ∨
        (¬ M.mem i ω ∧ Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r)) := by
  rw [S1_binary.sat_l]
  have read W : co_ad_step_s.matrix.toUnarySchema.denote (((co_ad_step_env_l S s ω κ B).push G).push r) W ↔
      Co_ad_step0_d S s ω κ B G r W := by
    simp only [schema_read, co_ad_step_s,co_ad_step0_m,Co_ad_step0_d,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,KP.ord0_sat_l K,
      fn0_sat_l K.1,rd_graph_sat_l K,rd_entry0_sat_l K.1,co_ad_least0_sat_l K,Definitional.Term.eval_weaken]
    rfl
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨i,_,F,_,iκ,ord,fn,range,mode⟩ := (read W).mp h
    refine ⟨i,F,iκ,ord,fn,range,mode.imp id (fun ⟨n,p⟩ => ⟨n,?_⟩)⟩
    exact (ja_order_least0_iff_l K co_ad_next_s (co_ad_env_l ω F)).mpr ⟨W,p⟩
  · rintro ⟨i,F,iκ,ord,fn,range,mode⟩
    rcases mode with base | ⟨n,p⟩
    · obtain ⟨W,h⟩ := KP.exists_pair K i F
      exact ⟨W,(read W).mpr ⟨i,(h i).mpr (.inl rfl),F,(h F).mpr (.inr rfl),iκ,ord,fn,range,.inl base⟩⟩
    · obtain ⟨T,h⟩ := (ja_order_least0_iff_l K co_ad_next_s (co_ad_env_l ω F)).mp p
      obtain ⟨P,pa⟩ := KP.exists_pair K i F
      obtain ⟨W,un⟩ := KP.exists_unionOfTwo K P T
      have lift (p : Ja_order_least0_d co_ad_next_s (co_ad_env_l ω F) S s r T) :
          Ja_order_least0_d co_ad_next_s (co_ad_env_l ω F) S s r W := by
        obtain ⟨cand,a,aT,b,bT,U,uT,R,rT,q,qT,V,vT,J,jT,data⟩ := p
        have inc x (hx : M.mem x T) := (un x).mpr (.inr hx)
        exact ⟨cand,a,inc a aT,b,inc b bT,U,inc U uT,R,inc R rT,q,inc q qT,V,inc V vT,J,inc J jT,data⟩
      exact ⟨W,(read W).mpr ⟨i,(un i).mpr (.inl ((pa i).mpr (.inl rfl))),F,(un F).mpr (.inl ((pa F).mpr (.inr rfl))),
        iκ,ord,fn,range,.inr ⟨n,lift h⟩⟩⟩

theorem co_ad_step_unique_l (K : M.Models KPi) (wf : WellFounded M.mem) {S O s ω κ B : M.Domain}
    (seed : KPair_d M s S O) (tr : M.TransitiveSet S)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O S) (bound : Rw_bound_d S O)
    (base : M.IsSetFunction (kp_pair_l (KPi.models_iff_l.mp K).1) B) :
    ∀ G r u, co_ad_step_s.schema.denote (co_ad_step_env_l S s ω κ B) G r →
      co_ad_step_s.schema.denote (co_ad_step_env_l S s ω κ B) G u → r = u := by
  let kp := (KPi.models_iff_l.mp K).1
  intro G r u hr hu
  obtain ⟨i,F,_,_,fn,range,a⟩ := (co_ad_step_sat_l kp ..).mp hr
  obtain ⟨j,H,_,_,gn,ran,b⟩ := (co_ad_step_sat_l kp ..).mp hu
  have ij := fn.domain_eq_l kp.1 gn
  have FH := rd_fun_unique_l kp.1 range ran
  subst j H
  rcases a with ⟨hw,ar⟩ | ⟨hw,ar⟩ <;> rcases b with ⟨hw',bu⟩ | ⟨hw',bu⟩
  · exact base.2 i r u ar bu
  · exact (hw' hw).elim
  · exact (hw hw').elim
  · exact ja_order_least_unique_l K wf seed tr wo bound ar bu

end YesMetaZFC.SetTheory.Pmax
