import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementSound

/-! # 把全部候选标签组装为同一棵地面互补树的枝 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Rq_chart_ord_d / rq_chart_ord_m (J U δ) in M :=
  ⟪∃ c X G q, rd_entry0_sat_l(U,c,J) ∧ Rd_quad_d(c,X,G,δ,q)⟫

/-- 字母表取 θ 与规范商序型的并。它在选取任意实数以前固定。 -/
theorem rq_label_alphabet_l (CM : M.Models ZFC) {ω P θ U_t C J : M.Domain}
    (oθ : M.IsOrdinal θ) (charts : Rq_pool_quotients_d Z ω P θ U_t C J) :
    ∃ Λ, M.IsOrdinal Λ ∧ M.MemberSubset θ Λ ∧
      ∀ U a, Rq_label_bound_d J U a → M.mem a Λ := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 1 := ⟨fun _ => J,fun _ => J⟩
  let φ : BinarySchema 1 := {code := closedₛ rq_chart_ord_m (.bound 2) (.bound 1) .newest}
  have sat U δ : φ.denote ρ U δ ↔ Rq_chart_ord_d J U δ := readₛ rq_chart_ord_sat_l Z.1 ..
  obtain ⟨C',D,df,law⟩ := ZFC.collect_choice_l I CM φ ρ U_t (fun U u_t => by
    obtain ⟨c,_,uc⟩ := charts.function.2.1 U u_t
    obtain ⟨n,X,G,δ,q,_,code,_,_,_⟩ := charts.row U c uc
    exact ⟨δ,(sat U δ).mpr ⟨c,X,G,q,uc,code⟩⟩)
  obtain ⟨E,range⟩ := ZF.exists_range_of_setFunction Z I df.1 df.2.1
  obtain ⟨A,ins⟩ := KP.exists_insert kp E θ
  obtain ⟨Λ,un⟩ := KP.exists_union kp A
  have ord : M.IsOrdinal Λ := Structure.IsOrdinal.of_union kp un (fun δ hd => by
    rcases (ins δ).mp hd with dE | eq
    · obtain ⟨U,ud⟩ := (range δ).mp dE
      obtain ⟨c,X,G,q,uc,code⟩ := (sat U δ).mp (law U δ ud)
      obtain ⟨n,Y,H,γ,r,_,code',_,_,h⟩ := charts.row U c uc
      exact (code.unique_l code').2.2.1.symm ▸ h.ordinal
    · exact eq.symm ▸ oθ)
  refine ⟨Λ,ord,fun a h => (un a).mpr ⟨θ,(ins θ).mpr (.inr rfl),h⟩,fun U a h => ?_⟩
  obtain ⟨c,X,G,δ,q,uc,code,aδ⟩ := h
  have u_t := (charts.function.bound_l uc).1
  obtain ⟨γ,_,ug⟩ := df.2.2 U u_t
  obtain ⟨d,Y,H,r,ud,code'⟩ := (sat U γ).mp (law U γ ug)
  have e := (fn0_function_l kp charts.function).1.2 U c d uc ud
  subst d
  exact (un a).mpr ⟨γ,(ins γ).mpr (.inl ((range γ).mpr ⟨U,ug⟩)),(code.unique_l code').2.2.1 ▸ aδ⟩

private set_predicate Rq_numbered_row_d / rq_numbered_row_m (e A i a) in M :=
  ⟪∃ t, rd_entry0_sat_l(t,i,e) ∧ rd_entry0_sat_l(t,a,A)⟫

private set_predicate Rq_numbered_fill_d / rq_numbered_fill_m (e A z i a) in M using Z.1 :=
  ⟪Rq_numbered_row_d(e,A,i,a) ∨ (Formula.satisfies_extensionalEq_iff_eq(a,z) ∧
    ¬ ∃ b, Rq_numbered_row_d(e,A,i,b))⟫

/-- 用编号把标签图写入实际 ω 列。未使用的编号统一填已有的序数字母。 -/
theorem rq_numbered_labels_l {ω P Q T U_t L e θ J Λ x K₀ S A z : M.Domain}
    (hw : M.IsOmega ω) (ei : M.IsSetInjectionFromTo I e L ω) (zΛ : M.mem z Λ)
    (d : ∀ t, M.mem t K₀ ↔ (∃ m, M.mem m ω ∧ Fn0_d m U_t t) ∧
      Rq_candidate_d ω P Q T x t ∧ ∃ v, M.mem v t)
    (labels : Rq_common_labels_d U_t θ K₀ J S A)
    (bound : ∀ U a, Rq_label_bound_d J U a → M.mem a Λ) :
    ∃ f, Fn0_d ω Λ f ∧ Rq_checks_d ω P Q T U_t e θ J ω x f := by
  classical
  let kp := ZF.modelsKP Z

  have rank {t a} (ta : Rd_entry_d t a A) : M.mem a Λ := by
    obtain ⟨⟨m,mw,ft⟩,_,v,vt⟩ := (d t).mp (labels.function.bound_l ta).1
    have tf := fn0_function_l kp ft
    obtain ⟨i,U,pr⟩ := tf.1.1 v vt
    have im := tf.input_mem_of_pairMember ⟨v,pr,vt⟩
    obtain ⟨n,_,s⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ⟨i,im⟩
    obtain ⟨U,_,nU⟩ := ft.2.1 n s.predecessor_mem
    exact bound U a (labels.labels t a n m U ta ft s nU)
  let ρ : Env M 3 := ⟨fun i => [z,A,e].get i,fun _ => z⟩
  let φ : BinarySchema 3 := {code := closedₛ rq_numbered_fill_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i a : φ.denote ρ i a ↔ Rq_numbered_fill_d e A z i a := readₛ rq_numbered_fill_sat_l Z ..
  have uniq {i a b} (ha : Rq_numbered_row_d e A i a) (hb : Rq_numbered_row_d e A i b) : a = b := by
    obtain ⟨t,ti,ta⟩ := ha
    obtain ⟨s,si,sb⟩ := hb
    have e := ei.2 t s i ti si
    exact (fn0_function_l kp labels.function).1.2 t a b ta (e.symm ▸ sb)
  obtain ⟨f,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := Λ)
    (fun i iw => by
      by_cases h : ∃ a, Rq_numbered_row_d e A i a
      · obtain ⟨a,ia⟩ := h
        exact ⟨a,(sat i a).mpr (.inl ia)⟩
      · exact ⟨z,(sat i z).mpr (.inr ⟨rfl,h⟩)⟩)
    (fun i iw a b ia ib => by
      rcases (sat i a).mp ia with ra | ⟨rfl,na⟩
      · exact ((sat i b).mp ib).elim (uniq ra) (fun h => (h.2 ⟨a,ra⟩).elim)
      · exact ((sat i b).mp ib).elim (fun rb => (na ⟨b,rb⟩).elim) (fun h => h.1.symm))
    (fun i a iw ia => ((sat i a).mp ia).elim (fun ⟨t,_,ta⟩ => rank ta) (fun h => h.1.symm ▸ zΛ))
  have label {t i a} (ti : Rd_entry_d t i e) (lt : M.mem t K₀) (ia : Rd_entry_d i a f) :
      Rd_entry_d t a A := by
    obtain ⟨b,_,tb⟩ := labels.function.2.1 t lt
    have hb : Rq_numbered_row_d e A i b := ⟨t,ti,tb⟩
    have ha := (sat i a).mp ((read i a).mp ia).2
    exact ha.elim (fun ha => uniq hb ha ▸ tb) (fun h => (h.2 ⟨b,hb⟩).elim)
  have line {t n U i a} (r : Rq_ready_d ω P Q T U_t e ω x t n U i) (ia : Rd_entry_d i a f) :
      ∃ m, Fn0_d m U_t t ∧ M.SuccessorOf m n ∧ Rd_entry_d n U t ∧ Rd_entry_d t a A := by
    obtain ⟨iw,ti,m,mw,s,ft,nU,c⟩ := r
    have ne : ∃ v, M.mem v t := nU.elim fun v h => ⟨v,h.2⟩
    exact ⟨m,ft,s,nU,label ti ((d t).mpr ⟨⟨m,mw,ft⟩,c,ne⟩) ia⟩
  refine ⟨f,fn0_of_function_l kp ff,?_,?_⟩
  · intro t n U i r a ia
    obtain ⟨m,ft,s,nU,ta⟩ := line r ia
    exact labels.labels t a n m U ta ft s nU
  · intro t t' n m U V i j r r' s tt a b ia jb
    obtain ⟨l,ft,b₀,nU,ta⟩ := line r ia
    obtain ⟨k,ft',b₁,mV,tb⟩ := line r' jb
    exact labels.step t t' a b n m l k U V ta tb ft ft' b₀ b₁ nU mV tt s.predecessor_mem

structure Rq_complement_budget_d (ω P U_t κ θ Λ J' : M.Domain) : Prop where
  cardinal : M.IsCardinal I θ
  above : M.mem κ θ
  words : ∃ Y H β, M.IsCartesianProduct I Y U_t P ∧ Fseq_space_d I ω Y H ∧
    M.mem β θ ∧ M.CardinalLessOrEqual I H β
  alphabet : M.MemberSubset θ Λ
  labels : ∀ U a, Rq_label_bound_d J' U a → M.mem a Λ

/-- 对一份固定的规范商表，完整标签图恰好见证原测度投影失败。 -/
theorem rq_checks_exact_l (CM : M.Models ZFC) {ω P Q T U_t W τ κ Y H θ C J L e Λ x z : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ) (wκ : M.mem ω κ) (pool : Rq_complete_pool_d ω P κ U_t)
    (pair : M.IsCartesianProduct I Y U_t P) (space : Fseq_space_d I ω Y H)
    (oθ : M.IsOrdinal θ) (bound : ¬ M.CardinalLessOrEqual I θ H)
    (charts : Rq_pool_quotients_d Z ω P θ U_t C J)
    (words : Fseq_space_d I ω U_t L) (ei : M.IsSetInjectionFromTo I e L ω)
    (zΛ : M.mem z Λ) (range : ∀ U a, Rq_label_bound_d J U a → M.mem a Λ) :
    (∃ f, Fn0_d ω Λ f ∧ Rq_checks_d ω P Q T U_t e θ J ω x f) ↔
      ¬ Td_measured_projection_d ω P Q T U_t x := by
  constructor
  · rintro ⟨f,ff,checks⟩
    exact checks.not_measured_l Z CM hw words ei.1 ff (pool.countably_complete_l wκ) charts
  · intro no
    obtain ⟨K₀,S,A,d,labels⟩ :=
      rq_bad_candidate_labels_l Z CM hw small power size oκ τκ pool pair space oθ bound charts no
    exact rq_numbered_labels_l Z hw ei zΛ d labels range

/-- 原可数测度池为全部原树提供同一套地面编号、商表和互补节点公式。 -/
theorem rq_measured_complements_l (CM : M.Models ZFC) {ω P U_t W τ κ : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ) (wκ : M.mem ω κ) (pool : Rq_complete_pool_d ω P κ U_t) :
    ∃ L e θ C J Λ Y H,
      Fseq_space_d I ω U_t L ∧ M.IsSetInjectionFromTo I e L ω ∧
      Rq_complement_budget_d Z ω P U_t κ θ Λ J ∧ Rq_pool_quotients_d Z ω P θ U_t C J ∧
      M.IsOrdinal Λ ∧ M.IsCartesianProduct I Y ω Λ ∧ Fseq_space_d I ω Y H ∧ ∀ Q T, ∃ R, Tree_d H R ∧
      (∀ b, M.mem b R ↔ M.mem b H ∧ Rq_complement_node_d ω P Q T U_t e θ J Λ b) ∧
      ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Y H R x ↔ ¬ Td_measured_projection_d ω P Q T U_t x) := by
  let kp := ZF.modelsKP Z
  obtain ⟨L,words,e,ei⟩ := ZF.fseq_countable_space_l I Z hw small
  obtain ⟨V,prod⟩ := ZF.exists_cartesianProduct Z I U_t P
  obtain ⟨B,bw⟩ := ZF.fseq_space_exists_l I Z hw V
  obtain ⟨β,hβ⟩ := ZFC.cardinal_rep_l I CM B
  obtain ⟨g,gb⟩ := hβ.2.symm Z I
  obtain ⟨θ,card,κθ,βθ⟩ : ∃ θ, M.IsCardinal I θ ∧ M.mem κ θ ∧ M.mem β θ := by
    rcases oκ.trichotomy Z.1 hβ.1.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp κ β) with eq | lt | gt
    · obtain ⟨θ,card,κθ⟩ := ZF.exists_cardinalAbove Z I oκ
      exact ⟨θ,card,κθ,Z.1.eq_of_same_members κ β eq ▸ κθ⟩
    · obtain ⟨θ,card,βθ⟩ := ZF.exists_cardinalAbove Z I hβ.1.1
      exact ⟨θ,card,card.1.transitive β βθ κ lt,βθ⟩
    · obtain ⟨θ,card,κθ⟩ := ZF.exists_cardinalAbove Z I oκ
      exact ⟨θ,card,κθ,card.1.transitive κ κθ β gt⟩
  have bound : ¬ M.CardinalLessOrEqual I θ B := fun ⟨f,ff⟩ =>
    ZF.cardinal_not_le_member_l I Z card βθ (ZF.exists_compositionInjection Z I ff gb.1)
  have ne : ∃ z, M.mem z θ := ⟨κ,κθ⟩
  have oθ := card.1
  have meas := pool.countably_complete_l wκ
  obtain ⟨C,J,charts⟩ := rq_pool_quotients_l Z CM hw oθ ne meas
  obtain ⟨Λ,oΛ,sub,range⟩ := rq_label_alphabet_l Z CM oθ charts
  obtain ⟨z,zθ⟩ := ne
  obtain ⟨Y,pair⟩ := ZF.exists_cartesianProduct Z I ω Λ
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l I Z hw Y
  refine ⟨L,e,θ,C,J,Λ,Y,H,words,ei,⟨card,κθ,⟨V,B,β,prod,bw,βθ,g,gb.1⟩,sub,range⟩,
    charts,oΛ,pair,space,fun Q T => ?_⟩
  obtain ⟨R,tree,nodes,proj⟩ :=
    rq_complement_tree_l Z hw pair space (P := P) (Q := Q) (T := T) (U_t := U_t) (e := e) (θ := θ) (J := J)
  exact ⟨R,tree,nodes,fun x fx => (proj x fx).trans
      (rq_checks_exact_l Z CM hw small power size oκ τκ wκ pool prod bw oθ bound charts words ei (sub z zθ) range)⟩

end YesMetaZFC.SetTheory.LargeCardinal
