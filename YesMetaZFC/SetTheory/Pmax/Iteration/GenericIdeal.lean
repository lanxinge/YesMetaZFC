import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorRaw
import YesMetaZFC.SetTheory.Ideal.QuotientOrder
import YesMetaZFC.SetTheory.Filter.Source

/-! # 原理想的实际偏序与相对泛型超滤 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在小模型中实际分离正集及包含关系。泛型在同一个源幂集上直接成为相对超滤。 -/
theorem il_ideal_generic_l {κ D c R P J : M.Domain} (tr : M.TransitiveSet D)
    (src : Smem_d I c D R) (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (kD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D) (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,kD⟩ ⟨J,jD⟩) :
    ∃ Q T, M.mem Q D ∧ M.mem T D ∧ M.mem κ Q ∧
      (∀ p, M.mem p Q ↔ M.mem p P ∧ ¬ M.mem p J) ∧
      (∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q) ∧
      Cond_order_d M Q T Q ∧
      ∀ U, Gset_d Q T Q D U → FilterZF.Rel_ultra_d (ℳ := M) κ P U := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let j : L.Domain := ⟨J,jD⟩
  have mem (a b : L.Domain) := smem_member_l I src.1 src.2 a b
  have closed := il_kp_rudimentary_l Z src tr kp
  obtain ⟨P₀,power',field⟩ := FilterZF.source_field_exists_l (ZF.modelsKP Z) closed kD
  have peq := Z.1.eq_of_same_members P₀ P fun x => (power' x).trans (power x).symm
  subst P₀
  have proper : ¬ M.mem κ J := fun h => ideal.2 ((mem ⟨κ,kD⟩ j).mpr h)
  have down {A B : M.Domain} (aJ : M.mem A J) (bD : M.mem B D) (ba : M.MemberSubset B A) : M.mem B J := by
    let a : L.Domain := ⟨A,tr J jD A aJ⟩
    let b : L.Domain := ⟨B,bD⟩
    exact (mem b j).mp (ideal.1.2.2.1 a b ((mem a j).mpr aJ)
      (fun x h => (mem x a).mpr (ba x.val ((mem x b).mp h))))
  have join {A B : M.Domain} (aJ : M.mem A J) (bJ : M.mem B J) :
      ∃ C, M.mem C J ∧ ∀ x, M.mem x C ↔ M.mem x A ∨ M.mem x B := by
    let a : L.Domain := ⟨A,tr J jD A aJ⟩
    let b : L.Domain := ⟨B,tr J jD B bJ⟩
    obtain ⟨c,cj,hc⟩ := ideal.1.2.2.2 a b ((mem a j).mpr aJ) ((mem b j).mpr bJ)
    refine ⟨c.val,(mem c j).mp cj,fun x => ⟨?_,?_⟩⟩
    · intro h
      let v : L.Domain := ⟨x,tr c.val c.property x h⟩
      exact ((hc v).mp ((mem v c).mpr h)).elim (fun h => .inl ((mem v a).mp h)) (fun h => .inr ((mem v b).mp h))
    · intro h
      have xD := h.elim (tr A a.property x) (tr B b.property x)
      let v : L.Domain := ⟨x,xD⟩
      exact (mem v c).mp ((hc v).mpr (h.elim (fun h => .inl ((mem v a).mpr h)) (fun h => .inr ((mem v b).mpr h))))
  let φ : Delta0UnarySchema 1 := {body := .neg (.mem .newest (.bound 1)), delta0 := .neg (.mem ..)}
  let ρ : Env M 1 := ⟨fun _ => J,fun _ => J⟩
  obtain ⟨Q,qD,pos⟩ := il_delta_separate_l Z src tr kp φ ρ (fun _ => jD) pD
  have q p : M.mem p Q ↔ M.mem p P ∧ ¬ M.mem p J :=
    (pos p).trans (and_congr_right fun _ => (Formula.satisfies_neg_iff ..).trans
      (not_congr (Formula.satisfies_mem_iff ..)))
  have kQ := (q κ).mpr ⟨field.top,proper⟩
  obtain ⟨T,order,O,rels⟩ := id_quotient_order_l (ZF.modelsKP Z) Q
  obtain ⟨B,prod⟩ := KP.kprod_exists_l (ZF.modelsKP Z) Q Q
  have bD := closed .prod Q Q Q qD qD qD B (fun p => (prod p).trans
    ⟨fun ⟨a,ha,b,hb,ab⟩ => ⟨a,b,ha,hb,ab⟩,fun ⟨a,b,ha,hb,ab⟩ => ⟨a,ha,b,hb,ab⟩⟩)
  let ψ : Delta0UnarySchema 1 := {
    body := Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.subset (.bound 1) .newest)))
    delta0 := .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.atom ..))) }
  let ζ : Env M 1 := ⟨fun _ => Q,fun _ => Q⟩
  have read p : ψ.toUnarySchema.denote ζ p ↔
      ∃ a, M.mem a Q ∧ ∃ b, M.mem b Q ∧ KPair_d M p a b ∧ M.MemberSubset a b := by
    simp only [ψ,ζ,UnarySchema.denote,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,Formula.satisfies_subset_iff]
    rfl
  obtain ⟨T₀,tD,sep⟩ := il_delta_separate_l Z src tr kp ψ ζ (fun _ => qD) bD
  have eqT : T = T₀ := Z.1.eq_of_same_members _ _ fun p => ⟨fun pt => by
    obtain ⟨a,b,ab⟩ := rels p pt
    obtain ⟨ha,hb,sub⟩ := (order a b).mp ⟨p,ab,pt⟩
    exact (sep p).mpr ⟨(prod p).mpr ⟨a,ha,b,hb,ab⟩,(read p).mpr ⟨a,ha,b,hb,ab,sub⟩⟩,fun hp => by
      obtain ⟨a,ha,b,hb,ab,sub⟩ := (read p).mp ((sep p).mp hp).2
      obtain ⟨p',ab',pt⟩ := (order a b).mpr ⟨ha,hb,sub⟩
      exact kpair_unique_l M Z.1 ab' ab ▸ pt⟩
  refine ⟨Q,T,qD,eqT.symm ▸ tD,kQ,q,order,O,fun U g => ?_⟩
  have admissible : M.MemberSubset U P := fun p hp => ((q p).mp (g.proper p hp).1).1
  have base := il_filter_base_l kQ (fun p hp => field.bounds p ((q p).mp hp).1) order g
  have up {A C} (au : M.mem A U) (cp : M.mem C P) (ac : M.MemberSubset A C) : M.mem C U := by
    have aq := (g.proper A au).1
    have cq := (q C).mpr ⟨cp,fun h => ((q A).mp aq).2 (down h ((power A).mp (admissible A au)).1 ac)⟩
    exact g.upward A C au cq ((order A C).mpr ⟨aq,cq,ac⟩)
  refine ⟨field,base,admissible,fun _ _ => up,?_,?_⟩
  · intro A au
    apply Classical.byContradiction
    intro h
    obtain ⟨e,empty,ej⟩ := ideal.1.2.1
    have ea : e.val = A := Z.1.eq_of_same_members _ _ fun x => iff_of_false
      (fun hx => empty ⟨x,tr e.val e.property x hx⟩ ((mem ⟨x,tr e.val e.property x hx⟩ e).mpr hx))
      (fun hx => h ⟨x,hx⟩)
    exact ((q A).mp (g.proper A au).1).2 (ea ▸ (mem e j).mp ej)
  · intro A C ap cp comp
    let ξ : Env M 2 := ⟨Fin.cases C (fun _ => A),fun _ => A⟩
    let τ : Delta0UnarySchema 2 := {
      body := .disj (Formula.subset .newest (.bound 2)) (Formula.subset .newest (.bound 1))
      delta0 := .disj (.atom ..) (.atom ..) }
    obtain ⟨E,eD,raw⟩ := il_delta_separate_l Z src tr kp τ ξ
      (Fin.cases ((power C).mp cp).1 (fun _ => ((power A).mp ap).1)) qD
    have see p : M.mem p E ↔ M.mem p Q ∧ (M.MemberSubset p A ∨ M.MemberSubset p C) :=
      (raw p).trans (and_congr_right fun _ => (Formula.satisfies_disj_iff ..).trans
        (or_congr (Formula.satisfies_subset_iff ..) (Formula.satisfies_subset_iff ..)))
    have dense : Dense_d M Q T Q (fun p => M.mem p E) κ := by
      intro p pk
      have pp := ((q p).mp pk.1).1
      obtain ⟨B,bp,hb⟩ := field.inter p A pp ap
      obtain ⟨F,fp,hf⟩ := field.inter p C pp cp
      classical
      by_cases bj : M.mem B J
      · have fq := (q F).mpr ⟨fp,fun fj => by
          obtain ⟨W,wj,hw⟩ := join bj fj
          refine ((q p).mp pk.1).2 (down wj ((power p).mp pp).1 (fun x xp => (hw x).mpr ?_))
          by_cases xa : M.mem x A
          · exact .inl ((hb x).mpr ⟨xp,xa⟩)
          · exact .inr ((hf x).mpr ⟨xp,(comp x).mpr ⟨field.bounds p pp x xp,xa⟩⟩)⟩
        exact ⟨F,(id_below_iff_l (ZF.modelsKP Z) order pk.1).mpr ⟨fq,fun x hx => ((hf x).mp hx).1⟩,
          (see F).mpr ⟨fq,.inr fun x hx => ((hf x).mp hx).2⟩⟩
      · have bq := (q B).mpr ⟨bp,bj⟩
        exact ⟨B,(id_below_iff_l (ZF.modelsKP Z) order pk.1).mpr ⟨bq,fun x hx => ((hb x).mp hx).1⟩,
          (see B).mpr ⟨bq,.inl fun x hx => ((hb x).mp hx).2⟩⟩
    obtain ⟨r,ru,re⟩ := g.meets κ base.top E eD dense
    exact ((see r).mp re).2.elim (fun h => .inl (up ru ap h)) (fun h => .inr (up ru cp h))

end YesMetaZFC.SetTheory.Pmax
