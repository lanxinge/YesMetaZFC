import YesMetaZFC.SetTheory.Collapse.RelationSyntax
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_RelationEvaluation
/-! # 有集合值域界的内部良基递归

算子是实际三元原公式：附加参数为前驱值图，两个主变量为节点和值。
只要求算子在前驱值确定时全定义且唯一；后续 Borel 码装配提供具体实例。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def wop_m {n d} (φ : BinarySchema (n+1)) (e : Definitional.TermVector n d) (G a c : Term d) : Formula 1 d :=
  Formula.related φ (Definitional.TermVector.ofFn (Fin.cases G e)) a c
@[simp] theorem wop_closed_l {n d} (φ : BinarySchema (n+1)) (e : Definitional.TermVector n d) (G a c : Term d)
    (he : e.FreeClosed) (hG : G.freeSupport = []) (ha : a.freeSupport = []) (hc : c.freeSupport = []) :
    (wop_m φ e G a c).FreeClosed := by
  apply Formula.related_freeClosed_of_closed _ _ _ _ ?_ ha hc
  intro i
  cases i using Fin.cases <;> simp only [Definitional.TermVector.get_ofFn, Fin.cases_zero, Fin.cases_succ]
  · exact hG
  · exact he _

theorem wop_sat_l {n d} (φ : BinarySchema (n+1)) (e : Definitional.TermVector n d) (ρ : Env M d) (G a c : Term d) :
    Formula.satisfies ρ (wop_m φ e G a c) ↔ φ.denote ((e.evalEnv ρ).push (G.eval ρ)) (a.eval ρ) (c.eval ρ) := by
  rw [wop_m, Formula.satisfies_related_iff]
  have h : (Definitional.TermVector.ofFn (Fin.cases G e)).evalEnv ρ = (e.evalEnv ρ).push (G.eval ρ) := by
    unfold Definitional.TermVector.evalEnv Env.push
    congr 1
    funext i
    cases i using Fin.cases <;> simp [Definitional.TermVector.eval]
  rw [h]

section
variable (hE : Extensional M) {n : Nat} (φ : BinarySchema (n+1))

set_predicate Wfr_d / wfr_m (e:env[n] X R Y G) in M using I, hE, φ :=
  ⟪Formula.satisfies_isFunction_iff(G) ∧ ∀ a c, Formula.satisfies_orderedPairMem_iff(a, c, G) →
    a ∈ X ∧ c ∈ Y ∧ (∀ b ∈ X, rd_entry_sat_l(b, a, R) → ∃ d, Formula.satisfies_orderedPairMem_iff(b, d, G)) ∧
    wop_sat_l(e, G, a, c)⟫

end

theorem wfr_agree_l (hE : Extensional M) (sep : Sep_schema_d M)
    {n} {φ : BinarySchema (n+1)} {ρ : Env M n} {X R Y G H}
    (hw : Wf_rel_d X R)
    (hu : ∀ a G H c d, M.mem a X → M.IsSetFunction I G → M.IsSetFunction I H →
      (∀ b v, M.mem b X → Rd_entry_d b a R → (M.PairMember I b v G ↔ M.PairMember I b v H)) →
      φ.denote (ρ.push G) a c → φ.denote (ρ.push H) a d → c = d)
    (hG : Wfr_d I φ ρ X R Y G) (hH : Wfr_d I φ ρ X R Y H) :
    ∀ a c d, M.PairMember I a c G → M.PairMember I a d H → c = d := by
  let η : Env M 2 := (⟨fun _ => G, fun _ => G⟩ : Env M 1).push H
  let ψ : UnarySchema 2 := { code := closedₛ .forallE (.forallE (.imp
    (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 1) (.bound 4)) (.imp
    (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3)) (Formula.extensionalEq (.bound 1) .newest)))) }
  have hp a : ψ.denote η a ↔ ∀ c d, M.PairMember I a c G → M.PairMember I a d H → c = d := by
    simp only [ψ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_extensionalEq_iff_eq hE]; rfl
  have all := wf_rel_ind_sep_l sep hw ψ η (fun a ha ih => (hp a).mpr (by
    intro c d hc hd
    apply hu a G H c d ha hG.1 hH.1 ?_ (hG.2 a c hc).2.2.2 (hH.2 a d hd).2.2.2
    intro b v hb hr
    obtain_dep ⟨x, hx⟩ := (hG.2 a c hc).2.2.1 b hb hr
    obtain_dep ⟨y, hy⟩ := (hH.2 a d hd).2.2.1 b hb hr
    exact ⟨fun hv => ((hp b).mp (ih b hb hr) v y hv hy).symm ▸ hy,
      fun hv => (hp b).mp (ih b hb hr) x v hx hv ▸ hx⟩))
  exact fun a c d hc hd => (hp a).mp (all a (hG.2 a c hc).1) c d hc hd

end YesMetaZFC.SetTheory
end _merged_0_RelationEvaluation

section _merged_1_RelationEvaluationExistence
/-! # 合并全部相容部分解，得到实际良基递归函数

部分图由 X×Y 的幂集承载。收集全部部分解再取并，无需选择前驱解。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {n} {φ : BinarySchema (n+1)} {ρ : Env M n} {X R Y : M.Domain}
variable (ht : ∀ a G, M.mem a X → M.IsSetFunction I G →
  (∀ b, M.mem b X → Rd_entry_d b a R → ∃ d, M.mem d Y ∧ M.PairMember I b d G) →
    ∃ c, M.mem c Y ∧ φ.denote (ρ.push G) a c)
variable (hu : ∀ a G H c d, M.mem a X → M.IsSetFunction I G → M.IsSetFunction I H →
  (∀ b v, M.mem b X → Rd_entry_d b a R → (M.PairMember I b v G ↔ M.PairMember I b v H)) →
    φ.denote (ρ.push G) a c → φ.denote (ρ.push H) a d → c = d)
include ht hu

theorem wfr_adjoin_l
    (insert : ∀ F p : M.Domain, ∃ H, ∀ q, M.mem q H ↔ M.mem q F ∨ q = p)
    {G a c} (hG : Wfr_d I φ ρ X R Y G) (ha : M.mem a X) (hc : M.mem c Y)
    (hna : ¬ ∃ d, M.PairMember I a d G)
    (ready : ∀ b, M.mem b X → Rd_entry_d b a R → ∃ d, M.mem d Y ∧ M.PairMember I b d G)
    (hop : φ.denote (ρ.push G) a c) : ∃ F, Wfr_d I φ ρ X R Y F ∧ M.PairMember I a c F := by
  obtain_dep ⟨p, hp⟩ := I.total a c
  obtain_dep ⟨F, hf⟩ := insert G p
  have pair b d : M.PairMember I b d F ↔ M.PairMember I b d G ∨ (b = a ∧ d = c) := by
    constructor
    · rintro ⟨q, hq, hqF⟩
      exact ((hf q).mp hqF).elim (fun h => Or.inl ⟨q, hq, h⟩) (fun e => Or.inr (I.injective (e ▸ hq) hp))
    · rintro (⟨q, hq, hqG⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, (hf q).mpr (Or.inl hqG)⟩
      · exact ⟨p, hp, (hf p).mpr (Or.inr rfl)⟩
  have fn : M.IsSetFunction I F := by
    refine ⟨fun q hq => ((hf q).mp hq).elim (hG.1.1 q) (fun e => ⟨a, c, e.symm ▸ hp⟩), ?_⟩
    intro b d e hd he
    rcases (pair b d).mp hd with hd | hd <;> rcases (pair b e).mp he with he | he
    · exact hG.1.2 b d e hd he
    · exact (hna ⟨d, he.1 ▸ hd⟩).elim
    · exact (hna ⟨e, hd.1 ▸ he⟩).elim
    · exact hd.2.trans he.2.symm
  have transfer {b d} (hb : M.mem b X)
      (hr : ∀ s, M.mem s X → Rd_entry_d s b R → ∃ v, M.mem v Y ∧ M.PairMember I s v G)
      (hv : φ.denote (ρ.push G) b d) : φ.denote (ρ.push F) b d := by
    obtain_dep ⟨e, _, he⟩ := ht b F hb fn (fun s hs hsb => (hr s hs hsb).imp fun v hv => ⟨hv.1, (pair s v).mpr (Or.inl hv.2)⟩)
    have eqn s v (hs : M.mem s X) (hsb : Rd_entry_d s b R) : M.PairMember I s v G ↔ M.PairMember I s v F := by
      refine ⟨fun h => (pair s v).mpr (Or.inl h), fun hv => ?_⟩
      obtain_dep ⟨w, _, hw⟩ := hr s hs hsb
      exact fn.2 s w v ((pair s w).mpr (Or.inl hw)) hv ▸ hw
    exact (hu b G F d e hb hG.1 fn eqn hv he).symm ▸ he
  refine ⟨F, ⟨fn, fun b d hbd => ?_⟩, (pair a c).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have ready_old {b d} (hbd : M.PairMember I b d G) s (hs : M.mem s X) (hsb : Rd_entry_d s b R) :
      ∃ v, M.mem v Y ∧ M.PairMember I s v G := by
    obtain_dep ⟨v, hv⟩ := (hG.2 b d hbd).2.2.1 s hs hsb
    exact ⟨v, (hG.2 s v hv).2.1, hv⟩
  rcases (pair b d).mp hbd with hbd | ⟨rfl, rfl⟩
  · have h := hG.2 b d hbd
    exact ⟨h.1, h.2.1, fun s hs hsb => (ready_old hbd s hs hsb).imp fun v hv => (pair s v).mpr (Or.inl hv.2),
      transfer h.1 (ready_old hbd) h.2.2.2⟩
  · exact ⟨ha, hc, fun s hs hsb => (ready s hs hsb).imp fun v hv => (pair s v).mpr (Or.inl hv.2), transfer ha ready hop⟩

/-- 部分解都在给定的幂集中，可用分离与并收集，插入一个有序对便可继续递归。 -/
theorem wf_bounded_recursion_ops_l (ext : Extensional M) (sep : Sep_schema_d M)
    (union : ∀ F : M.Domain, ∃ G, ∀ p, M.mem p G ↔ ∃ H, M.mem H F ∧ M.mem p H)
    (insert : ∀ F p : M.Domain, ∃ H, ∀ q, M.mem q H ↔ M.mem q F ∨ q = p)
    {P Q : M.Domain} (hP : M.IsCartesianProduct I P X Y) (hQ : M.IsPowerSetOf Q P)
    (hw : Wf_rel_d X R) :
    ∃ G, M.IsSetFunctionFromTo I G X Y ∧ ∀ a c, M.PairMember I a c G → φ.denote (ρ.push G) a c := by
  classical
  let η := ((ρ.push X).push R).push Y
  let ψ : UnarySchema (n+3) := {
    code := closedₛ wfr_m (𝒞 := 𝒞) φ (Definitional.TermVector.boundParameters n 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hp H : ψ.denote η H ↔ Wfr_d I φ ρ X R Y H := by
    simp only [ψ, η, schema_eval, wfr_sat_l I ext, Definitional.TermVector.evalEnv_boundParameters_four]; rfl
  obtain_dep ⟨C, hC'⟩ := sep ψ η Q
  have hC H : M.mem H C ↔ Wfr_d I φ ρ X R Y H := ((hC' H).trans
    (and_congr_right fun _ => hp H)).trans ⟨And.right, fun h => ⟨(hQ H).mpr (fun p hp => by
      obtain_dep ⟨a, c, hac⟩ := h.1.1 p hp
      have hh := h.2 a c ⟨p, hac, hp⟩
      exact (hP p).mpr ⟨a, hh.1, c, hh.2.1, hac⟩), h⟩⟩
  obtain_dep ⟨G, hg⟩ := union C
  have pair a c : M.PairMember I a c G ↔ ∃ H, Wfr_d I φ ρ X R Y H ∧ M.PairMember I a c H := by
    constructor
    · rintro ⟨p, hp, hpg⟩
      obtain_dep ⟨H, hHC, hpH⟩ := (hg p).mp hpg
      exact ⟨H, (hC H).mp hHC, p, hp, hpH⟩
    · rintro ⟨H, hH, p, hp, hpH⟩
      exact ⟨p, hp, (hg p).mpr ⟨H, (hC H).mpr hH, hpH⟩⟩
  have fn : M.IsSetFunction I G := by
    refine ⟨fun p hp => ((hg p).mp hp).elim fun H h => ((hC H).mp h.1).1.1 p h.2, ?_⟩
    intro a c d hc hd
    obtain_dep ⟨H, hH, hc⟩ := (pair a c).mp hc
    obtain_dep ⟨F, hF, hd⟩ := (pair a d).mp hd
    exact wfr_agree_l I ext sep hw hu hH hF a c d hc hd
  have part : Wfr_d I φ ρ X R Y G := by
    refine ⟨fn, fun a c hac => ?_⟩
    obtain_dep ⟨H, hH, hac⟩ := (pair a c).mp hac
    have h := hH.2 a c hac
    have ready b (hb : M.mem b X) (hba : Rd_entry_d b a R) : ∃ d, M.mem d Y ∧ M.PairMember I b d G := by
      obtain_dep ⟨d, hd⟩ := h.2.2.1 b hb hba
      exact ⟨d, (hH.2 b d hd).2.1, (pair b d).mpr ⟨H, hH, hd⟩⟩
    obtain_dep ⟨d, _, hd⟩ := ht a G h.1 fn ready
    have eqn b v (hb : M.mem b X) (hba : Rd_entry_d b a R) : M.PairMember I b v H ↔ M.PairMember I b v G := by
      refine ⟨fun hv => (pair b v).mpr ⟨H, hH, hv⟩, fun hv => ?_⟩
      obtain_dep ⟨w, hw⟩ := h.2.2.1 b hb hba
      exact fn.2 b w v ((pair b w).mpr ⟨H, hH, hw⟩) hv ▸ hw
    exact ⟨h.1, h.2.1, fun b hb hba => (ready b hb hba).imp fun _ hv => hv.2,
      (hu a H G c d h.1 hH.1 fn eqn h.2.2.2 hd).symm ▸ hd⟩
  have total : ∀ a, M.mem a X → ∃ c, M.PairMember I a c G := by
    let θ : UnarySchema 1 := { code := closedₛ .existsE (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2)) }
    let δ : Env M 1 := ⟨fun _ => G, fun _ => G⟩
    have hp a : θ.denote δ a ↔ ∃ c, M.PairMember I a c G := by
      simp only [θ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_orderedPairMem_iff I]; rfl
    have all := wf_rel_ind_sep_l sep hw θ δ (fun a ha ih => (hp a).mpr (by
      by_cases hn : ∃ c, M.PairMember I a c G
      · exact hn
      · have ready b (hb : M.mem b X) (hba : Rd_entry_d b a R) : ∃ c, M.mem c Y ∧ M.PairMember I b c G := by
          obtain_dep ⟨c, hc⟩ := (hp b).mp (ih b hb hba)
          exact ⟨c, (part.2 b c hc).2.1, hc⟩
        obtain_dep ⟨c, hcY, hc⟩ := ht a G ha fn ready
        obtain_dep ⟨F, hF, hac⟩ := wfr_adjoin_l I ht hu insert part ha hcY hn ready hc
        exact ⟨c, (pair a c).mpr ⟨F, hF, hac⟩⟩))
    exact fun a ha => (hp a).mp (all a ha)
  exact ⟨G, ⟨fn, fun a => ⟨total a, fun ⟨c, hc⟩ => (part.2 a c hc).1⟩,
    fun a ha => (total a ha).imp fun c hc => ⟨(part.2 a c hc).2.1, hc⟩⟩,
    fun a c hc => (part.2 a c hc).2.2.2⟩

theorem wf_bounded_recursion_sep_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {P Q : M.Domain} (hP : M.IsCartesianProduct I P X Y) (hQ : M.IsPowerSetOf Q P)
    (hw : Wf_rel_d X R) :
    ∃ G, M.IsSetFunctionFromTo I G X Y ∧ ∀ a c, M.PairMember I a c G → φ.denote (ρ.push G) a c :=
  wf_bounded_recursion_ops_l I ht hu kp.1 sep (KP.exists_union kp) (KP.exists_insert kp) hP hQ hw

/-- ZF 中由原集合运算构造有界递归所需的两个承载集合。 -/
theorem wf_bounded_recursion_l (hZF : M.Models ZF) (hw : Wf_rel_d X R) :
    ∃ G, M.IsSetFunctionFromTo I G X Y ∧ ∀ a c, M.PairMember I a c G → φ.denote (ρ.push G) a c := by
  obtain_dep ⟨P,hP⟩ := ZF.exists_cartesianProduct hZF I X Y
  obtain_dep ⟨Q,hQ⟩ := ZF.exists_powerSet hZF P
  exact wf_bounded_recursion_sep_l I ht hu (ZF.modelsKP hZF) (ZF.separates_l hZF) hP hQ hw

end YesMetaZFC.SetTheory
end _merged_1_RelationEvaluationExistence
