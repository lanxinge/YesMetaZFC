import YesMetaZFC.SetTheory.Descriptive.Game.WadgeBound
import YesMetaZFC.SetTheory.Descriptive.Borel.Pullback
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定收益与良基关系的 Wadge 比较

使用双方都不等待的比较博弈。若某个对关系的投影编码能用 ρ 作地址，
而关系不容许任何严格小于 ρ 的序数标号，第二方必有胜策。
通过该应答的连续原像获得同样字母表上的 X 码。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

structure Ib_space_d (J : kpair_convention_l.Interpretation M) (ω ρ A F : M.Domain) : Prop where
  clock : M.IsOmega ω
  inc : M.MemberSubset ω ρ
  addresses : Fseq_space_d J ω ρ A
  labels : Fseq_space_d J ω ω F

theoremₛ Ib_space_d.label_l {ω ρ A F} (s : Ib_space_d I ω ρ A F) : M.CardinalLessOrEqual I F ρ := by
  obtain ⟨g,hg⟩ := ZF.countable_fseq_l I hZF s.clock
    (ZF.exists_inclusionInjection hZF I (fun _ h => h)) s.labels
  obtain ⟨e,he⟩ := ZF.exists_inclusionInjection hZF I s.inc
  exact ZF.exists_compositionInjection hZF I hg he

theoremₛ Ib_space_d.pull_l {ω ρ A F} (s : Ib_space_d I ω ρ A F) {B f X D} (hf : Cont_d I F B f)
    (code : Borel_d I ω A F B D) (pre : Ip_d I B f D X) : Borel_d I ω A F B X := by
  obtain ⟨E,he⟩ := s.label_l hZF
  obtain ⟨c,hc,den⟩ := code
  obtain ⟨d,pull,hd⟩ := bpull_exists_l I hZF (f := f) s.clock s.addresses he hc
  have eq := bpull_correct_l I hZF s.clock s.addresses he hf hc pull
  refine ⟨d,hd,fun x => (pre x).trans (and_congr_right fun hx => ⟨?_,?_⟩)⟩
  · rintro ⟨y,xy,hy⟩
    exact (eq x y xy).mpr ((den y).mp hy).2
  · intro sat
    obtain ⟨y,hy,xy⟩ := hf.1.2.2 x hx
    exact ⟨y,xy,(den y).mpr ⟨hy,(eq x y xy).mp sat⟩⟩

/-- 对关系 Q 的长度要求只排除严格保序的标号，不需在上方选择商类代表。 -/
theoremₛ Wg_short_d.compare_l {ω B F E V L R K X ρ A} (ad : AD_d I)
    (h : Wg_short_d I ω B F E V L R K X ρ) (sub : M.MemberSubset X B)
    (space : Fseq_space_d I ω ρ A) {Q D} (rel : M.IsSetRelation I Q)
    (typed : ∀ x y, Rd_entry_d x y Q → M.mem x B ∧ M.mem y B)
    (wf : Wf_rel_d B Q)
    (long : ∀ α U, M.mem α ρ → M.IsSetFunctionFromTo I U B α →
      (∀ x y i j, Rd_entry_d x y Q → Rd_entry_d x i U → Rd_entry_d y j U → M.mem i j) → False)
    (code : Borel_d I ω A F B D)
    (read : ∀ x y t, M.mem x B → M.mem y B → Rp_d I K x y t → (M.mem t D ↔ Rd_entry_d x y Q)) :
    Borel_d I ω A F B X := by
  obtainₛ P, relP, relation := ⟪u, v ∈ B | u ∈ X ↔ v ∈ D⟫ using I
  have s : Ib_space_d I ω ρ A F := ⟨h.frame.baire.1,h.infinite,space,h.frame.space⟩
  rcases h.frame.compare_l hZF ad P with ⟨r,hr,win⟩ | ⟨r,hr,win⟩
  · have graph : Wg_graph_d I ω B F E V L R K X r Q := by
      refine ⟨rel,fun x y => ⟨?_,?_⟩⟩
      · intro xy
        obtain ⟨hx,hy⟩ := typed x y xy
        obtain ⟨t,ht,pair⟩ := mc_pair_l hZF h.frame.baire h.pair hx hy
        obtain ⟨u,hu,reply⟩ := h.frame.first_l hZF hr ht
        have td := (read x y t hx hy pair).mpr xy
        exact ⟨hx,hy,t,ht,pair,u,hu,reply,fun ux => win u t hu ht reply
          ((relation u t).mpr ⟨hu,ht,iff_of_true ux td⟩)⟩
      · rintro ⟨hx,hy,t,ht,pair,u,hu,reply,out⟩
        exact (read x y t hx hy pair).mp (Classical.byContradiction fun neg =>
          win u t hu ht reply ((relation u t).mpr ⟨hu,ht,iff_of_false out neg⟩))
    obtain ⟨α,U,ha,fn,less⟩ := h.bound r Q hr graph wf
    exact (long α U ha fn less).elim
  · obtain ⟨f,fn,edges,_,_,cont⟩ := h.frame.response_l hZF false hr
    have match' u v (uv : Rd_entry_d u v f) : M.mem u X ↔ M.mem v D := by
      obtain ⟨hu,hv,reply⟩ := (edges u v).mp uv
      exact ((relation u v).mp (win u v hu hv reply)).2.2
    refine s.pull_l hZF cont code (fun u => ⟨?_,?_⟩)
    · intro hu
      obtain ⟨v,_,uv⟩ := fn.2.2 u (sub u hu)
      exact ⟨sub u hu,v,uv,(match' u v uv).mp hu⟩
    · rintro ⟨_,v,uv,hv⟩
      exact (match' u v uv).mpr hv

end YesMetaZFC.SetTheory.Descriptive
