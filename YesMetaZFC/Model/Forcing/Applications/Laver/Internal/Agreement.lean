import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Prediction

/-! # 哪些位置可以恰好猜中

命中集用任意外部谓词表示，允许同时谈论标准与非标准位置。
固定旧序列、按全部前史猜一个数、按前史猜一个理想小集，三种方式
恰好都能取得地模型中内部有界的旧集合。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

/-- 在内部自然数 m 以内，X 是地模型集合。整个 S 的一致性在外部逐点要求。 -/
defₛ OldBounded_l (M : Structure.{u}) (ω : M.Domain) (S : M.Domain → Prop) : Prop :=
  ∃ m X, M.mem m ω ∧ M.MemberSubset X m ∧ ∀ i, S i ↔ M.mem i X

variable (I : kpair_convention_l.Interpretation M)

defₛ Match_l (ω J F : M.Domain) (U : M.Domain → Prop) (g i : M.Domain) : Prop :=
  ∃ t k, Lp_step_l I ω J F U i t k ∧ M.PairMember I i k g

defₛ Hit_l (ω J F : M.Domain) (U : M.Domain → Prop) (A i : M.Domain) : Prop :=
  ∃ t k, Lp_step_l I ω J F U i t k ∧ M.PairMember I t k A

variable {I} {ω J F B R A H g m i k X : M.Domain} {U : M.Domain → Prop}
variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
  (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U)

namespace Lv_site_d
include Z site all G

/-- 由一棵足够长的树干，在地模型中分离出全部命中位置。 -/
theoremₛ hits_old_l (a : SmallRows_l I ω J F A) :
    OldBounded_l M ω (Hit_l I ω J F U A) := by
  have z := ZFC.models_zf_l Z
  obtain ⟨m,hm,avoid⟩ := site.escape_l Z all G a
  obtain ⟨_,_,P,p,r,b,d,_⟩ := site.step_exists_l Z all G hm
  obtain ⟨n,hn,fn⟩ := (site.2.2.2.1 r).mp (b.1.1 _ b.2.1)
  letₛ X := ⟪i ∈ m | ∃ t ∈ F, Formula.satisfies_isRestriction_iff(t, r, i) ∧
    ∃ k ∈ ω, ⟨i, k⟩[_] ∈ r ∧ ⟨t, k⟩[_] ∈ A⟫ using I
  refine ⟨m,X,hm,fun i h => ((hX _).mp h).1,fun i => ?_⟩
  constructor
  · rintro ⟨t,k,step,hit⟩
    have im := avoid _ _ _ step hit
    have le := (site.1.isOrdinal (ZF.modelsKP z)).mem hn
    obtain ⟨l,hl,v⟩ := fn.2.2 i (le.transitive m (fn.input_mem_of_pairMember d) i im)
    letₛ s := ⟪r ↾ i⟫ using I
    have h : Lp_step_l I ω J F U i s l := ⟨P,p,r,b,v,hs⟩
    obtain ⟨rfl,rfl⟩ := step.unique_l Z site all G h
    exact (hX i).mpr ⟨im,_,(step.history_l site Z).2.2.1,hs,_,hl,v,hit⟩
  · intro h
    obtain ⟨_,t,_,cut,k,_,v,w⟩ := (hX i).mp h
    exact ⟨t,k,⟨P,p,r,b,v,cut⟩,w⟩

omit Z all G in
theoremₛ prediction_small_l (fn : M.IsSetFunctionFromTo I H F ω) : SmallRows_l I ω J F H := by
  intro t ft
  obtain ⟨k,hk,v⟩ := fn.2.2 _ ft
  obtain ⟨Y,y,sing⟩ := site.2.2.1 k hk
  exact ⟨Y,y,fun l _ a => (sing l).mpr (fn.1.2 _ _ _ a v)⟩

omit all G in
/-- 旧的逐位猜测可以忽略历史内容，只使用其长度。 -/
theoremₛ by_length_l (fn : M.IsSetFunctionFromTo I g ω ω) :
    ∃ H, M.IsSetFunctionFromTo I H F ω ∧
      ∀ i, Match_l I ω J F U g i ↔ Hit_l I ω J F U H i := by
  have z := ZFC.models_zf_l Z
  letₛ H := ⟪t, k ∈ (F ∪ ω as W) | t ∈ F ∧ k ∈ ω ∧
    ∃ j ∈ ω, Formula.satisfies_isDomain_iff(j, t) ∧ ⟨j, k⟩[_] ∈ g⟫ using I with hH, rel
  have total t (ft : M.mem t F) : ∃ k, M.mem k ω ∧ M.PairMember I t k H := by
    obtain ⟨j,hj,f⟩ := (site.2.2.2.1 t).mp ft
    obtain ⟨k,hk,v⟩ := fn.2.2 _ hj
    exact ⟨k,hk,(rel _ _).mpr ⟨(hW _).mpr (Or.inl ft),(hW _).mpr (Or.inr hk),
      ft,hk,j,hj,f.2.1,v⟩⟩
  refine ⟨H,⟨⟨hH.1,?_⟩,?_,total⟩,?_⟩
  · intro t k l p q
    obtain ⟨_,_,_,_,i,_,d,w⟩ := (rel _ _).mp p
    obtain ⟨_,_,_,_,j,_,b,v⟩ := (rel _ _).mp q
    obtain rfl := d.eq z.1 b
    exact fn.1.2 _ _ _ w v
  · intro t
    exact ⟨fun ht => by obtain ⟨k,_,v⟩ := total t ht; exact ⟨k,v⟩,
      fun ⟨k,h⟩ => ((rel _ _).mp h).2.2.1⟩
  · intro i
    constructor
    · rintro ⟨t,k,p,v⟩
      obtain ⟨hi,hk,ft,u⟩ := p.history_l site Z
      exact ⟨t,k,p,(rel _ _).mpr ⟨(hW _).mpr (Or.inl ft),(hW _).mpr (Or.inr hk),
        ft,hk,i,hi,u.2.1,v⟩⟩
    · rintro ⟨t,k,p,v⟩
      obtain ⟨_,_,_,u⟩ := p.history_l site Z
      obtain ⟨_,_,_,_,j,_,d,w⟩ := (rel _ _).mp v
      obtain rfl := d.eq z.1 u.2.1
      exact ⟨t,k,p,w⟩

/-- 固定一个数字 o，选出超过指定长度且此后再不读到 o 的旧树干。 -/
private theorem late_stem_l (hm : M.mem m ω) {o} (ho : M.mem o ω) :
    ∃ P, U P ∧ ∃ r n, Lp_tree_d I ω J F P r ∧ M.IsSetFunctionFromTo I r n ω ∧
      m ⊑ n ∧ ∀ i t, Lp_step_l I ω J F U i t o → M.mem i n := by
  have z := ZFC.models_zf_l Z
  have ord := site.1.isOrdinal (ZF.modelsKP z)
  letₛ A := ⟪t, k ∈ (F ∪ ω as Y) | k = o⟫ using I with hA, rel
  obtain ⟨D,d,sing⟩ := site.2.2.1 o ho
  have a : SmallRows_l I ω J F A :=
    fun t _ => ⟨D,d,fun k _ h => (sing _).mpr ((rel _ _).mp h).2.2⟩
  obtain ⟨b,hb,avoid⟩ := site.escape_l Z all G a
  obtain ⟨j,hj,mj,bj⟩ := max_l ord hm hb
  obtain ⟨_,_,P,p,r,s,v,_⟩ := site.step_exists_l Z all G hj
  obtain ⟨n,hn,fn⟩ := (site.2.2.2.1 r).mp (s.1.1 _ s.2.1)
  have jn := (ord.mem hn).transitive j (fn.input_mem_of_pairMember v)
  refine ⟨P,p,r,n,s,fn,sub_trans_l mj jn,?_⟩
  intro i t step
  have ft := (step.history_l site Z).2.2.1
  exact jn _ (bj _ (avoid _ _ _ step ((rel _ _).mpr
    ⟨(hY _).mpr (Or.inl ft),(hY _).mpr (Or.inr ho),rfl⟩)))

/-- 指定一个旧的有界位置集。集合内照抄，集合外在长树干内错开，
树干以后统一猜零。整张表是地面总函数。 -/
theoremₛ exact_match_l (hm : M.mem m ω) (sub : X ⊑ m) :
    ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ i, Match_l I ω J F U g i ↔ M.mem i X := by
  have z := ZFC.models_zf_l Z
  obtain ⟨o,empty,ho⟩ := site.1.1.1
  obtain ⟨l,sl,hl⟩ := site.1.1.2 o ho
  have diff : o ≠ l := by
    intro eq
    have u := succ_mem_l sl
    rw [← eq] at u
    exact empty o u
  obtain ⟨P,p,r,n,stem,fn,mn,late⟩ := site.late_stem_l Z all G hm ho
  letₛ g := ⟪i, k ∈ ω | (i ∈ X ∧ ⟨i, k⟩[_] ∈ r) ∨
    (i ∉ X ∧ ((⟨i, o⟩[_] ∈ r ∧ k = l) ∨ (¬ ⟨i, o⟩[_] ∈ r ∧ k = o)))⟫ using I with hg, rel
  have total i (hi : M.mem i ω) : ∃ k, M.mem k ω ∧ M.PairMember I i k g := by
    by_cases a : M.mem i X
    · obtain ⟨x,hx,d⟩ := fn.2.2 _ (mn _ (sub _ a))
      exact ⟨x,hx,(rel _ _).mpr ⟨hi,hx,Or.inl ⟨a,d⟩⟩⟩
    by_cases b : M.PairMember I i o r
    · exact ⟨l,hl,(rel _ _).mpr ⟨hi,hl,Or.inr ⟨a,Or.inl ⟨b,rfl⟩⟩⟩⟩
    · exact ⟨o,ho,(rel _ _).mpr ⟨hi,ho,Or.inr ⟨a,Or.inr ⟨b,rfl⟩⟩⟩⟩
  have agree {i k y t} (step : Lp_step_l I ω J F U i t k) (d : M.PairMember I i y r) : k = y := by
    letₛ s := ⟪r ↾ i⟫ using I
    exact (step.unique_l Z site all G (t' := s) (k' := y) ⟨P,p,r,stem,d,hs⟩).2
  refine ⟨g,⟨⟨hg.1,?_⟩,?_,total⟩,?_⟩
  · intro i k y u v
    have a := ((rel _ _).mp u).2.2
    have b := ((rel _ _).mp v).2.2
    by_cases w : M.mem i X
    · exact fn.1.2 i k y (a.resolve_right (fun q => q.1 w)).2 (b.resolve_right (fun q => q.1 w)).2
    · have c := (a.resolve_left (fun q => w q.1)).2
      have d := (b.resolve_left (fun q => w q.1)).2
      by_cases hit : M.PairMember I i o r
      · exact (c.resolve_right (fun q => q.1 hit)).2.trans (d.resolve_right (fun q => q.1 hit)).2.symm
      · exact (c.resolve_left (fun q => hit q.1)).2.trans (d.resolve_left (fun q => hit q.1)).2.symm
  · intro i
    constructor
    · intro hi
      obtain ⟨k,_,v⟩ := total i hi
      exact ⟨k,v⟩
    · exact fun ⟨k,v⟩ => ((rel i k).mp v).1
  · intro i
    constructor
    · rintro ⟨t,k,step,h⟩
      rcases ((rel _ _).mp h).2.2 with h | ⟨_,⟨hit,rfl⟩ | ⟨miss,rfl⟩⟩
      · exact h.1
      · exact (diff (agree step hit).symm).elim
      · obtain ⟨y,_,d⟩ := fn.2.2 i (late i t step)
        exact (miss ((agree step d).symm ▸ d)).elim
    · intro a
      have hi := (site.1.isOrdinal (ZF.modelsKP z)).transitive m hm i (sub _ a)
      obtain ⟨k,hk,v⟩ := fn.2.2 i (mn _ (sub _ a))
      letₛ t := ⟪r ↾ i⟫ using I
      exact ⟨t,k,⟨P,p,r,stem,v,ht⟩,(rel _ _).mpr ⟨hi,hk,Or.inl ⟨a,v⟩⟩⟩

/-- 即使准许 J 小的自适应候选集，所有可能的准确命中名单仍然相同。 -/
theoremₛ agreement_l (S : M.Domain → Prop) :
    ((∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ i, S i ↔ Match_l I ω J F U g i) ↔ OldBounded_l M ω S) ∧
    ((∃ H, M.IsSetFunctionFromTo I H F ω ∧ ∀ i, S i ↔ Hit_l I ω J F U H i) ↔ OldBounded_l M ω S) ∧
    ((∃ A, SmallRows_l I ω J F A ∧ ∀ i, S i ↔ Hit_l I ω J F U A i) ↔ OldBounded_l M ω S) := by
  have fromOld (old : OldBounded_l M ω S) :
      ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ i, S i ↔ Match_l I ω J F U g i := by
    obtain ⟨_,_,m,x,code⟩ := old
    obtain ⟨g,fn,get⟩ := site.exact_match_l Z all G m x
    exact ⟨g,fn,fun i => (code i).trans (get i).symm⟩
  have adapt (h : ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ i, S i ↔ Match_l I ω J F U g i) :
      ∃ H, M.IsSetFunctionFromTo I H F ω ∧ ∀ i, S i ↔ Hit_l I ω J F U H i := by
    obtain ⟨g,fn,get⟩ := h
    obtain ⟨H,f,read⟩ := site.by_length_l (U := U) Z fn
    exact ⟨H,f,fun i => (get i).trans (read i)⟩
  have small (h : ∃ H, M.IsSetFunctionFromTo I H F ω ∧ ∀ i, S i ↔ Hit_l I ω J F U H i) :
      ∃ A, SmallRows_l I ω J F A ∧ ∀ i, S i ↔ Hit_l I ω J F U A i := by
    obtain ⟨H,f,read⟩ := h
    exact ⟨H,site.prediction_small_l f,read⟩
  have close (h : ∃ A, SmallRows_l I ω J F A ∧ ∀ i, S i ↔ Hit_l I ω J F U A i) :
      OldBounded_l M ω S := by
    obtain ⟨A,a,get⟩ := h
    obtain ⟨m,X,b,r,hx⟩ := site.hits_old_l Z all G a
    exact ⟨m,X,b,r,fun i => (get i).trans (hx i)⟩
  exact ⟨⟨fun h => close (small (adapt h)),fromOld⟩,
    ⟨fun h => close (small h),fun h => adapt (fromOld h)⟩,
    ⟨close,fun h => small (adapt (fromOld h))⟩⟩

/-- 只要求覆盖 S，允许在 S 外也猜中。此时 S 无需在地面有编码。 -/
theoremₛ sparse_iff_l (S : M.Domain → Prop) :
    (∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ i, S i → Match_l I ω J F U g i) ↔
    ∃ m, M.mem m ω ∧ ∀ i, S i → M.mem i m := by
  constructor
  · rintro ⟨g,fn,h⟩
    obtain ⟨m,X,b,r,hit⟩ := (site.agreement_l Z all G _).1.mp ⟨g,fn,fun _ => Iff.rfl⟩
    exact ⟨m,b,fun i a => r _ ((hit _).mp (h i a))⟩
  · rintro ⟨m,b,h⟩
    obtain ⟨g,fn,hit⟩ := site.exact_match_l Z all G b (sub_refl_l _)
    exact ⟨g,fn,fun i a => (hit i).mpr (h i a)⟩

end Lv_site_d
end YesMetaZFC.Model.Forcing.Internal.Laver
