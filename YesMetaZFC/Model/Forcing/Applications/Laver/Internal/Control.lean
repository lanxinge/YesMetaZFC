import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Definable

/-! # 预定内部长度的预测阶段，再使所有候选失效

先在地面上沿一个给定关系逐项取值，再要求泛型经过该树干。
终止位置由调用者给定，不必在外部有限，也不用把外部谓词送入内部归纳。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project Multiverse FirstOrderSemantics
universe u
variable {M : Structure.{u}}
variable (I : kpair_convention_l.Interpretation M)

set_predicate Lp_script_d / lp_script_m (ω F A m r) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(r,m,ω) ∧ ∀ i ∈ m, ∀ t ∈ F, Formula.satisfies_isRestriction_iff(t,r,i) →
    ∀ k, Formula.satisfies_orderedPairMem_iff(i,k,r) → Formula.satisfies_orderedPairMem_iff(t,k,A)⟫

variable {I} {ω J F B R A H m : M.Domain}
variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
  (all : Lp_family_d I ω J F B) (count : ∃ d : Nat → M.Domain, Function.Surjective d)
namespace Lv_site_d
include Z site

/-- 有内部表示的全域关系可连续执行任意内部有限步。 -/
theoremₛ play_l (next : ∀ t, M.mem t F → ∃ k, M.mem k ω ∧ M.PairMember I t k A) :
    ∀ m, M.mem m ω → ∃ r, Lp_script_d I ω F A m r := by
  have z := ZFC.models_zf_l Z
  have ord := site.1.isOrdinal (ZF.modelsKP z)
  apply site.1.induction (fun m => ∃ r, Lp_script_d I ω F A m r)
  · letₛ T := ⟪m ∈ ω | ∃ r, Lp_script_d(ω,F,A,m,r)⟫ using I
    exact ⟨T,hT⟩
  · intro o empty
    exact ⟨o,⟨⟨fun x h => (empty x h).elim,fun _ _ _ p => (p.elim fun x h => empty x h.2).elim⟩,
      fun i => ⟨fun h => (empty i h).elim,fun ⟨_,x,_,h⟩ => (empty x h).elim⟩,
      fun i h => (empty i h).elim⟩,fun i h => (empty i h).elim⟩
  · intro i hi prev j sj
    obtain ⟨r,fn,played⟩ := prev
    obtain ⟨x,hx,answer⟩ := next r ((site.2.2.2.1 _).mpr ⟨i,hi,fn⟩)
    obtain ⟨n,v,_,fv,len,p,e⟩ := ZF.fseq_end_exists_l I z site.1 hi fn hx
    have hp := e.prefix_sequence.2.2.2.eq z.1 fn.2.1
    subst p
    have hn := e.source.2.2.2.eq z.1 fv.2.1
    subst n
    have eq := z.1.eq_of_same_members len j (fun a => (e.length_successor a).trans (sj a).symm)
    subst j
    refine ⟨v,fv,?_⟩
    intro u hu t ft cut y value
    rcases (e.length_successor u).mp hu with ui | a
    · exact played u ui t ft (e.prefix_restriction.trans cut ((ord.mem hi).transitive u ui))
        y ((e.prefix_restriction.2 u y).mpr ⟨ui,value⟩)
    · have eq := z.1.eq_of_same_members u i a
      subst u
      obtain rfl := cut.eq z.1 e.prefix_restriction
      obtain rfl := fv.1.2 _ _ _ value e.last_value
      exact answer

include all count

/-- 先完全遵照 A 到 m，再在每一步严格超过 H 对前史给出的数字。 -/
theoremₛ switch_l (hm : M.mem m ω)
    (next : ∀ t, M.mem t F → ∃ k, M.mem k ω ∧ M.PairMember I t k A)
    (limit : M.IsSetFunctionFromTo I H F ω) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      (M.mem i m → M.PairMember I t k A) ∧
      (¬ M.mem i m → ∀ y, M.PairMember I t y H → M.mem y k) := by
  obtain ⟨D,L⟩ := site.cones_l Z
  obtain ⟨r,fn,played⟩ := site.play_l Z next m hm
  have fr := (L.seq r).mpr ⟨m,hm,fn⟩
  obtain ⟨T,c,root,_⟩ := L.cut_l L.full_l fr
  obtain ⟨P,p,_⟩ := L.complete_l c root
  obtain ⟨Y,small,above⟩ := site.lower_table_l Z limit
  obtain ⟨Q,q,_,pass⟩ := L.thin_rows_l small p
  have b := (all Q).mpr ⟨r,q⟩
  obtain ⟨d,onto⟩ := count
  obtain ⟨U,g,v⟩ := internal_generic_l (site.order_l.cond_l L.zf) d onto b
    (fun h => KP.mem_irrefl_d L.kp B (h ▸ b))
  have late := site.before_stem_l Z all g v q hm fn pass
  refine ⟨U,g,?_⟩
  intro i t k step
  obtain ⟨_,hk,ft,_⟩ := step.history_l site Z
  constructor
  · intro before
    obtain ⟨x,_,ix⟩ := fn.2.2 i before
    have z := L.zf
    letₛ s := ⟪r ↾ i⟫ using I
    have here : Lp_step_l I ω J F U i s x := ⟨Q,v,r,q,ix,hs⟩
    obtain ⟨rfl,rfl⟩ := step.unique_l Z site all g here
    exact played i before _ ft hs _ ix
  · exact fun after y ty => above t k y ft hk ty (fun a => after (late _ _ _ step a))

variable {Δ : Logic.FirstOrder.SortContext ℒ}

/-- 以同一条可定义规则负责 m 以前的全部预测，此后任何可定义规则都低估下一位。 -/
theoremₛ named_start_l (hm : M.mem m ω) (sat : Mv_saturated_d (model_l M))
    (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    {X} (space : M.IsFunctionSpace I X F ω) {g} (seed : Named_l η X g) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      (M.mem i m → M.PairMember I t k g) ∧
      (¬ M.mem i m → ∀ p, Named_l η X p → ∀ y, M.PairMember I t y p → M.mem y k) := by
  obtain ⟨H,fn,bound⟩ := predictor_bound_l Z site.1 sat η space
  obtain ⟨U,G,run⟩ := site.switch_l Z all count hm ((space g).mp seed.1).2.2 fn
  have ord := site.1.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z))
  refine ⟨U,G,fun i t k step => ⟨(run i t k step).1,?_⟩⟩
  intro late p named y guess
  obtain ⟨_,hk,ft,_⟩ := step.history_l site Z
  obtain ⟨h,_,th⟩ := fn.2.2 t ft
  exact (ord.mem hk).transitive h ((run i t k step).2 late h th) _ (bound _ _ th p named y guess)

/-- 允许把预先指定的规则自身加入有限参数时，起点可任选。 -/
theoremₛ anchored_start_l (hm : M.mem m ω) (sat : Mv_saturated_d (model_l M))
    (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    {g} (fn : M.IsSetFunctionFromTo I g F ω) :
    let a := η.pushFree (sort := SetSort.set) g
    ∃ X, M.IsFunctionSpace I X F ω ∧ ∃ U, Generic_d M B R B U ∧
      ∀ i t k, Lp_step_l I ω J F U i t k →
        (M.mem i m ↔ ∃ p, Named_l a X p ∧ M.PairMember I t k p) ∧
        (¬ M.mem i m → ∀ p, Named_l a X p → ∀ y, M.PairMember I t y p → M.mem y k) := by
  let a := η.pushFree (sort := SetSort.set) g
  obtain ⟨X,space⟩ := ZF.exists_functionSpace (ZFC.models_zf_l Z) I F ω
  have seed : Named_l a X g :=
    ⟨(space _).mpr fn,.equal (sort := SetSort.set) (.bvar .here) (.fvar .here),rfl,fun _ _ h => h⟩
  obtain ⟨U,G,run⟩ := site.named_start_l Z all count hm sat a space seed
  refine ⟨X,space,U,G,fun i t k step => ?_⟩
  obtain ⟨first,last⟩ := run i t k step
  refine ⟨⟨fun early => ⟨g,seed,first early⟩,?_⟩,last⟩
  rintro ⟨p,named,hit⟩
  exact Classical.byContradiction fun late =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) k (last late p named k hit)

end Lv_site_d
end YesMetaZFC.Model.Forcing.Internal.Laver
