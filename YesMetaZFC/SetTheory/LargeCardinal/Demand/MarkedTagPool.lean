import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 对全部有限标签的一次性实际测度推前 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Td_tag_index_d / td_tag_index_m (n L A k s t) in M :=
  ⟪kpair0_sat_l(k,s,t) ∧ Fn0_d(n,L,s) ∧ Fn0_d(n,A,t)⟫

set_predicate Td_tag_source_d / td_tag_source_m (o F U₀ n s U) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(n,o) ∧ Formula.satisfies_extensionalEq_iff_eq(U,U₀)) ∨
      rd_entry0_sat_l(s,U,F)⟫

set_predicate Td_tag_push_row_d / td_tag_push_row_m (o L A B P F U₀ k V) in M :=
  ⟪∃ n s t X Y U f, Td_tag_index_d(n,L,A,k,s,t) ∧
      (∀ x, x ∈ X ↔ Fn0_d(n,B,x)) ∧ (∀ y, y ∈ Y ↔ Fn0_d(n,P,y)) ∧
      Td_tag_source_d(o,F,U₀,n,s,U) ∧ Td_tag_map_d(t,n,P,X,Y,f) ∧ Ed_push_d(X,Y,U,f,V)⟫

structure Td_tag_measure_pool_d (ω o L A B P T F U₀ K G U_t : M.Domain) : Prop where
  domain : ∀ k, M.mem k K ↔ ∃ n s t, M.mem n ω ∧ M.mem s T ∧ Td_tag_index_d n L A k s t
  function : M.IsSetFunctionFromTo I G K U_t
  range : ∀ V, M.mem V U_t ↔ ∃ k, Rd_entry_d k V G
  countable : M.CardinalLessOrEqual I U_t ω
  row : ∀ k V, Rd_entry_d k V G → Td_tag_push_row_d o L A B P F U₀ k V

/-- 原池的一行及其零维情况都提供真实载体和同一完备界。 -/
theorem Td_measure_pool_d.source_l {ω χ o L A J B γ S F U₀ Uₚ n s U : M.Domain}
    (pool : Td_measure_pool_d Z ω χ o L A J B γ S F U₀ Uₚ)
    (fs : Fn0_d n A s) (src : Td_tag_source_d o F U₀ n s U) :
    ∃ X, M.IsFunctionSpace I X n B ∧ FilterZF.Maximal_d (ℳ := M) X U ∧ Ed_complete_d χ X U := by
  rcases src with ⟨rfl,rfl⟩ | entry
  · obtain_dep ⟨X,hX,ultra,complete⟩ := pool.zero
    exact ⟨X,hX,ultra,complete χ⟩
  · obtain_dep ⟨l,X,_,_,_,fl,hX,ultra,complete,_,_⟩ := pool.measures s U entry
    have eq := (fn0_function_l (ZF.modelsKP Z) fl).2.1.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fs).2.1
    exact ⟨X,eq ▸ hX,ultra,complete⟩

/-- 取出实际推前行时同时读得原池的完备界；载体按长度唯一。 -/
theorem Td_tag_push_row_d.measure_l {ω χ o L A B P J γ S F U₀ Uₚ L' k V : M.Domain}
    (r : Td_tag_push_row_d o L A B P F U₀ k V)
    (pool : Td_measure_pool_d Z ω χ o L' L J B γ S F U₀ Uₚ) :
    ∃ n s t X Y U f, Td_tag_index_d n L A k s t ∧
      M.IsFunctionSpace I X n B ∧ M.IsFunctionSpace I Y n P ∧
      Td_tag_source_d o F U₀ n s U ∧ Td_tag_map_d t n P X Y f ∧ Ed_push_d X Y U f V ∧
      FilterZF.Maximal_d (ℳ := M) X U ∧ FilterZF.Maximal_d (ℳ := M) Y V ∧
      Ed_complete_d χ X U ∧ Ed_complete_d χ Y V := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨n,s,t,X,Y,U,f,index,hX,hY,src,map,push⟩ := r
  have word₀ : M.IsFunctionSpace I X n B := fun x => (hX x).trans
    ⟨fn0_function_l kp,fn0_of_function_l kp⟩
  have word₁ : M.IsFunctionSpace I Y n P := fun x => (hY x).trans
    ⟨fn0_function_l kp,fn0_of_function_l kp⟩
  obtain_dep ⟨X₀,word,ultra,complete⟩ := pool.source_l Z index.2.1 src
  have e := Z.1.eq_of_same_members X₀ X fun x => (word x).trans (word₀ x).symm
  subst X₀
  obtain_dep ⟨V',push',ultra'⟩ := ed_push_measure_l Z ultra map.2
  have eq := Z.1.eq_of_same_members V' V fun x => (push' x).trans (push x).symm
  exact_pack ⟨n,s,t,X,Y,U,f,index,word₀,word₁,src,map,push,ultra,eq ▸ ultra',
    complete,ed_push_complete_l Z ultra.1 map.2 push complete⟩

/-- 所有合法标记与同长标签组成实际可数索引集。零维使用原主超滤，
    正长度使用本次固定复制所得的前缀测度。 -/
theorem td_tag_measure_pool_l (CM : M.Models ZFC)
    {ω χ o L A B P T J H γ C G₀ F U₀ Uₚ S L' : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I T ω) (tag : M.CardinalLessOrEqual I A ω)
    (pair : M.IsCartesianProduct I P A B)
    (fib : Td_fiber_table_d Z o L J B H γ T F U₀ C G₀)
    (pool : Td_measure_pool_d Z ω χ o L' L J B γ S F U₀ Uₚ) :
    ∃ K G U_t, Td_tag_measure_pool_d Z ω o L A B P T F U₀ K G U_t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨U,words⟩ := ZF.fseq_space_exists_l I Z hw A
  obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I T U
  have qsmall := ZF.countable_product_l I Z hw small (ZF.countable_fseq_l I Z hw tag words) prod
  let ρ : Env M 4 := ⟨fun i => [T,A,L,ω].get i,fun _ => ω⟩
  let ψ : UnarySchema 4 := {code := closedₛ Formula.existsMem (.bound 4) (.existsMem (.bound 2) (.existsE
    (td_tag_index_m (.bound 2) (.bound 6) (.bound 5) (.bound 3) (.bound 1) .newest)))}
  have sat k : ψ.denote ρ k ↔ ∃ n s t, M.mem n ω ∧ M.mem s T ∧ Td_tag_index_d n L A k s t := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,
      td_tag_index_sat_l Z.1]
    constructor
    · rintro ⟨n,nw,s,sT,t,h⟩
      exact_pack ⟨n,s,t,nw,sT,h⟩
    · rintro ⟨n,s,t,nw,sT,h⟩
      exact_pack ⟨n,nw,s,sT,t,h⟩
  obtain_dep ⟨K,sep⟩ := ZF.separation_exists_d Z ψ ρ Q
  have domain k : M.mem k K ↔ ∃ n s t, M.mem n ω ∧ M.mem s T ∧ Td_tag_index_d n L A k s t := by
    refine (sep k).trans ⟨fun h => (sat k).mp h.2,?_⟩
    rintro ⟨n,s,t,nw,sT,h⟩
    exact ⟨(prod k).mpr ⟨s,sT,t,(words t).mpr ⟨n,nw,fn0_function_l kp h.2.2⟩,h.1⟩,
      (sat k).mpr ⟨n,s,t,nw,sT,h⟩⟩
  obtain_dep ⟨e,ei⟩ := ZF.exists_inclusionInjection Z I (source := K) (target := Q) (fun k hk => ((sep k).mp hk).1)
  obtain_dep ⟨j,ji⟩ := qsmall
  obtain_dep ⟨l,ksmall⟩ := ZF.exists_compositionInjection Z I ei ji
  let η : Env M 7 := ⟨fun i => [U₀,F,P,B,A,L,o].get i,fun _ => o⟩
  let φ : BinarySchema 7 := {code := closedₛ (td_tag_push_row_m (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read k V : φ.denote η k V ↔ Td_tag_push_row_d o L A B P F U₀ k V := readₛ td_tag_push_row_sat_l Z.1 ..
  obtain_dep ⟨C',G,fn,graph⟩ := ZFC.collect_choice_l I CM φ η K (by
    intro k hk
    obtain_dep ⟨n,s,t,nw,sT,index⟩ := (domain k).mp hk
    have source : ∃ U, Td_tag_source_d o F U₀ n s U := by
      classical
      by_cases eq : n = o
      · exact ⟨U₀,.inl ⟨eq,rfl⟩⟩
      · obtain_dep ⟨R,_,sR⟩ := fib.function.2.2 s sT
        obtain_dep ⟨l,_,_,fl,_,hit⟩ := fib.section_at s R sR
        have e := (fn0_function_l kp fl).2.1.eq Z.1 (fn0_function_l kp index.2.1).2.1
        subst l
        rcases hit with ⟨e,_⟩ | ⟨U,sU,_⟩
        · exact (eq e).elim
        · exact ⟨U,.inr sU⟩
    obtain_dep ⟨U,src⟩ := source
    obtain_dep ⟨X,hX,ultra,_⟩ := pool.source_l Z index.2.1 src
    obtain_dep ⟨Y,hY⟩ := ZF.exists_functionSpace Z I n P
    obtain_dep ⟨f,map⟩ := td_tag_map_l Z pair index.2.2 hX hY
    obtain_dep ⟨V,push,_⟩ := ed_push_measure_l Z ultra map.2
    exact ⟨V,(read k V).mpr ⟨n,s,t,X,Y,U,f,index,
      fun x => (hX x).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,
      fun x => (hY x).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,src,map,push⟩⟩)
  obtain_dep ⟨U_t,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have f : M.IsSetFunctionFromTo I G K U_t :=
    ⟨fn.1,fn.2.1,fun k hk => (fn.2.2 k hk).imp fun V h => ⟨(range V).mpr ⟨k,h.2⟩,h.2⟩⟩
  have sur : M.IsSetSurjectiveOnto I G K U_t := fun V hV =>
    ((range V).mp hV).imp fun k h => ⟨f.input_mem_of_pairMember h,h⟩
  obtain_dep ⟨j',ji'⟩ := ZFC.surjection_bound_l I CM f sur
  exact_pack ⟨K,G,U_t,domain,f,range,ZF.exists_compositionInjection Z I ji' ksmall,
    fun k V h => (read k V).mp (graph k V h)⟩

/-- 池中每个元素都是在其真实有限维数上的实际超滤子，并继承原完备界。 -/
theorem Td_tag_measure_pool_d.members_l
    {ω χ o L A B P T F U₀ K G U_t L' J γ S Uₚ V : M.Domain}
    (tab : Td_tag_measure_pool_d Z ω o L A B P T F U₀ K G U_t)
    (old : Td_measure_pool_d Z ω χ o L' L J B γ S F U₀ Uₚ) (hV : M.mem V U_t) :
    ∃ n Y, M.mem n ω ∧ M.IsFunctionSpace I Y n P ∧
      FilterZF.Maximal_d (ℳ := M) Y V ∧ Ed_complete_d χ Y V := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨k,kV⟩ := (tab.range V).mp hV
  obtain_dep ⟨m,r,v,mw,_,j⟩ := (tab.domain k).mp (tab.function.input_mem_of_pairMember kV)
  obtain_dep ⟨n,s,t,X,Y,U,f,i,_,y,_,_,_,_,ultra,_,complete⟩ := (tab.row k V kV).measure_l Z old
  have eq := (kpair_injective_l M i.1 j.1).1
  subst r
  have e := (fn0_function_l kp i.2.1).2.1.eq Z.1 (fn0_function_l kp j.2.1).2.1
  exact_pack ⟨n,Y,e.symm ▸ mw,y,ultra,complete⟩

private theorem td_measure_project_l {ω χ o L A J B γ S F U₀ Uₚ n m s t U V X Y : M.Domain}
    (pool : Td_measure_pool_d Z ω χ o L A J B γ S F U₀ Uₚ)
    (empty : ∀ x, ¬ M.mem x o) (fs : Fn0_d n A s) (ft : Fn0_d m A t)
    (sub : M.MemberSubset s t)
    (src : Td_tag_source_d o F U₀ n s U) (dst : Td_tag_source_d o F U₀ m t V)
    (words : M.IsFunctionSpace I X n B) (later : M.IsFunctionSpace I Y m B)
    (u : FilterZF.Maximal_d (ℳ := M) X U) (v : FilterZF.Maximal_d (ℳ := M) Y V) :
    ∀ D, M.MemberSubset D X → ∃ E,
      (∀ a, M.mem a E ↔ M.mem a Y ∧ ∃ b, M.mem b D ∧ M.MemberSubset b a) ∧
      (M.mem D U ↔ M.mem E V) := by
  classical
  by_cases eq : n = o
  · subst n
    have only x (hx : M.mem x X) : x = o := by
      apply Z.1.eq_of_same_members x o
      intro p
      refine iff_of_false ?_ (empty p)
      intro hp
      obtain_dep ⟨i,b,pr⟩ := ((words x).mp hx).1.1 p hp
      exact empty i (((words x).mp hx).input_mem_of_pairMember ⟨p,pr,hp⟩)
    intro D dx
    let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
    let φ : UnarySchema 1 := {code := closedₛ Formula.existsMem (.bound 1) (Formula.subset .newest (.bound 1))}
    obtain_dep ⟨E,sep⟩ := ZF.separation_exists_d Z φ ρ Y
    have law a : M.mem a E ↔ M.mem a Y ∧ ∃ b, M.mem b D ∧ M.MemberSubset b a := by
      apply (sep a).trans
      simp only [schema_read, φ,Formula.satisfies_existsMem_iff,Formula.satisfies_subset_iff]
      rfl
    refine ⟨E,law,⟨?_,?_⟩⟩
    · intro dU
      obtain_dep ⟨b,bD⟩ := u.2.1 D dU
      have oD := only b (dx b bD) ▸ bD
      have whole := Z.1.eq_of_same_members E Y fun a =>
        (law a).trans ⟨And.left, fun ay => ⟨ay,o,oD,fun x hx => (empty x hx).elim⟩⟩
      exact whole.symm ▸ v.1.2.1
    · intro eV
      obtain_dep ⟨a,aE⟩ := v.2.1 E eV
      obtain_dep ⟨_,b,bD,_⟩ := (law a).mp aE
      have whole := Z.1.eq_of_same_members D X fun x =>
        ⟨dx x,fun xX => (only b (dx b bD)).trans (only x xX).symm ▸ bD⟩
      exact whole.symm ▸ u.1.2.1
  · have mo : m ≠ o := by
      intro e
      subst m
      refine eq (Z.1.eq_of_same_members n o (fun i => iff_of_false ?_ (empty i)))
      intro ni
      obtain_dep ⟨a,_,ia⟩ := fs.2.1 i ni
      exact empty i (ft.bound_l (ia.elim fun p h => ⟨p,h.1,sub p h.2⟩)).1
    exact pool.project s t U V (src.resolve_left fun h => eq h.1) (dst.resolve_left fun h => mo h.1)
      sub n m X Y fs ft words later

/-- 相容标记和标签的实际测度行满足同长前缀投影，包含从零维投影。 -/
theorem Td_tag_measure_pool_d.project_l
    {ω χ o L A B P T F U₀ K G U_t L' J γ S Uₚ n m k l s t a b V W : M.Domain}
    (tab : Td_tag_measure_pool_d Z ω o L A B P T F U₀ K G U_t)
    (pool : Td_measure_pool_d Z ω χ o L' L J B γ S F U₀ Uₚ)
    (empty : ∀ x, ¬ M.mem x o) (i : Td_tag_index_d n L A k s a) (j : Td_tag_index_d m L A l t b)
    (st : M.MemberSubset s t) (ab : M.MemberSubset a b)
    (kV : Rd_entry_d k V G) (lW : Rd_entry_d l W G) :
    ∃ X Y, M.IsFunctionSpace I X n P ∧ M.IsFunctionSpace I Y m P ∧
      ∀ D, M.MemberSubset D X → ∃ E,
        (∀ y, M.mem y E ↔ M.mem y Y ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
        (M.mem D V ↔ M.mem E W) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨n',s',a',D,X,U,f,i',d,x,src,tag,push,u,_,_,_⟩ := (tab.row k V kV).measure_l Z pool
  obtain_dep ⟨m',t',b',E,Y,U',g,j',e,y,dst,tag',push',v,_,_,_⟩ := (tab.row l W lW).measure_l Z pool
  obtain_dep ⟨es,ea⟩ := kpair_injective_l M i'.1 i.1
  obtain_dep ⟨et,eb⟩ := kpair_injective_l M j'.1 j.1
  subst s' a' t' b'
  have en := (fn0_function_l kp i'.2.1).2.1.eq Z.1 (fn0_function_l kp i.2.1).2.1
  have em := (fn0_function_l kp j'.2.1).2.1.eq Z.1 (fn0_function_l kp j.2.1).2.1
  subst n' m'
  exact ⟨X,Y,x,y,Td_tag_map_d.project_l Z i.2.2 j.2.2 ab d e x y tag tag' push push'
    (td_measure_project_l Z pool empty i.2.1 j.2.1 st src dst d e u v)⟩

end YesMetaZFC.SetTheory.LargeCardinal
