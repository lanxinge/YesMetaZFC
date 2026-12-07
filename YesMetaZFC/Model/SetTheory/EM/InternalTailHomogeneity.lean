import YesMetaZFC.Model.SetTheory.EM.InternalParameters
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DefinableColors
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Card.FiniteSequenceNumbering

section _merged_0_InternalTailColors
/-! # 内部项的回归与同值着色

直接读取由公式码给出的原弱 Skolem 值。着色输入是实际的参数模板和序数列，
无须为每个内部元数生成外部公式。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ep_reg_d / ep_reg_m (ω c X u o p l w h s) in M using I :=
  ⟪∃ x a, ep_eval_sat_l(ω, c, X, u, o, p, l, w, s, x) ∧ rd_entry0_sat_l(h, a, s) ∧ x ∈ a⟫


variable (I : kpair_convention_l.Interpretation M) in
/-- 先从全列取首块与末块，再接合头部和末块作为第二个求值输入。 -/
set_predicate Ep_eq_d / ep_eq_m (ω κ c X u o p l w h n k s) in M using I :=
  ⟪∃ a v t₀ t₁ x, Formula.satisfies_isRestriction_iff(a, s, h) ∧ fs_tail_sat_l(k, n, s, v) ∧
    Formula.satisfies_isRestriction_iff(t₀, s, k) ∧ Formula.satisfies_isFunctionFromTo_iff(t₁, k, κ) ∧
    Formula.satisfies_isRestriction_iff(a, t₁, h) ∧ fs_tail_sat_l(h, n, t₁, v) ∧
    ep_eval_sat_l(ω, c, X, u, o, p, l, w, t₀, x) ∧ ep_eval_sat_l(ω, c, X, u, o, p, l, w, t₁, x)⟫


structure Ep_task_d (j d h n k l w : M.Domain) : Prop where
  code : ∃ a b c e, KPair_d M j d a ∧ KPair_d M a h b ∧ KPair_d M b n c ∧ KPair_d M c k e ∧ KPair_d M e l w

set_predicate Ep_task_formula_d / ep_task_m (j b h n k l w) in M satisfies ep_task_formula_l :=
  ⟪∃ v a t e, kpair0_sat_l(j, b, v) ∧ kpair0_sat_l(v, h, a) ∧ kpair0_sat_l(a, n, t) ∧ kpair0_sat_l(t, k, e) ∧
    kpair0_sat_l(e, l, w)⟫

theorem ep_task_sat_l (hE : Extensional M) {d} (σ : Env M d) (j b h n k l w : Term d) :
    Formula.satisfies σ (ep_task_m j b h n k l w) ↔
      Ep_task_d (j.eval σ) (b.eval σ) (h.eval σ) (n.eval σ) (k.eval σ) (l.eval σ) (w.eval σ) := by
  simp only [ep_task_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    kpair0_sat_l hE,Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h⟩,Ep_task_d.code⟩

theorem Ep_task_d.unique_l {j d h n k l w d' h' n' k' l' w' : M.Domain}
    (a : Ep_task_d j d h n k l w) (b : Ep_task_d j d' h' n' k' l' w') :
    d = d' ∧ h = h' ∧ n = n' ∧ k = k' ∧ l = l' ∧ w = w' := by
  obtain_dep ⟨q,r,s,t,jq,qr,rs,st,tv⟩ := a.code
  obtain_dep ⟨q',r',s',t',jq',qr',rs',st',tv'⟩ := b.code
  obtain ⟨eq,rfl⟩ := kpair_injective_l M jq jq'
  obtain ⟨eh,rfl⟩ := kpair_injective_l M qr qr'
  obtain ⟨en,rfl⟩ := kpair_injective_l M rs rs'
  obtain ⟨ek,rfl⟩ := kpair_injective_l M st st'
  exact ⟨eq,eh,en,ek,kpair_injective_l M tv tv'⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ep_test_d / ep_test_m (ω κ c X u o p j s) in M using I :=
  ⟪∃ b h n k l w m, ep_task_sat_l(j, b, h, n, k, l, w) ∧ Formula.satisfies_isOrdinalAddition_iff(m, h, n) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(b, o) ∧ ep_reg_sat_l(ω, c, X, u, o, p, l, w, h, s)) ∨
    ((¬ Formula.satisfies_extensionalEq_iff_eq(b, o)) ∧ ep_eq_sat_l(ω, κ, c, X, u, o, p, l, w, h, n, m, s)))⟫


end YesMetaZFC.SetTheory.Internal
end _merged_0_InternalTailColors

section _merged_1_InternalTailHomogeneity
/-! # 所有内部项的同时尾部齐化 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

noncomputable def Ep_tuple_d (I : kpair_convention_l.Interpretation M) (n H s : M.Domain) : Prop :=
  Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence I s n

/-- 回归与同值检验共享同一实际齐化集，参数模板与元数都从内部集合读取。 -/
structure Ep_homogeneous_d (I : kpair_convention_l.Interpretation M)
    (ω κ c X u o p T W H : M.Domain) : Prop where
  reg : ∀ h n k l w, M.mem h ω → M.mem n ω → M.mem l T → M.mem w W →
    M.IsOrdinalAddition I k h n → ∀ s t, Ep_tuple_d I k H s → Ep_tuple_d I k H t →
      (Ep_reg_d I ω c X u o p l w h s ↔ Ep_reg_d I ω c X u o p l w h t)
  eq : ∀ h n k m l w, M.mem h ω → M.mem n ω → M.mem l T → M.mem w W →
    M.IsOrdinalAddition I k h n → M.IsOrdinalAddition I m k n →
    ∀ s t, Ep_tuple_d I m H s → Ep_tuple_d I m H t →
      (Ep_eq_d I ω κ c X u o p l w h n k s ↔ Ep_eq_d I ω κ c X u o p l w h n k t)

private theorem ep_task_pool_l (z : M.Models ZF) {ω T W μ : M.Domain}
    (hw : M.IsOmega ω) (hm : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP z)) ω μ)
    (smallT : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) T μ)
    (smallW : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) W μ) :
    ∃ J, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) J μ ∧
      (∀ j, M.mem j J → ∃ d h n k l w,
        M.mem d ω ∧ M.mem h ω ∧ M.mem n ω ∧ M.mem k ω ∧ M.mem l T ∧ M.mem w W ∧ Ep_task_d j d h n k l w) ∧
      ∀ d h n k l w, M.mem d ω → M.mem h ω → M.mem n ω → M.mem k ω → M.mem l T → M.mem w W →
        ∃ j, M.mem j J ∧ Ep_task_d j d h n k l w := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨V,hV⟩ := ZF.exists_cartesianProduct z I T W
  obtain ⟨D₀,p₀⟩ := ZF.exists_cartesianProduct z I ω V
  obtain ⟨D₁,p₁⟩ := ZF.exists_cartesianProduct z I ω D₀
  obtain ⟨D₂,p₂⟩ := ZF.exists_cartesianProduct z I ω D₁
  obtain ⟨J,p₃⟩ := ZF.exists_cartesianProduct z I ω D₂
  have small {Y D : M.Domain} (prod : M.IsCartesianProduct I D ω Y) (h : M.CardinalLessOrEqual I Y μ) :=
    ZF.infinite_product_l I z hw hm hm.2 h prod
  refine ⟨J,small p₃ (small p₂ (small p₁ (small p₀ (ZF.infinite_product_l I z hw hm smallT smallW hV)))),?_,?_⟩
  · intro j hj
    obtain_dep ⟨d,hd,a,ha,ja⟩ := (p₃ j).mp hj
    obtain_dep ⟨h,hh,b,hb,ab⟩ := (p₂ a).mp ha
    obtain_dep ⟨n,hn,c,hc,bc⟩ := (p₁ b).mp hb
    obtain_dep ⟨k,hk,e,he,ce⟩ := (p₀ c).mp hc
    obtain_dep ⟨l,hl,w,hw,ew⟩ := (hV e).mp he
    exact_pack ⟨d,h,n,k,l,w,hd,hh,hn,hk,hl,hw,⟨a,b,c,e,ja,ab,bc,ce,ew⟩⟩
  · intro d h n k l w hd hh hn hk hl hw
    obtain_dep ⟨e,ew⟩ := I.total l w
    obtain_dep ⟨c,ce⟩ := I.total k e
    obtain_dep ⟨b,bc⟩ := I.total n c
    obtain_dep ⟨a,ab⟩ := I.total h b
    obtain_dep ⟨j,ja⟩ := I.total d a
    exact ⟨j,(p₃ j).mpr ⟨d,hd,a,(p₂ a).mpr ⟨h,hh,b,(p₁ b).mpr ⟨n,hn,c,
      (p₀ c).mpr ⟨k,hk,e,(hV e).mpr ⟨l,hl,w,hw,ew⟩,ce⟩,bc⟩,ab⟩,ja⟩,⟨a,b,c,e,ja,ab,bc,ce,ew⟩⟩

/-- 真实小模板池同时产生两类着色。可以在原不可分辨集内部选取齐化集。 -/
theorem ep_homogeneous_l (z : M.Models ZF) {ω κ c X B u U H₀ μ T C : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (measure : Nm_measure_d κ U) (large : M.mem H₀ U)
    (hμκ : M.mem μ κ) (hμ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP z)) ω μ)
    (hB : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP z)) ω C)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) T C ω) :
    ∃ A o p W H, Ep_alphabet_d ω B A o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP z)) ω A W ∧
      M.mem H U ∧ M.MemberSubset H H₀ ∧ Ep_homogeneous_d (kp_pair_l (ZF.modelsKP z)) ω κ c X u o p T W H := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain_dep ⟨A,o,p,alphabet,ho,hp⟩ := ep_alphabet_l z (B := B) hw
  obtain_dep ⟨W,words⟩ := ZF.fseq_space_exists_l I z hw A
  obtain_dep ⟨f,hf⟩ := scode_countable_l I z hw codes
  obtain_dep ⟨g,hg⟩ := hμ.2
  have csmall := ZF.exists_compositionInjection z I hf hg
  have tsmall := ZF.infinite_product_l I z hw hμ csmall hμ.2 labels
  have wsmall := ZF.fseq_bound_l I z hw hμ (alphabet.bound_l z hw ho hp hμ hB) words
  obtain_dep ⟨J,⟨e,ie⟩,decode,encode⟩ := ep_task_pool_l z hw hμ tsmall wsmall
  obtain_dep ⟨S,tuples⟩ := ZF.fseq_space_exists_l I z hw κ
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet z S
  let θ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  let ψ : BinarySchema 0 := {
    code := closedₛ set[2] ⟪∃ b h n l w, ⌜ep_task_m⌝ₚ(⌜(.bound 1 : Term 2)⌝ₛ,b,h,n,⌜(.newest : Term 2)⌝ₛ,l,w)⟫ }
  have ar j k : ψ.denote θ j k ↔ ∃ b h n l w, Ep_task_d j b h n k l w := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,ep_task_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨K,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote z I ψ θ (source := J) (target := ω) (by
    intro j hj
    obtain_dep ⟨b,h,n,k,l,w,_,_,_,_,_,_,task⟩ := decode j hj
    exact ⟨k,(ar j k).mpr ⟨b,h,n,l,w,task⟩⟩) (by
    intro j _ a b ha hb
    obtain_dep ⟨d,h,n,l,w,ta⟩ := (ar j a).mp ha
    obtain_dep ⟨d',h',n',l',w',tb⟩ := (ar j b).mp hb
    exact (ta.unique_l tb).2.2.2.1) (by
    intro j a hj ha
    obtain_dep ⟨d,h,n,k,l,w,_,_,_,hk,_,_,task⟩ := decode j hj
    obtain_dep ⟨d',h',n',l',w',ta⟩ := (ar j a).mp ha
    exact (task.unique_l ta).2.2.2.1 ▸ hk)
  let σ : Env M 7 := ⟨fun i => [ω,κ,c,X,u,o,p].get i,fun _ => ω⟩
  let φ : BinarySchema 7 := {
    code := closedₛ ep_test_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 1) .newest }
  obtain_dep ⟨F,col,readCol⟩ := mh_defined_colors_l z (J := J) power φ σ
  obtain_dep ⟨H₁,hH₁,all⟩ := mh_simultaneous_l z hw ord measure.ultra measure.normal measure.complete
    tuples power hμκ ie (fn0_of_function_l kp fn) col
  obtain_dep ⟨H,inter⟩ := KP.intersection_exists_d kp H₁ H₀
  have hHU := FilterZF.inter_mem_d measure.ultra.1 hH₁ large inter
  have mono : M.MemberSubset H H₁ := fun x hx => ((inter x).mp hx).1
  have test {j d h n k l w m s : M.Domain} (task : Ep_task_d j d h n k l w)
      (hn : M.mem n ω) (add : M.IsOrdinalAddition I m h n) :
      φ.denote σ j s ↔ ((d = o ∧ Ep_reg_d I ω c X u o p l w h s) ∨
        (d ≠ o ∧ Ep_eq_d I ω κ c X u o p l w h n m s)) := by
    apply (BinarySchema.read_open _ _ σ j s).trans
    refine (ep_test_sat_l I z.1 ((σ.push j).push s) ..).trans ⟨?_,?_⟩
    · rintro ⟨d',h',n',k',l',w',m',task',add',result⟩
      obtain_dep ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := task.unique_l task'
      obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique z I h (hw.members_areOrdinals kp n hn)
      exact ((unique m' add').trans (unique m add).symm) ▸ result
    · intro result
      exact_pack ⟨d,h,n,k,l,w,m,task,add,result⟩
  have same {d h n k l w : M.Domain} (hd : M.mem d ω) (hh : M.mem h ω) (hn : M.mem n ω)
      (hk : M.mem k ω) (hl : M.mem l T) (hw₀ : M.mem w W) (s t : M.Domain)
      (hs : Ep_tuple_d I k H s) (ht : Ep_tuple_d I k H t) :
      ∃ j, Ep_task_d j d h n k l w ∧ (φ.denote σ j s ↔ φ.denote σ j t) := by
    obtain_dep ⟨j,hj,task⟩ := encode d h n k l w hd hh hn hk hl hw₀
    have arity := (read j k).mpr ⟨hj,(ar j k).mpr ⟨d,h,n,l,w,task⟩⟩
    obtain_dep ⟨D,_,color⟩ := col.2.1 j hj
    have together := (all j k D arity color).mono_l I mono
    have subH := measure.ultra.1.1 H hHU
    have hS := (tuples s).mpr ⟨k,hk,fn0_function_l kp (hs.1.mono_target_l subH)⟩
    have hT := (tuples t).mpr ⟨k,hk,fn0_function_l kp (ht.1.mono_target_l subH)⟩
    have h := ((readCol j D).mp color).2
    refine ⟨j,task,?_⟩
    rcases together with yes | no
    · exact iff_of_true (((h s).mp (yes s hs.1 hs.2)).2) (((h t).mp (yes t ht.1 ht.2)).2)
    · exact iff_of_false (fun h₀ => no s hs.1 hs.2 ((h s).mpr ⟨hS,h₀⟩))
        (fun h₀ => no t ht.1 ht.2 ((h t).mpr ⟨hT,h₀⟩))
  refine_pack ⟨A,o,p,W,H,alphabet,words,hHU,fun x hx => ((inter x).mp hx).2,⟨?_,?_⟩⟩
  · intro h n k l w hh hn hl hw₀ add s t hs ht
    have hk := ZF.ordinalAddition_mem_omega z I hw hh hn add
    obtain_dep ⟨j,task,eq⟩ := same ho hh hn hk hl hw₀ s t hs ht
    have reg s : φ.denote σ j s ↔ Ep_reg_d I ω c X u o p l w h s :=
      (test (s := s) task hn add).trans ⟨fun h => h.elim And.right (fun h => (h.1 rfl).elim),fun h => Or.inl ⟨rfl,h⟩⟩
    exact (reg s).symm.trans (eq.trans (reg t))
  · intro h n k m l w hh hn hl hw₀ add sum s t hs ht
    have hk := ZF.ordinalAddition_mem_omega z I hw hh hn add
    have hm := ZF.ordinalAddition_mem_omega z I hw hk hn sum
    obtain_dep ⟨j,task,eq⟩ := same hp hh hn hm hl hw₀ s t hs ht
    have eql s : φ.denote σ j s ↔ Ep_eq_d I ω κ c X u o p l w h n k s :=
      (test (s := s) task hn add).trans ⟨fun h => h.elim (fun h => (alphabet.distinct h.1.symm).elim) And.right,
        fun h => Or.inr ⟨Ne.symm alphabet.distinct,h⟩⟩
    exact (eql s).symm.trans (eq.trans (eql t))

end YesMetaZFC.SetTheory.Internal
end _merged_1_InternalTailHomogeneity
