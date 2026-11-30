import YesMetaZFC.Model.SetTheory.EM.InternalTailColors
import YesMetaZFC.SetTheory.Card.FiniteSequenceNumbering

/-! # 所有内部项的同时尾部齐化 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

def Ep_tuple_d (I : kpair_convention_l.Interpretation M) (n H s : M.Domain) : Prop :=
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
  obtain ⟨V,hV⟩ := ZF.exists_cartesianProduct z I T W
  obtain ⟨D₀,p₀⟩ := ZF.exists_cartesianProduct z I ω V
  obtain ⟨D₁,p₁⟩ := ZF.exists_cartesianProduct z I ω D₀
  obtain ⟨D₂,p₂⟩ := ZF.exists_cartesianProduct z I ω D₁
  obtain ⟨J,p₃⟩ := ZF.exists_cartesianProduct z I ω D₂
  have small {Y D : M.Domain} (prod : M.IsCartesianProduct I D ω Y) (h : M.CardinalLessOrEqual I Y μ) :=
    ZF.infinite_product_l I z hw hm hm.2 h prod
  refine ⟨J,small p₃ (small p₂ (small p₁ (small p₀ (ZF.infinite_product_l I z hw hm smallT smallW hV)))),?_,?_⟩
  · intro j hj
    obtain ⟨d,hd,a,ha,ja⟩ := (p₃ j).mp hj
    obtain ⟨h,hh,b,hb,ab⟩ := (p₂ a).mp ha
    obtain ⟨n,hn,c,hc,bc⟩ := (p₁ b).mp hb
    obtain ⟨k,hk,e,he,ce⟩ := (p₀ c).mp hc
    obtain ⟨l,hl,w,hw,ew⟩ := (hV e).mp he
    exact ⟨d,h,n,k,l,w,hd,hh,hn,hk,hl,hw,⟨a,b,c,e,ja,ab,bc,ce,ew⟩⟩
  · intro d h n k l w hd hh hn hk hl hw
    obtain ⟨e,ew⟩ := I.total l w
    obtain ⟨c,ce⟩ := I.total k e
    obtain ⟨b,bc⟩ := I.total n c
    obtain ⟨a,ab⟩ := I.total h b
    obtain ⟨j,ja⟩ := I.total d a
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
  obtain ⟨A,o,p,alphabet,ho,hp⟩ := ep_alphabet_l z (B := B) hw
  obtain ⟨W,words⟩ := ZF.fseq_space_exists_l I z hw A
  obtain ⟨f,hf⟩ := scode_countable_l I z hw codes
  obtain ⟨g,hg⟩ := hμ.2
  have csmall := ZF.exists_compositionInjection z I hf hg
  have tsmall := ZF.infinite_product_l I z hw hμ csmall hμ.2 labels
  have wsmall := ZF.fseq_bound_l I z hw hμ (alphabet.bound_l z hw ho hp hμ hB) words
  obtain ⟨J,⟨e,ie⟩,decode,encode⟩ := ep_task_pool_l z hw hμ tsmall wsmall
  obtain ⟨S,tuples⟩ := ZF.fseq_space_exists_l I z hw κ
  obtain ⟨P,power⟩ := ZF.exists_powerSet z S
  let θ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  let ψ : BinarySchema 0 := {
    code := closedₛ set[2] ⟪∃ b h n l w, ⌜ep_task_m⌝ₚ(⌜(.bound 1 : Term 2)⌝ₛ,b,h,n,⌜(.newest : Term 2)⌝ₛ,l,w)⟫ }
  have ar j k : ψ.denote θ j k ↔ ∃ b h n l w, Ep_task_d j b h n k l w := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,ep_task_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨K,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote z I ψ θ (source := J) (target := ω) (by
    intro j hj
    obtain ⟨b,h,n,k,l,w,_,_,_,_,_,_,task⟩ := decode j hj
    exact ⟨k,(ar j k).mpr ⟨b,h,n,l,w,task⟩⟩) (by
    intro j _ a b ha hb
    obtain ⟨d,h,n,l,w,ta⟩ := (ar j a).mp ha
    obtain ⟨d',h',n',l',w',tb⟩ := (ar j b).mp hb
    exact (ta.unique_l tb).2.2.2.1) (by
    intro j a hj ha
    obtain ⟨d,h,n,k,l,w,_,_,_,hk,_,_,task⟩ := decode j hj
    obtain ⟨d',h',n',l',w',ta⟩ := (ar j a).mp ha
    exact (task.unique_l ta).2.2.2.1 ▸ hk)
  let σ : Env M 7 := ⟨fun i => [ω,κ,c,X,u,o,p].get i,fun _ => ω⟩
  let φ : BinarySchema 7 := {
    code := closedₛ ep_test_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 1) .newest }
  obtain ⟨F,col,readCol⟩ := mh_defined_colors_l z (J := J) power φ σ
  obtain ⟨H₁,hH₁,all⟩ := mh_simultaneous_l z hw ord measure.ultra measure.normal measure.complete
    tuples power hμκ ie (fn0_of_function_l kp fn) col
  obtain ⟨H,inter⟩ := KP.intersection_exists_d kp H₁ H₀
  have hHU := FilterZF.inter_mem_d measure.ultra.1 hH₁ large inter
  have mono : M.MemberSubset H H₁ := fun x hx => ((inter x).mp hx).1
  have test {j d h n k l w m s : M.Domain} (task : Ep_task_d j d h n k l w)
      (hn : M.mem n ω) (add : M.IsOrdinalAddition I m h n) :
      φ.denote σ j s ↔ ((d = o ∧ Ep_reg_d I ω c X u o p l w h s) ∨
        (d ≠ o ∧ Ep_eq_d I ω κ c X u o p l w h n m s)) := by
    apply (BinarySchema.read_open _ _ σ j s).trans
    refine (ep_test_sat_l I z.1 ((σ.push j).push s) ..).trans ⟨?_,?_⟩
    · rintro ⟨d',h',n',k',l',w',m',task',add',result⟩
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := task.unique_l task'
      obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique z I h (hw.members_areOrdinals kp n hn)
      exact ((unique m' add').trans (unique m add).symm) ▸ result
    · intro result
      exact ⟨d,h,n,k,l,w,m,task,add,result⟩
  have same {d h n k l w : M.Domain} (hd : M.mem d ω) (hh : M.mem h ω) (hn : M.mem n ω)
      (hk : M.mem k ω) (hl : M.mem l T) (hw₀ : M.mem w W) (s t : M.Domain)
      (hs : Ep_tuple_d I k H s) (ht : Ep_tuple_d I k H t) :
      ∃ j, Ep_task_d j d h n k l w ∧ (φ.denote σ j s ↔ φ.denote σ j t) := by
    obtain ⟨j,hj,task⟩ := encode d h n k l w hd hh hn hk hl hw₀
    have arity := (read j k).mpr ⟨hj,(ar j k).mpr ⟨d,h,n,l,w,task⟩⟩
    obtain ⟨D,_,color⟩ := col.2.1 j hj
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
  refine ⟨A,o,p,W,H,alphabet,words,hHU,fun x hx => ((inter x).mp hx).2,⟨?_,?_⟩⟩
  · intro h n k l w hh hn hl hw₀ add s t hs ht
    have hk := ZF.ordinalAddition_mem_omega z I hw hh hn add
    obtain ⟨j,task,eq⟩ := same ho hh hn hk hl hw₀ s t hs ht
    have reg s : φ.denote σ j s ↔ Ep_reg_d I ω c X u o p l w h s :=
      (test (s := s) task hn add).trans ⟨fun h => h.elim And.right (fun h => (h.1 rfl).elim),fun h => Or.inl ⟨rfl,h⟩⟩
    exact (reg s).symm.trans (eq.trans (reg t))
  · intro h n k m l w hh hn hl hw₀ add sum s t hs ht
    have hk := ZF.ordinalAddition_mem_omega z I hw hh hn add
    have hm := ZF.ordinalAddition_mem_omega z I hw hk hn sum
    obtain ⟨j,task,eq⟩ := same hp hh hn hm hl hw₀ s t hs ht
    have eql s : φ.denote σ j s ↔ Ep_eq_d I ω κ c X u o p l w h n k s :=
      (test (s := s) task hn add).trans ⟨fun h => h.elim (fun h => (alphabet.distinct h.1.symm).elim) And.right,
        fun h => Or.inr ⟨Ne.symm alphabet.distinct,h⟩⟩
    exact (eql s).symm.trans (eq.trans (eql t))

end YesMetaZFC.SetTheory.Internal
