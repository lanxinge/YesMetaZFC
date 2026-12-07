import YesMetaZFC.Model.SetTheory.EM.InternalTailHomogeneity
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTail
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed

section _merged_0_InternalTailRows
/-! # 内部尾列的序数运算 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 实际拼接保留两段的递增性，并精确读取首段、尾段的坐标。 -/
theorem ep_join_l (z : M.Models ZF) {ω H h n a v : M.Domain}
    (hw : M.IsOmega ω) (hh : M.mem h ω) (hn : M.mem n ω)
    (ha : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) h H a)
    (hv : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) n H v)
    (sep : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y v → M.mem x y) :
    ∃ k s, M.mem k ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP z)) k h n ∧
      Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) k H s ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a s h ∧ Fs_tail_d (kp_pair_l (ZF.modelsKP z)) h n s v := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have fa := fn0_function_l kp ha.1
  have fv := fn0_function_l kp hv.1
  have ho := hw.members_areOrdinals kp h hh
  have no := hw.members_areOrdinals kp n hn
  obtain_dep ⟨k,s,hk,add,fs,head,tail⟩ := ZF.fseq_join_l I z hw hh hn fa fv
  have parts {i x} (ix : Rd_entry_d i x s) : Rd_entry_d i x a ∨
      ∃ j, Rd_entry_d j x v ∧ M.IsOrdinalAddition I i h j := by
    rcases (ZF.ordinalAddition_mem_iff z I no add).mp (fs.input_mem_of_pairMember ix) with hi | ⟨j,hj,ij⟩
    · exact Or.inl ((head.2 i x).mpr ⟨hi,ix⟩)
    · exact Or.inr ⟨j,(tail.2 j x).mpr ⟨hj,i,ij,ix⟩,ij⟩
  refine_pack ⟨k,s,hk,add,⟨fn0_of_function_l kp fs,⟨⟨⟨hw.members_areOrdinals kp k hk,fs.1,fs.2.1⟩,?_⟩,?_⟩⟩,head,tail⟩
  · intro i _ x ix
    exact (parts ix).elim (fun ix => ha.2.1.2 i (fa.input_mem_of_pairMember ix) x ix)
      (fun ⟨j,jx,_⟩ => hv.2.1.2 j (fv.input_mem_of_pairMember jx) x jx)
  · intro i _ j _ ij x y ix jy
    rcases parts ix with ix | ⟨i',ix',ia⟩ <;> rcases parts jy with jy | ⟨j',jy',ja⟩
    · exact ha.2.2 i (fa.input_mem_of_pairMember ix) j (fa.input_mem_of_pairMember jy) ij x y ix jy
    · exact sep i j' x y ix jy'
    · have ji := ZF.ordinalAddition_left_member_mem_value z I ho (no.mem (fv.input_mem_of_pairMember ix'))
          (fa.input_mem_of_pairMember jy) ia
      exact (KP.mem_irrefl_d kp i (((hw.members_areOrdinals kp k hk).mem (fs.input_mem_of_pairMember ix)).transitive
        j ji i ij)).elim
    · have ih := fv.input_mem_of_pairMember ix'
      have jh := fv.input_mem_of_pairMember jy'
      have lt : M.mem i' j' := by
        rcases no.wellOrder.linear.compare i' ih j' jh with eq | lt | gt
        · have e := z.1.eq_of_same_members i' j' eq
          obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique z I h (no.mem jh)
          have same := (unique i (e ▸ ia)).trans (unique j ja).symm
          exact (KP.mem_irrefl_d kp j (same ▸ ij)).elim
        · exact lt
        · have ji := (ZF.ordinalAddition_isNormalOrdinalFunction z I ho).2.1 j' i' (no.mem jh)
              (no.mem ih) gt j i ja ia
          exact (KP.mem_irrefl_d kp i (((hw.members_areOrdinals kp k hk).mem (fs.input_mem_of_pairMember ix)).transitive
            j ji i ij)).elim
      exact hv.2.2 i' ih j' jh lt x y ix' jy'

/-- 在极限序数内取实际长度为 n 的区间，随后沿任一递增图读出序数列。 -/
theorem ep_run_l (z : M.Models ZF) {ω κ β H e δ n : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β) (sub : M.MemberSubset β κ)
    (hd : M.mem δ β) (hn : M.mem n ω)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) :
    ∃ t, Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) n H t ∧ ∀ i x,
      Rd_entry_d i x t ↔ M.mem i n ∧ ∃ j, M.mem j β ∧
        M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP z)) j δ i ∧ Rd_entry_d j x e := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let φ : BinarySchema 1 := { code := closedₛ Formula.isOrdinalAddition kpair_convention_l .newest (.bound 2) (.bound 1) }
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  have sat i j : φ.denote ρ i j ↔ M.IsOrdinalAddition I j δ i :=
    readₛ Formula.satisfies_isOrdinalAddition_iff I z.1 ..
  have io i (hi : M.mem i n) := (hw.members_areOrdinals kp n hn).mem hi
  obtain_dep ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := n) (target := β)
    (fun i hi => (ZF.ordinalAddition_existsUnique z I δ (io i hi)).imp fun j hj => (sat i j).mpr hj.1)
    (fun i hi x y hx hy => by
      obtain_dep ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique z I δ (io i hi)
      exact (u x ((sat i x).mp hx)).trans (u y ((sat i y).mp hy)).symm)
    (fun i x hi hx => ZF.oa_finite_bound_l z I hw lim hd
      ((hw.isOrdinal kp).transitive n hn i hi) ((sat i x).mp hx))
  obtain_dep ⟨t,ft,comp⟩ := ZF.exists_compositionFunction z I (ff.mono_target_l I sub) en
  have read i x : Rd_entry_d i x t ↔ M.mem i n ∧ ∃ j, M.mem j β ∧ M.IsOrdinalAddition I j δ i ∧ Rd_entry_d j x e := by
    refine (comp i x).trans ⟨?_,?_⟩
    · rintro ⟨_,j,ij,jx⟩
      have h := (graph i j).mp ij
      exact ⟨h.1,j,ff.output_mem_of_pairMember ij,(sat i j).mp h.2,jx⟩
    · rintro ⟨hi,j,_,add,jx⟩
      exact ⟨hi,j,(graph i j).mpr ⟨hi,(sat i j).mpr add⟩,jx⟩
  refine ⟨t,⟨fn0_of_function_l kp ft,⟨⟨⟨hw.members_areOrdinals kp n hn,ft.1,ft.2.1⟩,?_⟩,?_⟩⟩,read⟩
  · intro i _ x ix
    obtain_dep ⟨_,j,hj,_,jx⟩ := (read i x).mp ix
    exact inc.1.2 j (sub j hj) x jx
  · intro i hi j hj ij x y ix jy
    obtain_dep ⟨_,a,ha,ia,ax⟩ := (read i x).mp ix
    obtain_dep ⟨_,b,hb,jb,by₀⟩ := (read j y).mp jy
    have ab := (ZF.ordinalAddition_isNormalOrdinalFunction z I (lim.1.mem hd)).2.1 i j (io i hi) (io j hj) ij a b ia jb
    exact inc.2 a (sub a ha) b (sub b hb) ab x y ax by₀

end YesMetaZFC.SetTheory.Internal
end _merged_0_InternalTailRows

section _merged_1_InternalTailShift
/-! # 内部有限尾列的同值替换 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem ep_eq_read_l (z : M.Models ZF) {ω κ c X u o p l w h n k a b s t j : M.Domain}
    (no : M.IsOrdinal n) (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP z)) k h n)
    (ft : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) t k κ)
    (hs : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a s h)
    (ht : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a t h)
    (bt : Fs_tail_d (kp_pair_l (ZF.modelsKP z)) h n t b)
    (sj : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) s j k)
    (bj : Fs_tail_d (kp_pair_l (ZF.modelsKP z)) k n j b) :
    Ep_eq_d (kp_pair_l (ZF.modelsKP z)) ω κ c X u o p l w h n k j ↔
      ∃ x, Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w s x ∧
        Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w t x := by
  let I := kp_pair_l (ZF.modelsKP z)
  have hk : M.MemberSubset h k := fun i hi => (ZF.ordinalAddition_mem_iff z I no add).mpr (Or.inl hi)
  have aj : M.IsRestrictionOf I a j h :=
    ⟨hs.1,fun i x => (hs.2 i x).trans ((and_congr_right fun hi => sj.2 i x).trans
      ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,hk i q.1,q.2⟩⟩)⟩
  have unique {q r d j : M.Domain} (hq : M.IsRestrictionOf I q j d) (hr : M.IsRestrictionOf I r j d) :=
    hq.1.eq_of_pairMember_iff z.1 hr.1 (fun i x => (hq.2 i x).trans (hr.2 i x).symm)
  constructor
  · rintro ⟨a',b',s',t',x,ha,hb,hs',ft',ht',bt',ex,ey⟩
    obtain rfl := unique aj ha
    obtain rfl := fs_tail_unique_l I z.1 bj hb
    obtain rfl := unique sj hs'
    obtain rfl := mc_join_unique_l I z no add ft ft' ht ht' bt bt'
    exact ⟨x,ex,ey⟩
  · rintro ⟨x,ex,ey⟩
    exact_pack ⟨a,b,s,t,x,aj,bj,sj,ft,ht,bt,ex,ey⟩

set_option maxHeartbeats 500000 in
private theorem ep_value_pool_l (z : M.Models ZF) {ω κ c X u o p l w h n k a S : M.Domain} :
    ∃ R, ∀ v y, Rd_entry_d v y R ↔ M.mem v S ∧ M.mem y κ ∧
      ∃ s, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) s k κ ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a s h ∧
        Fs_tail_d (kp_pair_l (ZF.modelsKP z)) h n s v ∧
        Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w s y := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let σ : Env M 13 := ⟨fun i => [ω,κ,c,X,u,o,p,l,w,h,n,k,a].get i,fun _ => a⟩
  let φ : BinarySchema 13 := {
    code := closedₛ .existsE (.conj (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 14) (.bound 4))
      (.conj (Formula.isRestriction kpair_convention_l (.bound 15) .newest (.bound 12))
        (.conj (fs_tail_m (𝒞 := kpair_convention_l) (.bound 12) (.bound 13) .newest (.bound 2))
          (ep_eval_m (.bound 3) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
            (.bound 11) .newest (.bound 1))))) }
  have read v y : φ.denote σ v y ↔ ∃ s, M.IsSetFunctionFromTo I s k κ ∧
      M.IsRestrictionOf I a s h ∧ Fs_tail_d I h n s v ∧ Ep_eval_d I ω c X u o p l w s y := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_isFunctionFromTo_iff I z.1,Formula.satisfies_isRestriction_iff I,fs_tail_sat_l I z.1,ep_eval_sat_l I z.1]
    rfl
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct z I S κ
  -- 用有界积的分离得到实际关系图。
  obtain_dep ⟨R,sep⟩ := ZF.separation_exists_d z (UnarySchema.relationMember kpair_convention_l φ) σ P
  refine ⟨R,fun v y => ⟨?_,?_⟩⟩
  · rintro ⟨r,vr,hr⟩
    obtain_dep ⟨hp,hp'⟩ := (sep r).mp hr
    obtain_dep ⟨v',hv,y',hy,pair⟩ := (prod r).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vr pair
    obtain_dep ⟨v',y',ab,q⟩ := (Formula.satisfies_relationMember_iff I φ σ r).mp hp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ab
    exact ⟨hv,hy,(read v y).mp q⟩
  · rintro ⟨hv,hy,h⟩
    obtain_dep ⟨r,vr⟩ := I.total v y
    exact ⟨r,vr,(sep r).mpr ⟨(prod r).mpr ⟨v,hv,y,hy,vr⟩,
      (Formula.satisfies_relationMember_iff I φ σ r).mpr ⟨v,y,vr,(read v y).mpr h⟩⟩⟩

/-- 同值替换只固定头部和内部模板。任一夹在头部与原尾部之间的同长度序数列都可替换原尾部。 -/
theorem ep_shift_l (z : M.Models ZF)
    {ω κ U H e b c X u o p T W l w h n k a v t s x zero : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (measure : Nm_measure_d κ U) (hH : M.mem H U)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (bc : M.mem b κ)
    (hom : Ep_homogeneous_d (kp_pair_l (ZF.modelsKP z)) ω κ c X u o p T W H)
    (hh : M.mem h ω) (hn : M.mem n ω) (hl : M.mem l T) (hw₀ : M.mem w W)
    (hz : ∀ v, ¬ M.mem v zero) (nz : M.mem zero n)
    (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP z)) k h n)
    (ha : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) h H a)
    (hv : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) n H v)
    (ht : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) n H t)
    (hs : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) k H s)
    (head : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a s h)
    (tail : Fs_tail_d (kp_pair_l (ZF.modelsKP z)) h n s t)
    (ab : ∀ i y, Rd_entry_d i y a → M.mem y b)
    (av : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y v → M.mem x y)
    (vt : ∀ i j x y, Rd_entry_d i x v → Rd_entry_d j y t → M.mem x y)
    (bt : ∀ i y, Rd_entry_d i y t → b = y ∨ M.mem b y)
    (xb : M.mem x b) (eval : Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w s x) :
    ∃ s', Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) k H s' ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a s' h ∧
      Fs_tail_d (kp_pair_l (ZF.modelsKP z)) h n s' v ∧
      Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w s' x := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let ord := lim.1
  have sub := measure.ultra.1.1 H hH
  have no := hw.members_areOrdinals kp n hn
  have hk := ZF.ordinalAddition_mem_omega z I hw hh hn add
  have add_unique {r} (hr : M.IsOrdinalAddition I r h n) : r = k := by
    obtain_dep ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique z I h no
    exact (u r hr).trans (u k add).symm
  have ff {d q} (hq : Ep_tuple_d I d H q) : M.IsSetFunctionFromTo I q d κ :=
    fn0_function_l kp (hq.1.mono_target_l sub)
  have join {v} (hv : Ep_tuple_d I n H v)
      (sep : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y v → M.mem x y) :
      ∃ q, Ep_tuple_d I k H q ∧ M.IsRestrictionOf I a q h ∧ Fs_tail_d I h n q v := by
    obtain_dep ⟨r,q,_,hr,fq,aq,vq⟩ := ep_join_l z hw hh hn ha hv sep
    obtain rfl := add_unique hr
    exact ⟨q,fq,aq,vq⟩
  have first {q v y} (tq : Fs_tail_d I h n q v) :
      Rd_entry_d h y q ↔ Rd_entry_d zero y v := by
    have ao : M.IsOrdinalAddition I h h zero := (ZF.ordinalAddition_zero_iff z I hz).mpr rfl
    refine ⟨fun r => (tq.2 zero y).mpr ⟨nz,h,ao,r⟩,?_⟩
    intro r
    obtain_dep ⟨_,i,hi,iy⟩ := (tq.2 zero y).mp r
    exact ((ZF.ordinalAddition_zero_iff z I hz).mp hi) ▸ iy
  obtain_dep ⟨y,_,zy⟩ := (ff ht).2.2 zero nz
  have xy := (bt zero y zy).elim (fun eq => eq ▸ xb)
    (fun by₀ => (ord.mem ((ff ht).output_mem_of_pairMember zy)).transitive b by₀ x xb)
  have oldReg : Ep_reg_d I ω c X u o p l w h s := ⟨x,y,eval,(first tail).mpr zy,xy⟩
  obtain_dep ⟨D,hD,ds⟩ := nu_tail_l z ord measure.ultra measure.nonprincipal measure.complete bc
  obtain_dep ⟨H',inter⟩ := KP.intersection_exists_d kp H D
  have hH' := FilterZF.inter_mem_d measure.ultra.1 hH hD inter
  obtain_dep ⟨F,func⟩ := ZF.exists_functionSpace z I n H
  let σ : Env M 1 := ⟨fun _ => n,fun _ => n⟩
  let ψ : UnarySchema 1 := { code := closedₛ Formula.isIncreasingOrdinalSequence kpair_convention_l .newest (.bound 1) }
  obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d z ψ σ F
  have typed s : M.mem s S ↔ Ep_tuple_d I n H s :=
    (sep s).trans (and_congr ((func s).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩)
      (readₛ Formula.satisfies_isIncreasingOrdinalSequence_iff I z.1 ..))
  obtain_dep ⟨R,read⟩ := ep_value_pool_l z (ω := ω) (κ := κ) (c := c) (X := X) (u := u) (o := o) (p := p)
    (l := l) (w := w) (h := h) (n := n) (k := k) (a := a) (S := S)
  have ready ξ (hξ : M.mem ξ H') : ∃ f y, M.mem f S ∧ Rd_entry_d zero ξ f ∧ Rd_entry_d f y R ∧ M.mem y ξ := by
    obtain ⟨ξH,ξD⟩ := (inter ξ).mp hξ
    obtain_dep ⟨δ,hδ,δξ⟩ := en.2 ξ ξH
    obtain_dep ⟨f,hf,run⟩ := ep_run_l z hw lim (fun _ h => h) hδ hn en.1.1 inc
    have zξ := (run zero ξ).mpr ⟨nz,δ,hδ,(ZF.ordinalAddition_zero_iff z I hz).mpr rfl,δξ⟩
    have apart i j x y (ix : Rd_entry_d i x a) (jy : Rd_entry_d j y f) : M.mem x y := by
      obtain_dep ⟨hj,γ,hγ,add,γy⟩ := (run j y).mp jy
      have xξ := (ord.mem (sub ξ ξH)).transitive b ((ds ξ).mp ξD).2 x (ab i x ix)
      rcases ZF.ordinalAddition_left_eq_or_mem z I (no.mem hj) add with eq | lt
      · exact en.1.1.1.2 γ ξ y (eq ▸ δξ) γy ▸ xξ
      · have ξy := inc.2 δ hδ γ hγ lt ξ y δξ γy
        exact (ord.mem ((ff hf).output_mem_of_pairMember jy)).transitive ξ ξy x xξ
    obtain_dep ⟨q,fq,aq,fqtail⟩ := join hf apart
    obtain_dep ⟨y,ξ',vy,hξ',lt⟩ := (hom.reg h n k l w hh hn hl hw₀ add s q hs fq).mp oldReg
    have eq := (ff fq).1.2 h ξ' ξ hξ' ((first fqtail).mpr zξ)
    have yξ := eq ▸ lt
    have hy := ord.transitive ξ (sub ξ ξH) y yξ
    have hfS := (typed f).mpr hf
    exact_pack ⟨f,y,hfS,zξ,(read f y).mpr ⟨hfS,hy,q,ff fq,aq,fqtail,vy⟩,yξ⟩
  obtain_dep ⟨ξ,η,f,g,y,ξH,ηH,fS,gS,zf,zg,fy,gy,_,before⟩ := nm_equal_separated_l z hw ord
    measure.ultra measure.nonprincipal measure.complete measure.normal hH' (fun t h => ⟨n,hn,ff ((typed t).mp h)⟩) ready
  have hf := (typed f).mp fS
  have hg := (typed g).mp gS
  have start {r ζ} (hr : Ep_tuple_d I n H r) (zζ : Rd_entry_d zero ζ r) {j d}
      (jd : Rd_entry_d j d r) : ζ = d ∨ M.mem ζ d := by
    by_cases eq : zero = j
    · exact Or.inl ((ff hr).1.2 j ζ d (eq ▸ zζ) jd)
    · have lt := (no.mem ((ff hr).input_mem_of_pairMember jd)).empty_mem_of_nonempty kp
        (Classical.byContradiction (fun h => eq (z.1.eq_of_same_members zero j (fun v =>
          ⟨fun hv => (hz v hv).elim,fun hv => (h ⟨v,hv⟩).elim⟩)))) hz
      exact Or.inr (hr.2.2 zero nz j ((ff hr).input_mem_of_pairMember jd) lt ζ d zζ jd)
  have headApart {r ζ} (hr : Ep_tuple_d I n H r) (large : M.mem ζ H') (zζ : Rd_entry_d zero ζ r)
      i j x y (ix : Rd_entry_d i x a) (jy : Rd_entry_d j y r) : M.mem x y := by
    have lt := (ds ζ).mp ((inter ζ).mp large).2 |>.2
    have xζ := (ord.mem ((ff hr).output_mem_of_pairMember zζ)).transitive b lt x (ab i x ix)
    exact (start hr zζ jy).elim (fun eq => eq ▸ xζ)
      (fun ζy => (ord.mem ((ff hr).output_mem_of_pairMember jy)).transitive ζ ζy x xζ)
  have fg i j x y (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y g) : M.mem x y :=
    (start hg zg jy).elim (fun eq => eq ▸ before i x ix)
      (fun ηy => (ord.mem ((ff hg).output_mem_of_pairMember jy)).transitive η ηy x (before i x ix))
  obtain_dep ⟨q,fq,aq,ftail⟩ := join hf (headApart hf ξH zf)
  obtain_dep ⟨r,fr,ar,gtail⟩ := join hg (headApart hg ηH zg)
  have readVal {s v y} (fs : Ep_tuple_d I k H s) (as : M.IsRestrictionOf I a s h) (vs : Fs_tail_d I h n s v)
      (val : Rd_entry_d v y R) : Ep_eval_d I ω c X u o p l w s y := by
    obtain_dep ⟨_,_,t,ft,at₀,vt,ev⟩ := (read v y).mp val
    exact (mc_join_unique_l I z no add ft (ff fs) at₀ as vt vs) ▸ ev
  have extend {q f g} (fq : Ep_tuple_d I k H q) (head : M.IsRestrictionOf I a q h) (tail : Fs_tail_d I h n q f)
      (hg : Ep_tuple_d I n H g)
      (ag : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y g → M.mem x y)
      (fg : ∀ i j x y, Rd_entry_d i x f → Rd_entry_d j y g → M.mem x y) :
      ∃ m j, M.IsOrdinalAddition I m k n ∧ Ep_tuple_d I m H j ∧
        M.IsRestrictionOf I q j k ∧ Fs_tail_d I k n j g := by
    obtain_dep ⟨m,j,_,sum,fj,qj,gj⟩ := ep_join_l z hw hk hn fq hg (by
      intro i j x y ix jy
      rcases (ZF.ordinalAddition_mem_iff z I no add).mp ((ff fq).input_mem_of_pairMember ix) with hi | ⟨p,hp,ip⟩
      · exact ag i j x y ((head.2 i x).mpr ⟨hi,ix⟩) jy
      · exact fg p j x y ((tail.2 p x).mpr ⟨hp,i,ip,ix⟩) jy)
    exact_pack ⟨m,j,sum,fj,qj,gj⟩
  obtain_dep ⟨m,j,sum,fj,qj,gj⟩ := extend fq aq ftail hg (headApart hg ηH zg) fg
  have yes := (ep_eq_read_l z no add (ff fr) aq ar gtail qj gj).mpr
    ⟨y,readVal fq aq ftail fy,readVal fr ar gtail gy⟩
  obtain_dep ⟨s',fs',as',vtail⟩ := join hv av
  have at₀ i j a₀ y (ia : Rd_entry_d i a₀ a) (jy : Rd_entry_d j y t) : M.mem a₀ y :=
    (bt j y jy).elim (fun eq => eq ▸ ab i a₀ ia)
      (fun by₀ => (ord.mem ((ff ht).output_mem_of_pairMember jy)).transitive b by₀ a₀ (ab i a₀ ia))
  obtain_dep ⟨m',j',sum',fj',sj',tj'⟩ := extend fs' as' vtail ht at₀ vt
  obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique z I k no
  have me := (uniq m' sum').trans (uniq m sum).symm
  subst m'
  obtain_dep ⟨y',new,old⟩ := (ep_eq_read_l z no add (ff hs) as' head tail sj' tj').mp
    ((hom.eq h n k m l w hh hn hl hw₀ add sum j j' fj fj').mp yes)
  exact ⟨s',fs',as',vtail,old.unique_l z eval ▸ new⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_InternalTailShift
