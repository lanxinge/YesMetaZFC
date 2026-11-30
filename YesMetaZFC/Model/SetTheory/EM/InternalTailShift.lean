import YesMetaZFC.Model.SetTheory.EM.InternalTailRows
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTail
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed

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
    exact ⟨a,b,s,t,x,aj,bj,sj,ft,ht,bt,ex,ey⟩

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
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct z I S κ
  -- 用有界积的分离得到实际关系图。
  obtain ⟨R,sep⟩ := ZF.separation_exists_d z (UnarySchema.relationMember kpair_convention_l φ) σ P
  refine ⟨R,fun v y => ⟨?_,?_⟩⟩
  · rintro ⟨r,vr,hr⟩
    obtain ⟨hp,hp'⟩ := (sep r).mp hr
    obtain ⟨v',hv,y',hy,pair⟩ := (prod r).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vr pair
    obtain ⟨v',y',ab,q⟩ := (Formula.satisfies_relationMember_iff I φ σ r).mp hp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ab
    exact ⟨hv,hy,(read v y).mp q⟩
  · rintro ⟨hv,hy,h⟩
    obtain ⟨r,vr⟩ := I.total v y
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
    obtain ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique z I h no
    exact (u r hr).trans (u k add).symm
  have ff {d q} (hq : Ep_tuple_d I d H q) : M.IsSetFunctionFromTo I q d κ :=
    fn0_function_l kp (hq.1.mono_target_l sub)
  have join {v} (hv : Ep_tuple_d I n H v)
      (sep : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y v → M.mem x y) :
      ∃ q, Ep_tuple_d I k H q ∧ M.IsRestrictionOf I a q h ∧ Fs_tail_d I h n q v := by
    obtain ⟨r,q,_,hr,fq,aq,vq⟩ := ep_join_l z hw hh hn ha hv sep
    obtain rfl := add_unique hr
    exact ⟨q,fq,aq,vq⟩
  have first {q v y} (tq : Fs_tail_d I h n q v) :
      Rd_entry_d h y q ↔ Rd_entry_d zero y v := by
    have ao : M.IsOrdinalAddition I h h zero := (ZF.ordinalAddition_zero_iff z I hz).mpr rfl
    refine ⟨fun r => (tq.2 zero y).mpr ⟨nz,h,ao,r⟩,?_⟩
    intro r
    obtain ⟨_,i,hi,iy⟩ := (tq.2 zero y).mp r
    exact ((ZF.ordinalAddition_zero_iff z I hz).mp hi) ▸ iy
  obtain ⟨y,_,zy⟩ := (ff ht).2.2 zero nz
  have xy := (bt zero y zy).elim (fun eq => eq ▸ xb)
    (fun by₀ => (ord.mem ((ff ht).output_mem_of_pairMember zy)).transitive b by₀ x xb)
  have oldReg : Ep_reg_d I ω c X u o p l w h s := ⟨x,y,eval,(first tail).mpr zy,xy⟩
  obtain ⟨D,hD,ds⟩ := nu_tail_l z ord measure.ultra measure.nonprincipal measure.complete bc
  obtain ⟨H',inter⟩ := KP.intersection_exists_d kp H D
  have hH' := FilterZF.inter_mem_d measure.ultra.1 hH hD inter
  obtain ⟨F,func⟩ := ZF.exists_functionSpace z I n H
  let σ : Env M 1 := ⟨fun _ => n,fun _ => n⟩
  let ψ : UnarySchema 1 := { code := closedₛ Formula.isIncreasingOrdinalSequence kpair_convention_l .newest (.bound 1) }
  obtain ⟨S,sep⟩ := ZF.separation_exists_d z ψ σ F
  have typed s : M.mem s S ↔ Ep_tuple_d I n H s :=
    (sep s).trans (and_congr ((func s).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩)
      (readₛ Formula.satisfies_isIncreasingOrdinalSequence_iff I z.1 ..))
  obtain ⟨R,read⟩ := ep_value_pool_l z (ω := ω) (κ := κ) (c := c) (X := X) (u := u) (o := o) (p := p)
    (l := l) (w := w) (h := h) (n := n) (k := k) (a := a) (S := S)
  have ready ξ (hξ : M.mem ξ H') : ∃ f y, M.mem f S ∧ Rd_entry_d zero ξ f ∧ Rd_entry_d f y R ∧ M.mem y ξ := by
    obtain ⟨ξH,ξD⟩ := (inter ξ).mp hξ
    obtain ⟨δ,hδ,δξ⟩ := en.2 ξ ξH
    obtain ⟨f,hf,run⟩ := ep_run_l z hw lim (fun _ h => h) hδ hn en.1.1 inc
    have zξ := (run zero ξ).mpr ⟨nz,δ,hδ,(ZF.ordinalAddition_zero_iff z I hz).mpr rfl,δξ⟩
    have apart i j x y (ix : Rd_entry_d i x a) (jy : Rd_entry_d j y f) : M.mem x y := by
      obtain ⟨hj,γ,hγ,add,γy⟩ := (run j y).mp jy
      have xξ := (ord.mem (sub ξ ξH)).transitive b ((ds ξ).mp ξD).2 x (ab i x ix)
      rcases ZF.ordinalAddition_left_eq_or_mem z I (no.mem hj) add with eq | lt
      · exact en.1.1.1.2 γ ξ y (eq ▸ δξ) γy ▸ xξ
      · have ξy := inc.2 δ hδ γ hγ lt ξ y δξ γy
        exact (ord.mem ((ff hf).output_mem_of_pairMember jy)).transitive ξ ξy x xξ
    obtain ⟨q,fq,aq,fqtail⟩ := join hf apart
    obtain ⟨y,ξ',vy,hξ',lt⟩ := (hom.reg h n k l w hh hn hl hw₀ add s q hs fq).mp oldReg
    have eq := (ff fq).1.2 h ξ' ξ hξ' ((first fqtail).mpr zξ)
    have yξ := eq ▸ lt
    have hy := ord.transitive ξ (sub ξ ξH) y yξ
    have hfS := (typed f).mpr hf
    exact ⟨f,y,hfS,zξ,(read f y).mpr ⟨hfS,hy,q,ff fq,aq,fqtail,vy⟩,yξ⟩
  obtain ⟨ξ,η,f,g,y,ξH,ηH,fS,gS,zf,zg,fy,gy,_,before⟩ := nm_equal_separated_l z hw ord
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
  obtain ⟨q,fq,aq,ftail⟩ := join hf (headApart hf ξH zf)
  obtain ⟨r,fr,ar,gtail⟩ := join hg (headApart hg ηH zg)
  have readVal {s v y} (fs : Ep_tuple_d I k H s) (as : M.IsRestrictionOf I a s h) (vs : Fs_tail_d I h n s v)
      (val : Rd_entry_d v y R) : Ep_eval_d I ω c X u o p l w s y := by
    obtain ⟨_,_,t,ft,at₀,vt,ev⟩ := (read v y).mp val
    exact (mc_join_unique_l I z no add ft (ff fs) at₀ as vt vs) ▸ ev
  have extend {q f g} (fq : Ep_tuple_d I k H q) (head : M.IsRestrictionOf I a q h) (tail : Fs_tail_d I h n q f)
      (hg : Ep_tuple_d I n H g)
      (ag : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y g → M.mem x y)
      (fg : ∀ i j x y, Rd_entry_d i x f → Rd_entry_d j y g → M.mem x y) :
      ∃ m j, M.IsOrdinalAddition I m k n ∧ Ep_tuple_d I m H j ∧
        M.IsRestrictionOf I q j k ∧ Fs_tail_d I k n j g := by
    obtain ⟨m,j,_,sum,fj,qj,gj⟩ := ep_join_l z hw hk hn fq hg (by
      intro i j x y ix jy
      rcases (ZF.ordinalAddition_mem_iff z I no add).mp ((ff fq).input_mem_of_pairMember ix) with hi | ⟨p,hp,ip⟩
      · exact ag i j x y ((head.2 i x).mpr ⟨hi,ix⟩) jy
      · exact fg p j x y ((tail.2 p x).mpr ⟨hp,i,ip,ix⟩) jy)
    exact ⟨m,j,sum,fj,qj,gj⟩
  obtain ⟨m,j,sum,fj,qj,gj⟩ := extend fq aq ftail hg (headApart hg ηH zg) fg
  have yes := (ep_eq_read_l z no add (ff fr) aq ar gtail qj gj).mpr
    ⟨y,readVal fq aq ftail fy,readVal fr ar gtail gy⟩
  obtain ⟨s',fs',as',vtail⟩ := join hv av
  have at₀ i j a₀ y (ia : Rd_entry_d i a₀ a) (jy : Rd_entry_d j y t) : M.mem a₀ y :=
    (bt j y jy).elim (fun eq => eq ▸ ab i a₀ ia)
      (fun by₀ => (ord.mem ((ff ht).output_mem_of_pairMember jy)).transitive b by₀ a₀ (ab i a₀ ia))
  obtain ⟨m',j',sum',fj',sj',tj'⟩ := extend fs' as' vtail ht at₀ vt
  obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique z I k no
  have me := (uniq m' sum').trans (uniq m sum).symm
  subst m'
  obtain ⟨y',new,old⟩ := (ep_eq_read_l z no add (ff hs) as' head tail sj' tj').mp
    ((hom.eq h n k m l w hh hn hl hw₀ add sum j j' fj fj').mp yes)
  exact ⟨s',fs',as',vtail,old.unique_l z eval ▸ new⟩

end YesMetaZFC.SetTheory.Internal
