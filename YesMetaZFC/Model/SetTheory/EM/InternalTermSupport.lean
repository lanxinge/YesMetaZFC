import YesMetaZFC.Model.SetTheory.EM.InternalTailShift
import YesMetaZFC.Model.SetTheory.EM.InitialSegment
import YesMetaZFC.Model.SetTheory.EM.TermSupport
import YesMetaZFC.Model.SetTheory.EM.FiniteSupport

/-! # 实际内部项的 SH30 支撑下降 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem ep_finite_enum_l (z : M.Models ZF) {ω κ H e A : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP z)) ω A) (sub : M.MemberSubset A κ) :
    ∃ d a, M.mem d ω ∧ Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) d H a ∧
      (∀ i x, Rd_entry_d i x a → ∃ δ, M.mem δ A ∧ Rd_entry_d δ x e) ∧
      ∀ δ x, M.mem δ A → Rd_entry_d δ x e → ∃ i, Rd_entry_d i x a := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain_dep ⟨R,d,rel,order,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal z I ord sub
  have do₀ := type.isOrdinal z I order
  obtain_dep ⟨c,cl,range⟩ := type
  have cf : M.IsSetFunctionFromTo I c A d := ⟨cl.1,cl.2.1,fun x hx => ((cl.2.1 x).mp hx).imp
    (fun y h => ⟨(range y).mpr ⟨x,h⟩,h⟩)⟩
  have cb : M.IsSetBijectionFromTo I c A d :=
    ⟨⟨cf,cl.isSetInjective z I order⟩,fun y hy => ((range y).mp hy).imp
      (fun x hx => ⟨cf.input_mem_of_pairMember hx,hx⟩)⟩
  obtain_dep ⟨f,fb,inv⟩ := ZF.exists_inverseBijectionWithPairs z I cb
  have dω : M.mem d ω := by
    rcases Structure.IsOrdinal.trichotomy z.1 do₀ (hw.isOrdinal kp)
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp d ω) with eq | lt | gt
    · obtain_dep ⟨n,hn,g,gi⟩ := fin
      exact (ZF.omega_not_le_finite_l I z hw n hn
        (ZF.exists_compositionInjection z I (z.1.eq_of_same_members d ω eq ▸ fb.1) gi)).elim
    · exact lt
    · obtain_dep ⟨n,hn,g,gi⟩ := fin
      obtain_dep ⟨p,pi⟩ := ZF.exists_inclusionInjection z I ((do₀.transitive ω gt) : M.MemberSubset ω d)
      obtain_dep ⟨q,qi⟩ := ZF.exists_compositionInjection z I fb.1 gi
      exact (ZF.omega_not_le_finite_l I z hw n hn (ZF.exists_compositionInjection z I pi qi)).elim
  obtain_dep ⟨a,fa,raw⟩ := ZF.exists_compositionFunction z I (fb.1.1.mono_target_l I sub) en
  refine_pack ⟨d,a,dω,⟨fn0_of_function_l kp fa,⟨⟨⟨do₀,fa.1,fa.2.1⟩,?_⟩,?_⟩⟩,?_,?_⟩
  · intro i _ x ix
    obtain_dep ⟨_,δ,iδ,δx⟩ := (raw i x).mp ix
    exact inc.1.2 δ (sub δ (fb.1.1.output_mem_of_pairMember iδ)) x δx
  · intro i _ j _ ij x y ix jy
    obtain_dep ⟨_,α,iα,αx⟩ := (raw i x).mp ix
    obtain_dep ⟨_,δ,jδ,δy⟩ := (raw j y).mp jy
    have αδ := ((rel α δ).mp ((cl.relation_iff_mem z I order ((inv i α).mp iα) ((inv j δ).mp jδ)).mpr ij)).2.2
    exact inc.2 α (en.input_mem_of_pairMember αx) δ (en.input_mem_of_pairMember δy) αδ x y αx δy
  · intro i x ix
    obtain_dep ⟨_,δ,iδ,δx⟩ := (raw i x).mp ix
    exact ⟨δ,fb.1.1.output_mem_of_pairMember iδ,δx⟩
  · intro δ x hδ δx
    obtain_dep ⟨i,hi,iδ⟩ := fb.2 δ hδ
    exact ⟨i,(raw i x).mpr ⟨hi,δ,iδ,δx⟩⟩

/-- 把未出现于模板的末坐标当作回归检验点。同一回归颜色给出全部内部项的支撑上界。 -/
theorem Et_flat_d.ordinal_bound_l (z : M.Models ZF)
    {ω κ U H e β b c X B V u C T P D f A o p W t x : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u V C T P D f)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (alphabet : Ep_alphabet_d ω B A o p) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP z)) ω A W)
    (hom : Ep_homogeneous_d (kp_pair_l (ZF.modelsKP z)) ω κ c X u o p T W H)
    (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (cut : Rd_entry_d β b e) (hx : M.mem x κ) (value : Rd_entry_d t x f)
    (early : ∀ l s i y j, KPair_d M t l s → Rd_entry_d i y s → Rd_entry_d j y e → ¬ M.mem y B → M.mem j β) :
    M.mem x b := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have sub := measure.ultra.1.1 H large
  have ht := terms.graph.input_mem_of_pairMember value
  obtain_dep ⟨l,s,F₀,γ,code,γk,finite,bound,support⟩ := terms.support_l z hw lim en ht
  obtain_dep ⟨l',hl,s',hs,pair⟩ := (terms.domain t).mp ht
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
  obtain_dep ⟨m,hm,params⟩ := (terms.params s).mp hs
  let σ : Env M 2 := ⟨fun i => [e,B].get i,fun _ => e⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 2)) (.neg (.mem .newest (.bound 3)))) }
  obtain_dep ⟨F,sep⟩ := ZF.separation_exists_d z ψ σ F₀
  have read j : M.mem j F ↔ M.mem j F₀ ∧ ∃ y, Rd_entry_d j y e ∧ ¬ M.mem y B := by
    refine (sep j).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l z.1]
    rfl
  have subF : M.MemberSubset F F₀ := fun j hj => ((read j).mp hj).1
  obtain_dep ⟨d,a,hd,ha,ar,cover⟩ := ep_finite_enum_l z hw lim.1 en.1.1 inc
    (ZF.finite_subset_l I z finite subF) (fun i hi => lim.1.transitive γ γk i (bound i (subF i hi)))
  have fa := fn0_function_l kp ha.1
  have av := fa.mono_target_l I (fun x hx => (seeds x).mpr (Or.inr hx))
  have ai : M.IsSetInjectionFromTo I a d V := ⟨av,by
    intro i j x ix jx
    have hi := fa.input_mem_of_pairMember ix
    have hj := fa.input_mem_of_pairMember jx
    rcases (hw.members_areOrdinals kp d hd).wellOrder.linear.compare i hi j hj with eq | lt | gt
    · exact z.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d kp x (ha.2.2 i hi j hj lt x x ix jx)).elim
    · exact (KP.mem_irrefl_d kp x (ha.2.2 j hj i hi gt x x jx ix)).elim⟩
  have all i y (iy : Rd_entry_d i y s) : M.mem y B ∨ ∃ j, Rd_entry_d j y a := by
    rcases (seeds y).mp (params.output_mem_of_pairMember iy) with yB | yH
    · exact Or.inl yB
    · obtain_dep ⟨j,_,jy⟩ := en.2 y yH
      by_cases yB : M.mem y B
      · exact Or.inl yB
      · exact Or.inr (cover j y ((read j).mpr ⟨(support j).mpr ⟨y,i,jy,iy⟩,y,jy,yB⟩) jy)
  obtain_dep ⟨w,fw,inst,slots⟩ := ep_abstract_l z alphabet ((hw.isOrdinal kp).transitive d hd) ai params all
  have wW := (words w).mpr ⟨m,hm,fw⟩
  have bH := en.1.1.output_mem_of_pairMember cut
  have bκ := sub b bH
  have yb i y (iy : Rd_entry_d i y a) : M.mem y b := by
    obtain_dep ⟨j,hj,jy⟩ := ar i y iy
    obtain_dep ⟨v,r,jv,rv⟩ := (support j).mp (subF j hj)
    obtain_dep ⟨x,jx,nx⟩ := ((read j).mp hj).2
    have nv := en.1.1.1.2 j x v jx jv ▸ nx
    exact inc.2 j (en.1.1.input_mem_of_pairMember jy) β (en.1.1.input_mem_of_pairMember cut)
      (early l s r v j code rv jv nv) y b jy cut
  obtain_dep ⟨zero,nz⟩ := num_exists_l kp 0
  obtain_dep ⟨n,nn⟩ := num_exists_l kp 1
  have hn := num_mem_l z.1 hw nn
  have hz : ∀ i, ¬ M.mem i zero := nz
  obtain_dep ⟨k,add,uniq⟩ := ZF.ordinalAddition_existsUnique z I d (hw.members_areOrdinals kp n hn)
  have ext {y} (yH : M.mem y H) (ay : ∀ i v, Rd_entry_d i v a → M.mem v y) :
      ∃ q, Ep_tuple_d I k H q ∧ Rd_entry_d d y q ∧ Ep_eval_d I ω c X u o p l w q x := by
    obtain_dep ⟨n',v,n'n,seq,fv,si⟩ := wt_increasing_sequence_l I kp hw lim.1
      (fun _ : Fin 1 => y) (fun _ => sub y yH) (fun i j lt => (Nat.not_lt_zero i.val (by
        have eq : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
        exact eq ▸ lt)).elim)
    have e := num_unique_l z.1 n'n nn
    subst n'
    have vH := seq.function_l I kp nn (fun _ => yH)
    obtain_dep ⟨k',q,_,sum,fq,head,tail⟩ := ep_join_l z hw hd hn ha ⟨fn0_of_function_l kp vH,si⟩ (by
      intro i j v x iv jx
      obtain ⟨_,_,rfl⟩ := (seq.entries j x).mp jx
      exact ay i v iv)
    have eq := (uniq k' sum).trans (uniq k add).symm
    subst k'
    have zy := (seq.entries zero y).mpr ⟨0,nz,rfl⟩
    obtain_dep ⟨_,i,iz,iy⟩ := (tail.2 zero y).mp zy
    have dy := (ZF.ordinalAddition_zero_iff z I hz).mp iz ▸ iy
    have keep j v (hj : M.mem j d) : Rd_entry_d j v a ↔ Rd_entry_d j v q :=
      (head.2 j v).trans ⟨And.right,fun h => ⟨hj,h⟩⟩
    have same : Ep_inst_d o p w q s := by
      intro i v
      rw [inst i v]
      apply exists_congr
      intro a₀
      apply and_congr_right
      intro ia
      change (_ ∨ ∃ j, KPair_d M a₀ p j ∧ Rd_entry_d j v a) ↔
        (_ ∨ ∃ j, KPair_d M a₀ p j ∧ Rd_entry_d j v q)
      exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun aj => keep j v (slots i a₀ j ia aj))
    exact_pack ⟨q,fq,dy,s,t,params.1.1,same,code,((terms.values t x).mp value).2⟩
  have above {s} := nm_large_unbounded_l z lim.1 measure.ultra measure.nonprincipal measure.complete large s
  have double : ∃ y, M.mem y H ∧ M.mem x y ∧ M.mem b y := by
    rcases lim.1.wellOrder.linear.compare x hx b bκ with eq | lt | gt
    · obtain_dep ⟨y,yH,by₀⟩ := above bκ
      exact ⟨y,yH,(z.1.eq_of_same_members x b eq).symm ▸ by₀,by₀⟩
    · obtain_dep ⟨y,yH,by₀⟩ := above bκ
      exact ⟨y,yH,(lim.1.mem (sub y yH)).transitive b by₀ x lt,by₀⟩
    · obtain_dep ⟨y,yH,xy⟩ := above hx
      exact ⟨y,yH,xy,(lim.1.mem (sub y yH)).transitive x xy b gt⟩
  obtain_dep ⟨y,yH,xy,by₀⟩ := double
  obtain_dep ⟨q,hq,dy,ex⟩ := ext yH (fun i a ia => (lim.1.mem (sub y yH)).transitive b by₀ a (yb i a ia))
  obtain_dep ⟨r,hr,db,ev⟩ := ext bH yb
  obtain_dep ⟨j,y',ej,dj,xj⟩ := (hom.reg d n k l w hd hn hl wW add q r hq hr).mp ⟨x,y,ex,dy,xy⟩
  have jx := ej.unique_l z ev
  have yb := (fn0_function_l kp hr.1).1.2 d y' b dj db
  exact yb ▸ jx ▸ xj

/-- 在实际平坦项域中降低序数支撑。原标签与取值保持，参数图长度只要求内部属于 ω。 -/
theorem Et_flat_d.sh30_internal_l (z : M.Models ZF)
    {ω κ U H e β b c X B V u C T P D f A o p W L t x : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u V C T P D f)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (blim : M.IsLimitOrdinal β) (hβ : M.mem β κ)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (alphabet : Ep_alphabet_d ω B A o p) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP z)) ω A W)
    (hom : Ep_homogeneous_d (kp_pair_l (ZF.modelsKP z)) ω κ c X u o p T W H)
    (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (cut : Rd_entry_d β b e) (initial : Bp_initial_d (kp_pair_l (ZF.modelsKP z)) e β L)
    (below : M.mem x b) (value : Rd_entry_d t x f) :
    ∃ l s r, KPair_d M t l s ∧ ∃ s', KPair_d M r l s' ∧ Rd_entry_d r x f ∧
      ∀ i y, Rd_entry_d i y s' → M.mem y B ∨ M.mem y L := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have ht := terms.graph.input_mem_of_pairMember value
  obtain_dep ⟨l,s,F,_,ts,_,finite,_,support⟩ := terms.support_l z hw lim en ht
  obtain_dep ⟨l',hl,s₀,hs,pair⟩ := (terms.domain t).mp ht
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ts pair
  obtain_dep ⟨m,hm,params⟩ := (terms.params s).mp hs
  have all i (hi : M.mem i F) : M.mem i κ := by
    obtain_dep ⟨y,_,iy,_⟩ := (support i).mp hi
    exact en.1.1.input_mem_of_pairMember iy
  obtain ⟨F₀,h₀⟩ := KP.intersection_exists_d kp F β
  obtain ⟨F₁,h₁⟩ := KP.difference_exists_d kp β F
  have M₀ : M.MemberSubset F₀ F := fun i hi => ((h₀ i).mp hi).1
  have M₁ : M.MemberSubset F₁ F := fun i hi => ((h₁ i).mp hi).1
  by_cases ne : ∃ i, M.mem i F₁
  · obtain_dep ⟨h,a,hh,ha,aread,acover⟩ := ep_finite_enum_l z hw lim.1 en.1.1 inc
      (ZF.finite_subset_l I z finite M₀) (fun i hi => all i (M₀ i hi))
    obtain_dep ⟨n,v,hn,hv,vread,vcover⟩ := ep_finite_enum_l z hw lim.1 en.1.1 inc
      (ZF.finite_subset_l I z finite M₁) (fun i hi => all i (M₁ i hi))
    have subH := measure.ultra.1.1 H large
    have readLt {i j y w} (iy : Rd_entry_d i y e) (jw : Rd_entry_d j w e) (ij : M.mem i j) :=
      inc.2 i (en.1.1.input_mem_of_pairMember iy) j (en.1.1.input_mem_of_pairMember jw) ij y w iy jw
    have cross {i j} (iβ : M.mem i β) (jκ : M.mem j κ) (nj : ¬ M.mem j β) : M.mem i j := by
      rcases lim.1.wellOrder.linear.compare β hβ j jκ with eq | lt | gt
      · exact z.1.eq_of_same_members β j eq ▸ iβ
      · exact (lim.1.mem jκ).transitive β lt i iβ
      · exact (nj gt).elim
    have av i j y w (iy : Rd_entry_d i y a) (jw : Rd_entry_d j w v) : M.mem y w := by
      obtain_dep ⟨δ,hδ,δy⟩ := aread i y iy
      obtain_dep ⟨ε,hε,εw⟩ := vread j w jw
      exact readLt δy εw (cross ((h₀ δ).mp hδ).2 (all ε (M₁ ε hε)) ((h₁ ε).mp hε).2)
    obtain_dep ⟨k,q,hk,add,hq,aq,vq⟩ := ep_join_l z hw hh hn ha hv av
    have Hseed : M.MemberSubset H V := fun y hy => (seeds y).mpr (Or.inr hy)
    have Bseed : M.MemberSubset B V := fun y hy => (seeds y).mpr (Or.inl hy)
    have qV := fn0_function_l kp (hq.1.mono_target_l Hseed)
    have ko := hw.members_areOrdinals kp k hk
    have inj : M.IsSetInjectionFromTo I q k V := ⟨qV,by
      intro i j y iy jy
      have hi := qV.input_mem_of_pairMember iy
      have hj := qV.input_mem_of_pairMember jy
      rcases ko.wellOrder.linear.compare i hi j hj with eq | lt | gt
      · exact z.1.eq_of_same_members i j eq
      · exact (KP.mem_irrefl_d kp y (hq.2.2 i hi j hj lt y y iy jy)).elim
      · exact (KP.mem_irrefl_d kp y (hq.2.2 j hj i hi gt y y jy iy)).elim⟩
    have qcover i y (iy : Rd_entry_d i y s) : M.mem y B ∨ ∃ j, Rd_entry_d j y q := by
      rcases (seeds y).mp (params.output_mem_of_pairMember iy) with yB | yH
      · exact Or.inl yB
      · obtain_dep ⟨δ,_,δy⟩ := en.2 y yH
        have hδ := (support δ).mpr ⟨y,i,δy,iy⟩
        by_cases δβ : M.mem δ β
        · obtain_dep ⟨j,jy⟩ := acover δ y ((h₀ δ).mpr ⟨hδ,δβ⟩) δy
          exact Or.inr ⟨j,((aq.2 j y).mp jy).2⟩
        · obtain_dep ⟨j,jy⟩ := vcover δ y ((h₁ δ).mpr ⟨hδ,δβ⟩) δy
          obtain_dep ⟨_,i,_,iy⟩ := (vq.2 j y).mp jy
          exact Or.inr ⟨i,iy⟩
    obtain_dep ⟨w,fw,inst,bounds⟩ := ep_abstract_l z alphabet ((hw.isOrdinal kp).transitive k hk) inj params qcover
    have wW := (words w).mpr ⟨m,hm,fw⟩
    have eval : Ep_eval_d I ω c X u o p l w q x :=
      ⟨s,t,params.1.1,inst,ts,((terms.values t x).mp value).2⟩
    have f₀β : M.MemberSubset F₀ β := fun i hi => ((h₀ i).mp hi).2
    obtain ⟨δ,δβ,δbound⟩ : ∃ δ, M.mem δ β ∧ ∀ j, M.mem j F₀ → M.mem j δ := by
      by_cases pos : ∃ j, M.mem j F₀
      · obtain_dep ⟨c,hc,max⟩ := ZF.finite_max_l I z hw blim.1 (ZF.finite_subset_l I z finite M₀) f₀β pos
        obtain_dep ⟨δ,hδ,cδ⟩ := blim.2.2 c (f₀β c hc)
        exact ⟨δ,hδ,fun i hi => (max i hi).elim
          (fun ic => (blim.1.mem hδ).transitive c cδ i ic) (fun eq => eq.symm ▸ cδ)⟩
      · obtain ⟨δ,hδ⟩ := blim.2.1
        exact ⟨δ,hδ,fun j hj => (pos ⟨j,hj⟩).elim⟩
    obtain_dep ⟨v',hv',run⟩ := ep_run_l z hw blim (lim.1.transitive β hβ) δβ hn en.1.1 inc
    have av' i j y w (iy : Rd_entry_d i y a) (jw : Rd_entry_d j w v') : M.mem y w := by
      obtain_dep ⟨ε,hε,εy⟩ := aread i y iy
      obtain_dep ⟨hj,γ,hγ,sum,γw⟩ := (run j w).mp jw
      have εγ := (ZF.ordinalAddition_left_eq_or_mem z I ((hw.members_areOrdinals kp n hn).mem hj) sum).elim
        (fun eq => eq ▸ δbound ε hε) (fun lt => (blim.1.mem hγ).transitive δ lt ε (δbound ε hε))
      exact readLt εy γw εγ
    have v'v i j y w (iy : Rd_entry_d i y v') (jw : Rd_entry_d j w v) : M.mem y w := by
      obtain_dep ⟨_,γ,hγ,_,γy⟩ := (run i y).mp iy
      obtain_dep ⟨ε,hε,εw⟩ := vread j w jw
      exact readLt γy εw (cross hγ (all ε (M₁ ε hε)) ((h₁ ε).mp hε).2)
    have ab i y (iy : Rd_entry_d i y a) : M.mem y b := by
      obtain_dep ⟨δ,hδ,δy⟩ := aread i y iy
      exact readLt δy cut (f₀β δ hδ)
    have bv i y (iy : Rd_entry_d i y v) : b = y ∨ M.mem b y := by
      obtain_dep ⟨δ,hδ,δy⟩ := vread i y iy
      rcases lim.1.wellOrder.linear.compare β hβ δ (all δ (M₁ δ hδ)) with eq | lt | gt
      · exact Or.inl (en.1.1.1.2 δ b y (z.1.eq_of_same_members β δ eq ▸ cut) δy)
      · exact Or.inr (readLt cut δy lt)
      · exact (((h₁ δ).mp hδ).2 gt).elim
    obtain_dep ⟨zero,hz⟩ := KP.exists_empty kp
    obtain ⟨δ₀,hδ₀⟩ := ne
    obtain_dep ⟨y,_,δ₀y⟩ := en.1.1.2.2 δ₀ (all δ₀ (M₁ δ₀ hδ₀))
    obtain_dep ⟨i,iy⟩ := vcover δ₀ y hδ₀ δ₀y
    have nz := (hw.members_areOrdinals kp n hn).empty_mem_of_nonempty kp
      ⟨i,(fn0_function_l kp hv.1).input_mem_of_pairMember iy⟩ hz
    obtain_dep ⟨q',hq',aq',vq',val⟩ := ep_shift_l z hw lim measure large en inc
      (subH b (en.1.1.output_mem_of_pairMember cut)) hom hh hn hl wW hz nz add
      ha hv' hv hq aq vq ab av' v'v bv below eval
    obtain_dep ⟨s',r,rel,inst',code,val'⟩ := val
    obtain_dep ⟨s₁,fs₁,is₁⟩ := Ep_inst_d.exists_l z alphabet Bseed fw
      (fn0_function_l kp (hq'.1.mono_target_l Hseed)) bounds
    have same := rel.eq_of_pairMember_iff z.1 fs₁.1.1 (fun i y => (inst' i y).trans (is₁ i y).symm)
    subst s₁
    have rd := (terms.domain r).mpr ⟨l,hl,s',(terms.params s').mpr ⟨m,hm,fs₁⟩,code⟩
    refine_pack ⟨l,s,r,ts,s',code,(terms.values r x).mpr ⟨rd,val'⟩,?_⟩
    intro i y iy
    obtain_dep ⟨a₀,ia,read⟩ := (inst' i y).mp iy
    rcases read with ay | ⟨j,_,jy⟩
    · rcases (alphabet.read a₀).mp (fw.output_mem_of_pairMember ia) with ⟨b',hb',code'⟩ | ⟨j,_,code'⟩
      · exact Or.inl ((kpair_injective_l M ay code').2.symm ▸ hb')
      · exact (alphabet.distinct (kpair_injective_l M ay code').1).elim
    · apply Or.inr
      have jκ := (fn0_function_l kp hq'.1).input_mem_of_pairMember jy
      rcases (ZF.ordinalAddition_mem_iff z I (hw.members_areOrdinals kp n hn) add).mp jκ with hj | ⟨i,hi,ji⟩
      · obtain_dep ⟨δ,hδ,δy⟩ := aread j y ((aq'.2 j y).mpr ⟨hj,jy⟩)
        exact (initial y).mpr ⟨δ,f₀β δ hδ,δy⟩
      · obtain_dep ⟨_,δ,hδ,_,δy⟩ := (run i y).mp ((vq'.2 i y).mpr ⟨hi,j,ji,jy⟩)
        exact (initial y).mpr ⟨δ,hδ,δy⟩
  · refine_pack ⟨l,s,t,ts,s,ts,value,?_⟩
    intro i y iy
    rcases (seeds y).mp (params.output_mem_of_pairMember iy) with yB | yH
    · exact Or.inl yB
    · obtain_dep ⟨δ,_,δy⟩ := en.2 y yH
      have hδ := (support δ).mpr ⟨y,i,δy,iy⟩
      by_cases δβ : M.mem δ β
      · exact Or.inr ((initial y).mpr ⟨δ,δβ,δy⟩)
      · exact (ne ⟨δ,(h₁ δ).mpr ⟨hδ,δβ⟩⟩).elim

/-- 任意低于分隔点的实际商值，在同一等价类中有更早支撑的内部项代表。 -/
theorem Et_quotient_d.sh30_internal_l (z : M.Models ZF)
    {ω κ U H e β b c X B V u C T P D f A o p W L R E q Q v P₀ a x : M.Domain}
    (quotient : Et_quotient_d D f X R E q Q v P₀)
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u V C T P D f)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (blim : M.IsLimitOrdinal β) (hβ : M.mem β κ)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (alphabet : Ep_alphabet_d ω B A o p) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP z)) ω A W)
    (hom : Ep_homogeneous_d (kp_pair_l (ZF.modelsKP z)) ω κ c X u o p T W H)
    (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (cut : Rd_entry_d β b e) (initial : Bp_initial_d (kp_pair_l (ZF.modelsKP z)) e β L)
    (below : M.mem x b) (value : Rd_entry_d a x v) :
    ∃ r l s, KPair_d M r l s ∧ Rd_entry_d r a q ∧ Rd_entry_d r x f ∧
      ∀ i y, Rd_entry_d i y s → M.mem y B ∨ M.mem y L := by
  let kp := ZF.modelsKP z
  obtain_dep ⟨t,ta⟩ := (quotient.classes.range a).mp (quotient.values.bound_l value).1
  obtain_dep ⟨y,_,ty⟩ := terms.graph.2.2 t (quotient.classes.function.bound_l ta).1
  have eq := (fn0_function_l kp quotient.values).1.2 a y x (quotient.commute t a y ta ty) value
  obtain_dep ⟨l,s,r,_,s',rs,rx,support⟩ := terms.sh30_internal_l z hw lim blim hβ
    measure large alphabet words hom seeds en inc cut initial below (eq ▸ ty)
  obtain_dep ⟨a',_,ra⟩ := quotient.classes.function.2.1 r (terms.graph.input_mem_of_pairMember rx)
  have same := quotient.injective a' a x (quotient.commute r a' x ra rx) value
  exact_pack ⟨r,l,s',rs,same ▸ ra,rx,support⟩

end YesMetaZFC.SetTheory.Internal
