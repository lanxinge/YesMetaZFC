import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalPrefix
import YesMetaZFC.Model.SetTheory.EM.OrdinalHeight

/-! # 同一正规测度所实现的任意小项模型的连续性与高度 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

/-- 序数值域的共同高度见证。域和图均是背景模型中的实际集合。 -/
def Ep_height_d (I : kpair_convention_l.Interpretation M) (ω δ e c X B u R K : M.Domain) : Prop :=
  ∃ C T L V P D f O E F g j S q Q v P₀,
    Bp_initial_d I e δ L ∧ M.IsRestrictionOf I E e δ ∧
    (∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L) ∧ Et_flat_d I ω c X u V C T P D f ∧
    Et_quotient_d D f X R S q Q v P₀ ∧
    (∀ x, M.mem x O ↔ M.IsOrdinal x ∧ ∃ a, Rd_entry_d a x v) ∧
    (∀ x y, Rd_entry_d x y F ↔ M.mem x O ∧ M.mem y O ∧ M.mem x y) ∧
    M.IsWellOrderType I F O δ ∧ M.IsSetBijectionFromTo I g O δ ∧
    (∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b)) ∧
    (∀ i y, Rd_entry_d i y j ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y g) ∧
    M.IsSetBijectionFromTo I j δ K ∧ M.IsNormalOrdinalSequence I j δ ∧ Oc_club_d δ K ∧
    (∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b E → ∃ L' V' P' D' f' E',
      Bp_initial_d I e β L' ∧ M.IsSetBijectionFromTo I E' β L' ∧
      (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧
      Et_flat_d I ω c X u V' C T P' D' f' ∧
      ∀ x, (M.IsOrdinal x ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b) ∧
    ∀ β a ν, M.IsLimitOrdinal β → M.PairMember I β a j → M.IsInfiniteCardinal I ω ν →
      M.CardinalLessOrEqual I B ν → M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I a ν

/-- 对实际项域限制种子并取序数值域。所得良序的序型恰为指标 δ，且实际坍塌图把
    不可分辨元送成 δ 上的连续 club 枚举。整个证明消费同一测度与实际公式、参数图。 -/
theorem Et_flat_d.ordinal_height_l (z : M.Models ZF)
    {ω κ δ U H e c X R B V u C T P D f μ : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u V C T P D f)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) δ) (δκ : M.MemberSubset δ κ)
    (hμ : M.mem μ δ) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP z)) ω κ c X B u H)
    (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ L V₀ P₀ D₀ f₀ O E F g j K,
      Bp_initial_d I e δ L ∧ M.IsRestrictionOf I E e δ ∧
      (∀ x, M.mem x V₀ ↔ M.mem x B ∨ M.mem x L) ∧ Et_flat_d I ω c X u V₀ C T P₀ D₀ f₀ ∧
      (∀ x, M.mem x O ↔ M.mem x κ ∧ ∃ t, Rd_entry_d t x f₀) ∧
      (∀ x y, Rd_entry_d x y F ↔ M.mem x O ∧ M.mem y O ∧ M.mem x y) ∧
      M.IsWellOrderType I F O δ ∧ M.IsSetBijectionFromTo I g O δ ∧
      (∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b)) ∧
      (∀ i y, Rd_entry_d i y j ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y g) ∧
      M.IsSetBijectionFromTo I j δ K ∧ M.IsNormalOrdinalSequence I j δ ∧ Oc_club_d δ K ∧
      (∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b E → ∃ L' V' P' D' f' E',
        Bp_initial_d I e β L' ∧ M.IsSetBijectionFromTo I E' β L' ∧
        (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧
        Et_flat_d I ω c X u V' C T P' D' f' ∧
        ∀ x, (M.mem x κ ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b) ∧
      ∀ β a ν, M.IsLimitOrdinal β → Rd_entry_d β a j → M.IsInfiniteCardinal I ω ν →
        M.CardinalLessOrEqual I B ν → M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I a ν := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have subH := measure.ultra.1.1 H large
  have lim : M.IsLimitOrdinal κ := ⟨ord,(measure.ultra.2.1 H large).imp fun y hy => subH y hy,
    fun i hi => (nm_large_unbounded_l z ord measure.ultra measure.nonprincipal measure.complete large i hi).imp
      fun y hy => ⟨subH y hy.1,hy.2⟩⟩
  obtain ⟨C',T',A,o,p,W,codes,labels,alphabet,words,hom⟩ := ready
  have eC := scode_unique_l I z.1 codes terms.codes
  subst C'
  have eT := z.1.eq_of_same_members T' T (fun t => (labels t).trans (terms.labels t).symm)
  subst T'
  have stage {α} (αo : M.IsOrdinal α) (ακ : M.MemberSubset α κ) := terms.prefix_l z hw αo ακ seeds en.1.1 inc
  have certificate : Ep_ready_d I ω κ c X B u H :=
    ⟨C,T,A,o,p,W,terms.codes,terms.labels,alphabet,words,hom⟩
  obtain ⟨L,V₀,P₀,D₀,f₀,E,initial,res,eb,ei,union,part,read⟩ := stage reg.1.1 δκ
  obtain ⟨Y,range⟩ := ZF.exists_range_of_setFunction z I part.graph.1 part.graph.2.1
  obtain ⟨O,os⟩ := KP.intersection_exists_d kp κ Y
  have ospec x : M.mem x O ↔ M.mem x κ ∧ ∃ t, Rd_entry_d t x f₀ := (os x).trans (and_congr_right fun _ => range x)
  have eO : M.IsSetFunctionFromTo I E δ O := ⟨eb.1.1.1,eb.1.1.2.1,fun i hi =>
    (eb.1.1.2.2 i hi).imp fun y iy => ⟨(ospec y).mpr ⟨subH y (en.1.1.output_mem_of_pairMember ((res.2 i y).mp iy.2).2),
      part.seed_l z hw source tr ((union y).mpr (Or.inr iy.1))⟩,iy.2⟩⟩
  have bound_stage {α L Vₐ Pₐ Dₐ fₐ Eₐ t x : M.Domain} (αl : M.IsLimitOrdinal α)
      (ea : M.IsSetBijectionFromTo I Eₐ α L) (res : M.IsRestrictionOf I Eₐ e α)
      (union : ∀ y, M.mem y Vₐ ↔ M.mem y B ∨ M.mem y L)
      (part : Et_flat_d I ω c X u Vₐ C T Pₐ Dₐ fₐ)
      (read : ∀ t x, Rd_entry_d t x fₐ → Rd_entry_d t x f)
      (hx : M.mem x κ) (tx : Rd_entry_d t x fₐ) :
      ∃ i y, M.mem i α ∧ Rd_entry_d i y Eₐ ∧ M.mem x y := by
    obtain ⟨l,s,F,i,code,hi,_,Fs,supp⟩ := part.support_l z hw αl ea (part.graph.input_mem_of_pairMember tx)
    obtain ⟨y,_,iy⟩ := ea.1.1.2.2 i hi
    have ie := ((res.2 i y).mp iy).2
    refine ⟨i,y,hi,iy,terms.ordinal_bound_l z hw lim measure large alphabet words hom seeds en inc ie hx (read t x tx) ?_⟩
    intro l' s' j b a code' jb ab nb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
    obtain ⟨l',_,s',hs,q⟩ := (part.domain t).mp (part.graph.input_mem_of_pairMember tx)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code q
    obtain ⟨n,_,fn⟩ := (part.params s).mp hs
    have bL := ((union b).mp (fn.output_mem_of_pairMember jb)).resolve_left nb
    obtain ⟨k,_,kb⟩ := ea.2 b bL
    have eq := en.1.2 a k b ab ((res.2 k b).mp kb).2
    exact eq.symm ▸ Fs k ((supp k).mpr ⟨b,j,kb,jb⟩)
  have cofinal x (hx : M.mem x O) : ∃ i y, Rd_entry_d i y E ∧ M.mem x y := by
    obtain ⟨hx,t,tx⟩ := (ospec x).mp hx
    obtain ⟨i,y,_,iy,xy⟩ := bound_stage reg.isLimitOrdinal eb res union part (fun t x h => ((read t x).mp h).1) hx tx
    exact ⟨i,y,iy,xy⟩
  have short β b (bl : M.IsLimitOrdinal β) (βb : Rd_entry_d β b E) :
      ∃ L' V' P' D' f' E', Bp_initial_d I e β L' ∧ M.IsRestrictionOf I E' e β ∧
        M.IsSetBijectionFromTo I E' β L' ∧ (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧
        Et_flat_d I ω c X u V' C T P' D' f' ∧ (∀ t x, Rd_entry_d t x f' → Rd_entry_d t x f) ∧
        ∀ x, (M.mem x κ ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b := by
    have βδ := eb.1.1.input_mem_of_pairMember βb
    have βκ := δκ β βδ
    have βe := ((res.2 β b).mp βb).2
    obtain ⟨L',V',P',D',f',E',cut,res',eb',_,union',part',read'⟩ := stage bl.1 (ord.transitive β βκ)
    have exactCut := terms.limit_ordinal_cut_l z hw lim bl βe measure large certificate seeds en inc cut union' part' read'
    refine ⟨L',V',P',D',f',E',cut,res',eb',union',part',fun t x h => ((read' t x).mp h).1,fun x => ?_⟩
    refine ⟨?_,fun ⟨hx,xb⟩ => ?_⟩
    · intro hx
      have xb := ((exactCut x).mp hx).1
      obtain ⟨xκ,t,tx⟩ := hx
      obtain ⟨full,l,s,ls,params⟩ := (read' t x).mp tx
      have inSeed i y (iy : Rd_entry_d i y s) : M.mem y V₀ := by
        refine (union y).mpr (((union' y).mp (params i y iy)).imp_right ?_)
        intro hy
        obtain ⟨j,hj,jy⟩ := (cut y).mp hy
        exact (initial y).mpr ⟨j,reg.1.1.transitive β βδ j hj,jy⟩
      exact ⟨(ospec x).mpr ⟨xκ,t,(read t x).mpr ⟨full,l,s,ls,inSeed⟩⟩,xb⟩
    · obtain ⟨_,t,tx⟩ := (ospec x).mp hx
      exact (exactCut x).mpr ⟨xb,t,((read t x).mp tx).1⟩
  have before β b (bl : M.IsLimitOrdinal β) (βb : Rd_entry_d β b E) :
      (∀ x, M.mem x O → M.mem x b → ∃ i y, M.mem i β ∧ Rd_entry_d i y E ∧ M.mem x y) ∧
      ∀ ν, M.IsInfiniteCardinal I ω ν → M.CardinalLessOrEqual I B ν → M.CardinalLessOrEqual I β ν →
        ∃ P, (∀ x, M.mem x P ↔ M.mem x O ∧ M.mem x b) ∧ M.CardinalLessOrEqual I P ν := by
    have βδ := eb.1.1.input_mem_of_pairMember βb
    obtain ⟨_,_,_,_,f',_,_,res',eb',union',part',read',exactCut⟩ := short β b bl βb
    have capture x (hx : M.mem x O) (xb : M.mem x b) : ∃ t, Rd_entry_d t x f' := by
      exact ((exactCut x).mpr ⟨hx,xb⟩).2
    refine ⟨?_,?_⟩
    · intro x hx xb
      obtain ⟨t,tx⟩ := capture x hx xb
      obtain ⟨i,y,hi,iy,xy⟩ := bound_stage bl eb' res' union' part' read'
        ((ospec x).mp hx).1 tx
      exact ⟨i,y,hi,(res.2 i y).mpr ⟨reg.1.1.transitive β βδ i hi,((res'.2 i y).mp iy).2⟩,xy⟩
    · intro ν inf bν aν
      obtain ⟨i,ii⟩ := bν
      obtain ⟨k,kk⟩ := aν
      obtain ⟨v,iv,_⟩ := ZF.exists_inverseBijectionWithPairs z I eb'
      have szV := ZF.infinite_union_two_l I z hw inf ⟨i,ii⟩
        (ZF.exists_compositionInjection z I iv.1 kk) union'
      obtain ⟨Y',yr⟩ := ZF.exists_range_of_setFunction z I part'.graph.1 part'.graph.2.1
      obtain ⟨P,ps⟩ := KP.intersection_exists_d kp O b
      obtain ⟨l,ll⟩ := ZF.exists_inclusionInjection z I (source := P) (target := Y') (fun x hx =>
        (yr x).mpr (capture x ((ps x).mp hx).1 ((ps x).mp hx).2))
      obtain ⟨m,mm⟩ := part'.range_bound_l z hw inf szV yr
      exact ⟨P,ps,ZF.exists_compositionInjection z I ll mm⟩
  have small β b (bl : M.IsLimitOrdinal β) (βb : Rd_entry_d β b E) :
      ∃ P ν, M.mem ν δ ∧ (∀ x, M.mem x P ↔ M.mem x O ∧ M.mem x b) ∧ M.CardinalLessOrEqual I P ν := by
    obtain ⟨ν,hν,inf,bν,aν⟩ := ZF.common_cardinal_l I z reg.1.1 above hμ (eb.1.1.input_mem_of_pairMember βb)
    obtain ⟨i,ii⟩ := bound
    obtain ⟨l,ll⟩ := bν
    obtain ⟨P,ps,sz⟩ := (before β b bl βb).2 ν inf (ZF.exists_compositionInjection z I ii ll) aν
    exact ⟨P,ν,hν,ps,sz⟩
  obtain ⟨F,g,j,K,Fread,type,bg,iso,comp,bj,normal,club⟩ := ep_ordinal_height_l z hw above reg ord
    (fun x hx => ((ospec x).mp hx).1) eO ei cofinal (fun β b bl βb => (before β b bl βb).1) small
  refine ⟨L,V₀,P₀,D₀,f₀,O,E,F,g,j,K,initial,res,union,part,ospec,Fread,type,bg,iso,comp,bj,normal,club,?_,?_⟩
  · intro β b bl βb
    obtain ⟨L',V',P',D',f',E',init',_,eb',union',part',_,cut⟩ := short β b bl βb
    exact ⟨L',V',P',D',f',E',init',eb',union',part',cut⟩
  intro β a ν bl βa inf bν aν
  obtain ⟨b,βb,ba⟩ := (comp β a).mp βa
  obtain ⟨P,ps,sz⟩ := (before β b bl βb).2 ν inf bν aν
  obtain ⟨v,vr⟩ := ZF.exists_restriction z I g P
  have vf := vr.isSetFunctionFromTo bg.1.1 (fun x hx => ((ps x).mp hx).1)
  have vfa : M.IsSetFunctionFromTo I v P a := ⟨vf.1,vf.2.1,fun x hx => (vf.2.2 x hx).imp fun y hy =>
    ⟨(iso x b y a ((vr.2 x y).mp hy.2).2 ba).mp ((ps x).mp hx).2,hy.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I v P a := by
    intro y hy
    obtain ⟨x,hx,xy⟩ := bg.2 y (reg.1.1.transitive a (bg.1.1.output_mem_of_pairMember ba) y hy)
    have px := (ps x).mpr ⟨hx,(iso x b y a xy ba).mpr hy⟩
    exact ⟨x,px,(vr.2 x y).mpr ⟨px,xy⟩⟩
  exact ZF.ordinal_image_bound_l I z inf.1.1 sz vfa onto

/-- 在原相对层的序数截口上，连续性和高度适用于实际取值商的全部序数值。 -/
theorem ep_height_l (z : M.Models ZF)
    {ω κ δ U H e c X R B u μ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) δ) (δκ : M.MemberSubset δ κ)
    (hμ : M.mem μ δ) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (top : ¬ M.mem κ X) (base : M.MemberSubset B X) (hu : M.mem u X)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP z)) ω κ c X B u H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) :
    ∃ K, Ep_height_d (kp_pair_l (ZF.modelsKP z)) ω δ e c X B u R K := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain ⟨V,seeds⟩ := KP.exists_unionOfTwo kp B H
  obtain ⟨C,T,P,D,f,terms⟩ := et_flat_exists_l I z hw c hu
    (fun x hx => ((seeds x).mp hx).elim (base x) (fun hx => sub x (measure.ultra.1.1 H large x hx)))
  obtain ⟨L,V₀,P₀,D₀,f₀,O,E,F,g,j,K,init,res,small,part,read,rel,type,bg,iso,comp,bj,normal,club,short,budget⟩ :=
    terms.ordinal_height_l z hw ord above reg δκ hμ bound source tr measure large ready seeds en inc
  have fn := fn0_of_function_l kp part.graph
  obtain ⟨S,q,Q,v,P₁,quotient⟩ := et_quotient_exists_l z fn R
  obtain ⟨Y,_,yr,onto⟩ := quotient.range_l z fn
  have exactOrd x (hx : M.mem x X) (ox : M.IsOrdinal x) : M.mem x κ := by
    rcases Structure.IsOrdinal.trichotomy z.1 ox ord (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp x κ) with eq | lt | gt
    · exact (top (z.1.eq_of_same_members x κ eq ▸ hx)).elim
    · exact lt
    · exact (top (tr x hx κ gt)).elim
  refine ⟨K,C,T,L,V₀,P₀,D₀,f₀,O,E,F,g,j,S,q,Q,v,P₁,init,res,small,part,quotient,
    ?_,rel,type,bg,iso,comp,bj,normal,club,?_,budget⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨hx,t,tx⟩ := (read x).mp hx
      obtain ⟨a,_,ax⟩ := onto x ((yr x).mpr ⟨t,tx⟩)
      exact ⟨ord.mem hx,a,ax⟩
    · rintro ⟨ox,a,ax⟩
      obtain ⟨t,ta⟩ := (quotient.classes.range a).mp (quotient.values.bound_l ax).1
      obtain ⟨y,_,ty⟩ := part.graph.2.2 t (quotient.classes.function.bound_l ta).1
      have eq := (fn0_function_l kp quotient.values).1.2 a y x (quotient.commute t a y ta ty) ax
      exact (read x).mpr ⟨exactOrd x (quotient.values.bound_l ax).2 ox,t,eq ▸ ty⟩
  · intro β b bl βb
    obtain ⟨L',V',P',D',f',E',init',eb',union',part',cut⟩ := short β b bl βb
    refine ⟨L',V',P',D',f',E',init',eb',union',part',fun x => ?_⟩
    exact (and_congr_left fun ⟨t,tx⟩ => ⟨exactOrd x (part'.graph.output_mem_of_pairMember tx),ord.mem⟩).trans (cut x)

/-- 在任一实际可测源中，从原可测见证同时产生蓝图及指定长度项商的序数坍塌。
    基集不必是该源中的全体实数。 -/
theorem bp_measurable_height_l (hM : M.Models ZFDC) {𝒞 : OrderedPairConvention}
    (K : 𝒞.Interpretation M) {ω κ δ μ c X R B u : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d K κ)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) δ)
    (hδ : M.mem δ κ) (hμ : M.mem μ δ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (top : ¬ M.mem κ X) (base : M.MemberSubset B X) (hu : M.mem u X) :
    let I := kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))
    ∃ U H e J d K₀, Nm_measure_d κ U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I e κ H ∧ Bp_set_d I ω c X B u H J d ∧
      Ep_height_d I ω δ e c X B u R K₀ := by
  let z := ZFDC.models_zf_l hM
  let I := kp_pair_l (ZF.modelsKP z)
  obtain ⟨ν,hν,inf,μν,_⟩ := ZF.common_cardinal_l I z reg.1.1 above hμ hμ
  obtain ⟨a,ia⟩ := small
  obtain ⟨b,ib⟩ := μν
  have bound := ZF.exists_compositionInjection z I ia ib
  obtain ⟨U,H,e,_,_,_,_,_,J,_,_,d,measure,large,en,inc,_,_,bp,ready⟩ :=
    bp_measurable_ready_l hM K hw meas (meas.1.1.transitive δ hδ ν hν)
      (c := c) (X := X) (u := u) inf bound
  obtain ⟨K₀,height⟩ := ep_height_l z hw meas.1.1 above reg (meas.1.1.transitive δ hδ)
    hν bound source tr sub top base hu measure large ready en inc
  exact ⟨U,H,e,J,d,K₀,measure,large,en,bp,height⟩

end YesMetaZFC.SetTheory.Internal
