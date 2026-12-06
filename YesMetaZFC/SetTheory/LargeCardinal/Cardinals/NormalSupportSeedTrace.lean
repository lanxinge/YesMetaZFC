import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportSuccessorModel
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTransitive
import YesMetaZFC.Model.SetTheory.Source.Theory

/-! # 末种子衍生的相对正规测度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在末坐标处读旧集合的成员关系，等价于在旧有限幂中读原测度的成员关系。 -/
theorem nm_power_seed_pull_l
    {ω κ U n m P Q V W S X R t f g h : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (space : Fseq_space_d I ω κ S)
    (fp : ∀ s, M.mem s P ↔ Fn0_d n κ s) (fq : ∀ z, M.mem z Q ↔ Fn0_d m κ z)
    (vp : Nm_power_d Z n P U V) (wq : Nm_power_d Z m Q U W)
    (subX : M.MemberSubset κ X) (memR : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (ft : Fn0_d Q P t) (drop : ∀ z s a, M.mem z Q → M.mem s P → Nm_append_d Z n s a z → Rd_entry_d z s t)
    (ff : Fn0_d P X f) (fg : Fn0_d Q X g) (fh : Cp0_d Q P X t f h)
    (last : ∀ z x, M.mem z Q → Rd_entry_d n x z → Rd_entry_d z x g)
    (sub : ∃ B, M.mem B V ∧ ∀ s, M.mem s B → ∃ a, Rd_entry_d s a f ∧ M.MemberSubset a κ) :
    Rp_rel_d I X W R g h ↔ ∃ B, M.mem B V ∧ ∀ s, M.mem s B → ∃ a, Rd_entry_d s a f ∧ M.mem a U := by
  let kp := ZF.modelsKP Z
  have on := hw.members_areOrdinals kp n hn
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn fp vp
  obtain ⟨H,hfam⟩ := ZF.exists_functionSpace Z I κ X
  obtain ⟨r,fr,cr⟩ := nm_curry_l Z on hm fp fq fg hfam
  obtain ⟨u,fu,cu⟩ := nm_curry_l Z on hm fp fq fh.1 hfam
  have values {s a b N : M.Domain} (sa : Rd_entry_d s a r) (sb : Rd_entry_d s b u) (sN : Rd_entry_d s N f)
      {x : M.Domain} (hx : M.mem x κ) : Rd_entry_d x x a ∧ Rd_entry_d x N b := by
    have sP := (ff.bound_l sN).1
    obtain ⟨z,app,fz⟩ := nm_append_full_l Z on hm ((fp s).mp sP) hx
    have zQ := (fq z).mpr fz
    have ds := drop z s x zQ sP app
    exact ⟨(((cr s a).mp sa).2.2 x x).mpr
      ⟨hx,z,app,last z x zQ ((app.2 n x).mpr (Or.inr ⟨rfl,rfl⟩))⟩,
      (((cu s b).mp sb).2.2 x N).mpr ⟨hx,z,app,(fh.value_l ft ff ds).mpr sN⟩⟩
  refine (nm_curry_atom_l Z false hw hκ wκ measure hn hm space fp fq vp wq fr fu cr cu).trans ?_
  constructor
  · rintro ⟨A,hA,read⟩
    obtain ⟨B,hB,cover⟩ := sub
    obtain ⟨C,hC,ca,cb⟩ := ultra.1.base_l.meet A B hA hB
    refine ⟨C,hC,fun s hs => ?_⟩
    obtain ⟨a,ha,b,hb,sa,sb,L,hL,rl⟩ := read s (ca s hs)
    obtain ⟨N,sN,nκ⟩ := cover s (cb s hs)
    refine ⟨N,sN,measure.ultra.1.2.2.1 L N hL ?_ nκ⟩
    intro x hx
    obtain ⟨x',_,N',_,ax,bx,edge⟩ := rl x hx
    obtain ⟨ax',bx'⟩ := values sa sb sN (measure.ultra.1.1 L hL x hx)
    have ex := ((hfam a).mp ha).1.2 x x' x ax ax'
    have ey := ((hfam b).mp hb).1.2 x N' N bx bx'
    exact ex ▸ ey ▸ ((memR x' N').mp edge).2.2
  · rintro ⟨A,hA,read⟩
    refine ⟨A,hA,fun s hs' => ?_⟩
    obtain ⟨N,sN,hN⟩ := read s hs'
    have sd := (ff.bound_l sN).1
    obtain ⟨a,ha,sa⟩ := fr.2.2 s sd
    obtain ⟨b,hb,sb⟩ := fu.2.2 s sd
    refine ⟨a,ha,b,hb,sa,sb,N,hN,fun x hx => ?_⟩
    have xκ := measure.ultra.1.1 N hN x hx
    obtain ⟨ax,bx⟩ := values sa sb sN xκ
    exact ⟨x,subX x xκ,N,(ff.bound_l sN).2,ax,bx,(memR x N).mpr ⟨subX x xκ,(ff.bound_l sN).2,hx⟩⟩

/-- 在任意序数后继，种子读出的旧阶段子集恰是原测度的阶段像。 -/
theorem nm_stage_seed_read_l (hZFC : M.Models ZFC)
    {ω κ X c R S G U α β D q j Y d K p l Y' d' K' k t κ₀ r a w U₀ : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oa : M.IsOrdinal α) (succ : M.SuccessorOf β α)
    (xt : M.TransitiveSet X) (κX : M.mem κ X) (uX : M.mem U X)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (src : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (old : Nm_stage_d Z ω α U G D q j Y d K) (new : Nm_stage_d Z ω β U G D p l Y' d' K')
    (seed : Nm_stage_seed_d Z ω κ α β S G q j Y d p l Y' d' k t κ₀ r a)
    (wt : Nm_term_d Z ω α G w) (wg : Nm_ground_term_d S U w) (wv : Nm_stage_value_d q j w U₀)
    {x y : M.Domain} (xy : Rd_entry_d x y k) (sub : M.MemberSubset x κ₀) : M.mem x U₀ ↔ M.mem a y := by
  let kp := ZF.modelsKP Z
  have oβ := KP.successor_isOrdinal kp oa succ
  have ab : M.MemberSubset α β := fun a ha => (succ a).mpr (Or.inl ha)
  have ⟨_,_,_,_,_,_,terms,_,_,quot,_,_,ty,my,bj,_⟩ := old
  have ⟨_,_,_,_,_,_,terms',_,_,quot',_,_,_,my',bj',_⟩ := new
  obtain ⟨b,hb,bx⟩ := bj.2 x (seed.elementary.1.1.input_mem_of_pairMember xy)
  obtain ⟨u,ub⟩ := (quot.projection.range b).mp hb
  have ux : Nm_stage_value_d q j u x := ⟨b,ub,bx⟩
  have ut := (terms u).mp (quot.projection.function.bound_l ub).1
  have ut' := nm_term_mono_l Z ut ab
  obtain ⟨A,B,n,m,e,v,aα,hn,hm,bs,be,app,bv,ei,vi,covers⟩ :=
    nm_support_successor_chart_l Z hw oa succ (fun _ : Fin 1 => u) (fun _ => ut')
  have bβ : M.MemberSubset B β := fun x hx => ((bs x).mp hx).elim
    (fun h => ab x (aα x h)) (fun eq => eq.symm ▸ succ.predecessor_mem)
  have cover f s (ts : KPair_d M u f s) i x (ix : Rd_entry_d i x s) : M.mem x A := by
    have ⟨g,v,_,tv,_,_,vf,_⟩ := ut
    have xα := (vf.bound_l ((kpair_injective_l M ts tv).2 ▸ ix)).2
    exact ((bs x).mp (covers 0 f s ts i x ix)).elim id (fun e => (KP.mem_irrefl_d kp α (e ▸ xα)).elim)
  have ⟨f,s,_,ts,_,_⟩ := ut
  have us : Nm_supported_d A u := ⟨f,s,ts,cover f s ts⟩
  have mω : M.mem m ω := by
    obtain ⟨m',hm',h⟩ := hw.1.2 n hn
    exact hm'.eq Z.1 hm ▸ h
  obtain ⟨P,hP⟩ := ZF.exists_functionSpace Z I n κ
  obtain ⟨Q,hQ⟩ := ZF.exists_functionSpace Z I m κ
  have fp z := (hP z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have fq z := (hQ z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain ⟨V,pow⟩ := nm_power_exists_l Z (n := n) (D := P) (U := U)
  obtain ⟨W,pow'⟩ := nm_power_exists_l Z (n := m) (D := Q) (U := U)
  obtain ⟨G₀,c₀,p₀,C₀,T₀,j₀,f₀,m₀,e₀,s₀,_⟩ := nm_stage_chart_l Z hw hκ wκ oa measure space funs src diag old hn be ei aα fp pow
  obtain ⟨G₁,c₁,p₁,C₁,T₁,j₁,f₁,m₁,e₁,s₁,_⟩ := nm_stage_chart_l Z hw hκ wκ oβ measure space funs src diag new mω bv vi bβ fq pow'
  obtain ⟨f,ff,rf⟩ := nm_component_rep_l Z space funs ut be fp cover
  obtain ⟨g,fg,gc,rg⟩ := nm_component_ground_rep_l Z space funs seed.critical be fp seed.ground
  obtain ⟨h,fh,hc,rh⟩ := nm_component_ground_rep_l Z space funs wt be fp wg
  obtain ⟨b,_,fb⟩ := m₀.map.projection.2.2 f ((f₀ f).mpr ff)
  obtain ⟨c,_,gc'⟩ := m₀.map.projection.2.2 g ((f₀ g).mpr fg)
  obtain ⟨e,_,he⟩ := m₀.map.projection.2.2 h ((f₀ h).mpr fh)
  have bx := (s₀ u f b x ut us fb rf).mpr ux
  have cκ := (s₀ t g c κ₀ seed.critical seed.ground.supports_l gc' rg).mpr seed.image
  have eU := (s₀ w h e U₀ wt wg.supports_l he rh).mpr wv
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn fp pow
  have sub₀ := nm_power_subset_l Z hZFC hw ultra xt src ty my f₀ m₀ e₀ gc gc' fb cκ bx sub
  obtain ⟨drop,f',fd,dl,cp,us',rf'⟩ := nm_component_expand_last_l Z space funs ut' hm be bv
    (fun z hz => (bs z).mpr (Or.inl hz)) bβ app fp fq (fn0_of_function_l kp ff) us rf
  obtain ⟨r',fr',rr',last,rr⟩ := nm_component_last_rep_l Z space funs seed.seed bv fq
    ((app.2 n α).mpr (Or.inr ⟨rfl,rfl⟩)) (fun _ _ ts _ _ ib => seed.point.support_l ts ib) seed.point.2.2
  obtain ⟨b',_,fb'⟩ := m₁.map.projection.2.2 f' ((f₁ f').mpr (fn0_function_l kp cp.1))
  obtain ⟨a',_,ra'⟩ := m₁.map.projection.2.2 r' ((f₁ r').mpr fr')
  have uy : Nm_stage_value_d p l u y := by
    obtain ⟨b,hb,ub⟩ := quot'.projection.function.2.1 u ((terms' u).mpr ut')
    obtain ⟨z,_,bz⟩ := bj'.1.1.2.2 b hb
    have uz : Nm_stage_value_d p l u z := ⟨b,ub,bz⟩
    exact seed.elementary.1.1.1.2 x z y (seed.move u x z ux uz) xy ▸ uz
  have by' := (s₁ u f' b' y ut' us' fb' rf').mpr uy
  have aa' := (s₁ r r' a' a seed.seed rr' ra' rr).mpr seed.value
  have oldrel : Rp_rel_d I X V R f h ↔ M.mem x U₀ := (m₀.relation f h b e fb he).symm.trans
    ((e₀.relation_l I Z hw m₀.code my.1 bx eU).trans (smem_member_l I my.1 my.2
      ⟨x,e₀.1.1.output_mem_of_pairMember bx⟩ ⟨U₀,e₀.1.1.output_mem_of_pairMember eU⟩))
  have newrel : Rp_rel_d I X W R r' f' ↔ M.mem a y := (m₁.relation r' f' a' b' ra' fb').symm.trans
    ((e₁.relation_l I Z hw m₁.code my'.1 aa' by').trans (smem_member_l I my'.1 my'.2
      ⟨a,e₁.1.1.output_mem_of_pairMember aa'⟩ ⟨y,e₁.1.1.output_mem_of_pairMember by'⟩))
  have value : Rp_rel_d I X V R f h ↔ ∃ B, M.mem B V ∧ ∀ s, M.mem s B → ∃ a, Rd_entry_d s a f ∧ M.mem a U := by
    refine exists_congr fun B => and_congr_right fun hB => forall_congr' fun s => imp_congr_right fun hs => ?_
    have sP := ultra.1.1 B hB s hs
    constructor
    · rintro ⟨x,hx,y,hy,sx,sy,xy⟩
      have eq := fh.1.2 s y U sy (hc s sP)
      exact ⟨x,sx,eq ▸ ((src.2 x y).mp xy).2.2⟩
    · rintro ⟨x,sx,xU⟩
      have hx := ff.output_mem_of_pairMember sx
      exact ⟨x,hx,U,uX,sx,hc s sP,(src.2 x U).mpr ⟨hx,uX,xU⟩⟩
  exact oldrel.symm.trans (value.trans ((nm_power_seed_pull_l Z hw hκ wκ measure hn hm space fp fq pow pow' (xt κ κX)
    src.2 fd dl (fn0_of_function_l kp ff) (fn0_of_function_l kp fr') cp last sub₀).symm.trans newrel))

/-- 老阶段里的测度是原正规测度的像，也是由同一后继映射和末种子派生的测度。 -/
theorem nm_stage_seed_filter_l (hZFC : M.Models ZFC)
    {ω κ θ X c R S G U α β D q j Y d K p l Y' d' K' k t κ₀ r a : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oa : M.IsOrdinal α) (succ : M.SuccessorOf β α)
    (reg : M.IsRegularCardinal I θ) (rank : V_d I θ X) (κX : M.mem κ X) (uX : M.mem U X)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (src : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (old : Nm_stage_d Z ω α U G D q j Y d K) (new : Nm_stage_d Z ω β U G D p l Y' d' K')
    (seed : Nm_stage_seed_d Z ω κ α β S G q j Y d p l Y' d' k t κ₀ r a) :
    ∃ (J : M.Domain) (m : Smem_d I d Y K)
      (κ₁ U₁ : (smdl_structure_l I (R := K) m.1.2.1).Domain) (κ' : M.Domain),
      Smap_d I ω c d X Y J ∧ Sc_theory_d I ω Y K ∧ κ₁.val = κ₀ ∧
      Rd_entry_d κ κ₀ J ∧ Rd_entry_d U U₁.val J ∧ Nm_measure_d κ₁ U₁ ∧
      FilterZF.Base_d κ₀ U₁.val ∧ Ed_filter_d I k a κ₀ U₁.val ∧ Rd_entry_d κ₀ κ' k ∧ M.mem a κ' ∧
      ∀ x t y, M.mem x X → Nm_term_d Z ω α G t → Nm_ground_term_d S x t →
        (Rd_entry_d x y J ↔ Nm_stage_value_d q j t y) := by
  have xt := v_transitive_l I rank
  obtain ⟨J,Jm,read⟩ := nm_stage_ground_l Z hZFC hw hκ wκ oa measure space funs src diag old
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,ty,my,_,_⟩ := old
  have kk := (read κ t κ₀ κX seed.critical seed.ground).mpr seed.image
  obtain ⟨U₀,hU₀,uu⟩ := Jm.1.1.2.2 U uX
  obtain ⟨w,wt,wg⟩ := nm_ground_term_l Z (ℓ := α) hw funs uX
  have wv := (read U w U₀ uX wt wg).mp uu
  let H := smdl_structure_l I (R := R) src.1.2.1
  let κX' : H.Domain := ⟨κ,κX⟩
  let uX' : H.Domain := ⟨U,uX⟩
  let κY : (smdl_structure_l I (R := K) my.1.2.1).Domain := ⟨κ₀,Jm.1.1.output_mem_of_pairMember kk⟩
  let uY : (smdl_structure_l I (R := K) my.1.2.1).Domain := ⟨U₀,hU₀⟩
  let N : Nonempty {x // M.mem x X} := ⟨⟨κ,κX⟩⟩
  let ρ : Env (rt_model_l X N) 2 := ⟨Fin.cases uX' (fun _ => κX'),fun _ => κX'⟩
  let φ : Formula 1 2 := nm_measure_m (.bound 1) .newest
  have read₀ : Formula.satisfies ρ φ := (nm_measure_sat_l (rt_model_ext_l Z.1 xt N) ρ _ _).mpr
    (nm_measure_transitive_l Z.1 xt κX uX (fun _ => v_subset_mem_l I rank κX) measure)
  have inside : Nm_measure_d κX' uX' :=
    (nm_measure_sat_l (smem_ext_l I src.1 src.2 xt Z.1) ⟨ρ.bound,ρ.free⟩ _ _).mp
      ((smem_formula_l I src N φ ρ).mp read₀)
  have native : Nm_measure_d κY uY :=
    (nm_measure_map_l Z hw xt ty src my Jm (k := κX') (u := uX') (k' := κY) (u' := uY) kk uu).mp inside
  have base := nm_base_trans_l Z ty my native
  have trace : Ed_filter_d I k a κ₀ U₀ := by
    intro x
    constructor
    · intro hx
      have sub := base.bounds x hx
      obtain ⟨y,_,xy⟩ := seed.elementary.1.1.2.2 x (ty U₀ hU₀ x hx)
      exact ⟨sub,y,xy,(nm_stage_seed_read_l Z hZFC hw hκ wκ oa succ xt κX uX measure space funs src diag old new
        seed wt wg wv xy sub).mp hx⟩
    · rintro ⟨sub,y,xy,ay⟩
      exact (nm_stage_seed_read_l Z hZFC hw hκ wκ oa succ xt κX uX measure space funs src diag old new
        seed wt wg wv xy sub).mpr ay
  obtain ⟨_,κ',kκ,ak⟩ := (trace κ₀).mp base.top
  exact ⟨J,my,κY,uY,κ',Jm,Sc_theory_d.map_l I Z hw (sc_v_theory_l hZFC reg.isLimitOrdinal rank ω R src) src.1 my.1 Jm,
    rfl,kk,uu,native,base,trace,kκ,ak,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
