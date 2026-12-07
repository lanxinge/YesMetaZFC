import YesMetaZFC.SetTheory.Cumulative
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

/-! # 具有指定正则共尾度的任意高强极限基数 -/
namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sl_step_d / sl_step_m[𝒞] (P f d) in M using I :=
  ⟪∃ U D, V_step_d(f,U) ∧ (∀ x, x ∈ D ↔ x ∈ P ∨ x ∈ U) ∧ Hartogs_d(d,D)⟫

/-- 从任意序数之上开始，用各阶段幂集的 Hartogs 界作严格递增序列。
    这给出任意指定正则共尾度的强极限基数，不需要更高的不可达基数。 -/
theorem strong_limit_cover_l (CM : M.Models ZFC) {a σ : M.Domain}
    (ord : M.IsOrdinal a) (reg : M.IsRegularCardinal I σ) :
    ∃ θ, M.mem a θ ∧ M.IsStrongLimitCardinal I θ ∧ M.IsCofinality I σ θ := by
  let Z := models_zf_l CM
  let kp := ZF.modelsKP Z
  have irrefl {b : M.Domain} (ob : M.IsOrdinal b) (h : M.mem b b) : False :=
    ob.wellOrder.linear.irrefl b h h
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z a
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  let φ : BinarySchema 1 := { code := closedₛ sl_step_m 𝒞 (.bound 2) (.bound 1) .newest }
  have sat f d : φ.denote ρ f d ↔ Sl_step_d I P f d := readₛ sl_step_sat_l I Z.1 ((ρ.push f).push d) ..
  have total : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    rintro f ⟨i,ff⟩
    obtain_dep ⟨U,u⟩ := ZF.v_step_exists_l I Z ff.2.1 ff.2.2
    obtain_dep ⟨D,hD⟩ := KP.exists_unionOfTwo kp P U
    obtain_dep ⟨d,hd⟩ := ZF.exists_hartogsNumber Z I D
    refine ⟨d,(sat f d).mpr ⟨U,D,u,hD,hd⟩,?_⟩
    intro e he
    obtain_dep ⟨U',D',u',hD',h⟩ := (sat f e).mp he
    have eqU := v_step_unique_l I Z.1 u' u
    subst U'
    have eqD := Z.1.eq_of_same_members D' D fun x => (hD' x).trans (hD x).symm
    subst D'
    exact Z.1.eq_of_same_members e d fun x =>
      ⟨fun hx => (hd.2 x (h.1.mem hx)).mpr ((h.2 x (h.1.mem hx)).mp hx),
        fun hx => (h.2 x (hd.1.mem hx)).mpr ((hd.2 x (hd.1.mem hx)).mp hx)⟩
  obtain_dep ⟨f,hf⟩ := ZF.recursiveSequence_exists Z I ρ φ total reg.isCardinal.1
  have at_stage {i d} (hi : M.mem i σ) (id : M.PairMember I i d f) := hf.2 i hi d id
  have value_card {i d} (hi : M.mem i σ) (id : M.PairMember I i d f) : M.IsCardinal I d := by
    obtain_dep ⟨g,_,h⟩ := hf.recursionValue_of_pairMember hi id
    obtain_dep ⟨_,_,_,_,hd⟩ := (sat g d).mp h
    exact (show M.IsHartogsNumber I d _ from hd).isCardinal Z I
  have vals : M.IsOrdinalValuedSequence I f σ := ⟨hf.1,fun _ hi _ id => (value_card hi id).1⟩
  have growth {i j b d P₀} (ji : M.mem j σ) (ij : M.mem i j) (ib : M.PairMember I i b f)
      (jd : M.PairMember I j d f) (p : M.IsPowerSetOf P₀ b) :
      ∀ ν, M.IsOrdinal ν → M.CardinalLessOrEqual I ν P₀ → M.mem ν d := by
    obtain_dep ⟨g,rest,step⟩ := at_stage ji jd
    obtain_dep ⟨U,D,u,hD,hd⟩ := (sat g d).mp step
    obtain_dep ⟨l,ll⟩ := ZF.exists_inclusionInjection Z I (source := P₀) (target := D) fun x hx =>
      (hD x).mpr (.inr ((u x).mpr ⟨i,b,(rest.2 i b).mpr ⟨ij,ib⟩,(p x).mp hx⟩))
    intro ν oν hν
    obtain_dep ⟨k,kk⟩ := hν
    exact (hd.2 ν oν).mpr (ZF.exists_compositionInjection Z I kk ll)
  have inc : M.IsIncreasingOrdinalSequence I f σ := by
    refine ⟨vals,?_⟩
    intro i hi j hj ij b d ib jd
    obtain ⟨P₀,p⟩ := ZF.exists_powerSet Z b
    obtain_dep ⟨l,ll⟩ := ZF.exists_singletonInjectionToPowerSet Z I p
    exact growth hj ij ib jd p b (vals.2 i hi b ib) ⟨l,ll⟩
  obtain_dep ⟨R,r⟩ := ZF.exists_range_of_setFunction Z I hf.1.2.1 hf.1.2.2
  obtain ⟨θ,un⟩ := KP.exists_union kp R
  have cθ := Structure.IsUnionOf.isCardinal_of_members Z I un fun d dr => by
    obtain_dep ⟨i,id⟩ := (r d).mp dr
    exact value_card ((hf.1.2.2 i).mpr ⟨d,id⟩) id
  have within i (hi : M.mem i σ) d (id : M.PairMember I i d f) : M.mem d θ := by
    obtain_dep ⟨j,hj,ij⟩ := reg.isLimitOrdinal.2.2 i hi
    obtain_dep ⟨e,je⟩ := (hf.1.2.2 j).mp hj
    exact (un d).mpr ⟨e,(r e).mpr ⟨j,je⟩,inc.2 i hi j hj ij d e id je⟩
  obtain_dep ⟨i,hi⟩ := reg.isLimitOrdinal.2.1
  obtain_dep ⟨d,id⟩ := (hf.1.2.2 i).mp hi
  obtain_dep ⟨g,_,step⟩ := at_stage hi id
  obtain_dep ⟨U,D,_,hD,hd⟩ := (sat g d).mp step
  obtain_dep ⟨l,ll⟩ := ZF.exists_singletonInjectionToPowerSet Z I pow
  obtain_dep ⟨k,kk⟩ := ZF.exists_inclusionInjection Z I (fun x hx => (hD x).mpr (.inl hx))
  have ad := (hd.2 a ord).mpr (ZF.exists_compositionInjection Z I ll kk)
  have aθ := cθ.1.transitive d (within i hi d id) a ad
  have lim : M.IsLimitOrdinal θ := ⟨cθ.1,⟨a,aθ⟩,fun x hx => by
    obtain_dep ⟨b,br,xb⟩ := (un x).mp hx
    obtain_dep ⟨j,jb⟩ := (r b).mp br
    exact ⟨b,within j ((hf.1.2.2 j).mpr ⟨b,jb⟩) b jb,xb⟩⟩
  have cofinal : M.IsCofinalOrdinalSequence I f σ θ := ⟨lim,inc,⟨cθ.1,vals,R,r,un⟩,within⟩
  refine ⟨θ,aθ,⟨cθ,?_⟩,⟨reg.isCardinal,⟨f,cofinal⟩,?_⟩⟩
  · intro a' a'θ P' p'
    obtain_dep ⟨b,br,ab⟩ := (un a').mp a'θ
    obtain_dep ⟨i,ib⟩ := (r b).mp br
    have hi := (hf.1.2.2 i).mpr ⟨b,ib⟩
    obtain_dep ⟨j,hj,ij⟩ := reg.isLimitOrdinal.2.2 i hi
    obtain_dep ⟨c,jc⟩ := (hf.1.2.2 j).mp hj
    obtain ⟨P₀,p⟩ := ZF.exists_powerSet Z b
    obtain ⟨ν,hν⟩ := cardinal_rep_l I CM P'
    obtain_dep ⟨l,ll⟩ := ZF.exists_inclusionInjection Z I ((vals.2 i hi b ib).transitive a' ab)
    obtain_dep ⟨k,kk⟩ := ZF.power_injection_l I Z p' p ll
    obtain_dep ⟨e,ee⟩ := hν.2
    have νθ := cθ.1.transitive c (within j hj c jc) ν
      (growth hj ij ib jc p ν hν.1.1 (ZF.exists_compositionInjection Z I ee.1 kk))
    obtain_dep ⟨e',ee'⟩ := ZF.exists_inverseBijection Z I ee
    obtain_dep ⟨t,tt⟩ := ZF.exists_inclusionInjection Z I (cθ.1.transitive ν νθ)
    exact ⟨ZF.exists_compositionInjection Z I ee'.1 tt,fun eq => cθ.2 ν νθ (hν.2.trans Z I eq)⟩
  · rintro τ ⟨h,hh⟩
    have ol := hh.2.1.1.1.1
    rcases reg.isCardinal.1.trichotomy Z.1 ol (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp σ τ) with eq | lt | short
    · exact .inl (Z.1.eq_of_same_members _ _ eq)
    · exact .inr lt
    · exfalso
      have mono : M.IsCofinalNondecreasingOrdinalSequence I f σ θ :=
        ⟨lim,⟨vals,fun i hi j hj ij b c ib jc => .inr (inc.2 i hi j hj ij b c ib jc)⟩,cofinal.2.2⟩
      obtain_dep ⟨k,kk,ind⟩ := mono.exists_firstIndexAboveFunction Z I
      obtain_dep ⟨l,ll,comp⟩ := ZF.exists_compositionFunction Z I hh.isSetFunctionFromTo kk
      obtain_dep ⟨S,s⟩ := ZF.exists_range_of_setFunction Z I ll.1 ll.2.1
      obtain_dep ⟨b,hb,bounds⟩ := (Structure.IsCofinality.range_bounded_of_domain_mem Z I reg short ll s).exists_bound
      obtain_dep ⟨c,bc⟩ := (hf.1.2.2 b).mp hb
      obtain_dep ⟨T,t,unt⟩ := hh.isLimit.2.2
      obtain_dep ⟨y,yt,cy⟩ := (unt c).mp (within b hb c bc)
      obtain_dep ⟨i,iy⟩ := (t y).mp yt
      obtain_dep ⟨j,hj,yj⟩ := kk.2.2 y (hh.isSetFunctionFromTo.output_mem_of_pairMember iy)
      have ij := (comp i j).mpr ⟨hh.isSetFunctionFromTo.input_mem_of_pairMember iy,y,iy,yj⟩
      obtain_dep ⟨e,je,ye⟩ := ((ind y j).mp yj).2.2.1
      have ce := (vals.2 j hj e je).transitive y ye c cy
      rcases bounds j ((s j).mpr ⟨i,ij⟩) with rfl | jb
      · have eq := hf.1.2.1.2 j c e bc je
        exact irrefl (vals.2 j hj e je) (eq ▸ ce)
      · exact irrefl (vals.2 b hb c bc) ((vals.2 b hb c bc).transitive e (inc.2 j hj b hb jb e c je bc) c ce)

end YesMetaZFC.SetTheory.ZFC
