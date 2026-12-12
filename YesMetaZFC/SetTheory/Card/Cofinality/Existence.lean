import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! # 极限序数的内部共尾度存在性 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cf_cofinal_map_d / cf_cofinal_map_m (α κ) in M using I :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f,κ,α) ∧
    ∀ a ∈ α, ∃ i y, Formula.satisfies_orderedPairMem_iff(i,y,f) ∧ a ∈ y⟫

private set_predicate Cf_record_d / cf_record_m (f i) in M using I :=
  ⟪∃ x, Formula.satisfies_orderedPairMem_iff(i,x,f) ∧
    ∀ j ∈ i, ∀ y, Formula.satisfies_orderedPairMem_iff(j,y,f) → y ∈ x⟫

private set_predicate Cf_rises_d / cf_rises_m (f a i) in M using I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(i,y,f) ∧ a ∈ y⟫

/-- 从任一共尾函数中保留首次严格升高的指标，得到严格递增共尾序列。 -/
private theorem cf_record_seq_l (Z : M.Models ZF) {α κ f}
    (lim : M.IsLimitOrdinal α) (ko : M.IsOrdinal κ) (ff : M.IsSetFunctionFromTo I f κ α)
    (un : ∀ a, M.mem a α → ∃ i y, M.PairMember I i y f ∧ M.mem a y) :
    ∃ τ g, M.MemberSubset τ κ ∧ M.IsCofinalOrdinalSequence I g τ α := by
  let kp := ZF.modelsKP Z
  let ao := lim.1
  let φ : UnarySchema 1 := {code := closedₛ (cf_record_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat i : φ.denote ρ i ↔ Cf_record_d I f i := readₛ cf_record_sat_l I ..
  obtain ⟨D,dd⟩ := ZF.separation_exists_d Z φ ρ κ
  have record i := (dd i).trans (and_congr_right fun _ => sat i)
  have cofinal a (aα : M.mem a α) : ∃ i y, M.mem i D ∧ M.PairMember I i y f ∧ M.mem a y := by
    let ψ : UnarySchema 2 := {code := closedₛ (cf_rises_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let η := ρ.push a
    have sat' i : ψ.denote η i ↔ Cf_rises_d I f a i := readₛ cf_rises_sat_l I ..
    obtain ⟨K,kk⟩ := ZF.separation_exists_d Z ψ η κ
    have rises i := (kk i).trans (and_congr_right fun _ => sat' i)
    obtain ⟨j,y,jy,ay⟩ := un a aα
    obtain ⟨i,ik,least⟩ := ko.least_eq_l Z.1 (fun i hi => ((rises i).mp hi).1)
      ⟨j,(rises j).mpr ⟨ff.input_mem_of_pairMember jy,y,jy,ay⟩⟩
    obtain ⟨iκ,x,ix,ax⟩ := (rises i).mp ik
    refine ⟨i,x,(record i).mpr ⟨iκ,x,ix,?_⟩,ix,ax⟩
    intro b bi w bw
    rcases ao.compare_eq_l Z.1 (ff.output_mem_of_pairMember bw) aα with e | wa | aw
    · exact e.symm ▸ ax
    · exact (ao.mem (ff.output_mem_of_pairMember ix)).transitive a ax w wa
    · exact ((least b ((rises b).mpr ⟨ff.input_mem_of_pairMember bw,w,bw,aw⟩)).elim
        (fun e => KP.mem_irrefl_d kp i (e ▸ bi))
        (fun ib => KP.mem_irrefl_d kp i ((ko.mem iκ).transitive b bi i ib))).elim
  have sub : M.MemberSubset D κ := fun x hx => ((record x).mp hx).1
  obtain ⟨τ,r,rank⟩ := or_subset_rank_l I Z ko sub
  obtain ⟨e,eb,swap⟩ := ZF.exists_inverseBijectionWithPairs Z I rank.2.1
  obtain ⟨h,hh⟩ := ZF.exists_restriction Z I f D
  have hf := hh.isSetFunctionFromTo ff sub
  obtain ⟨g,gf,gr⟩ := ZF.exists_compositionFunction Z I eb.1.1 hf
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have τo := rank.1
  have ord : M.IsOrdinalValuedSequence I g τ :=
    ⟨⟨τo,gf.1,gf.2.1⟩,fun _ _ _ e => ao.mem (gf.output_mem_of_pairMember e)⟩
  refine ⟨τ,g,(or_subset_rank_below_l I Z ko sub rank).2,⟨lim,⟨ord,?_⟩,
    ⟨ao,ord,R,rr,?_⟩,fun _ _ _ e => gf.output_mem_of_pairMember e⟩⟩
  · intro i it j jt ij x y ix jy
    obtain ⟨_,a,ia,ax⟩ := (gr i x).mp ix
    obtain ⟨_,b,jb,by'⟩ := (gr j y).mp jy
    have ai := (swap i a).mp ia
    have bj := (swap j b).mp jb
    obtain ⟨c,_,cb,ci⟩ := (rank.2.2 b j bj i).mp ij
    have eq := rank.2.1.1.2 a c i ai ci
    subst c
    obtain ⟨_,y',by'',gt⟩ := (record b).mp (hf.input_mem_of_pairMember by')
    have e := ff.1.2 b y y' ((hh.2 b y).mp by').2 by''
    exact e.symm ▸ gt a cb x ((hh.2 a x).mp ax).2
  · intro x
    refine ⟨fun xa => ?_,fun ⟨y,yr,xy⟩ => ao.transitive y
      (((rr y).mp yr).elim fun _ p => gf.output_mem_of_pairMember p) x xy⟩
    obtain ⟨i,y,id,iy,xy⟩ := cofinal x xa
    obtain ⟨j,jt,ji⟩ := eb.2 i id
    exact ⟨y,(rr y).mpr ⟨j,(gr j y).mpr ⟨jt,i,ji,(hh.2 i y).mpr ⟨id,iy⟩⟩⟩,xy⟩

/-- 每个极限序数的共尾度由模型内最短的共尾函数给出。 -/
theorem cofinality_exists_l (Z : M.Models ZF) {α} (lim : M.IsLimitOrdinal α) :
    ∃ κ, M.IsCofinality I κ α := by
  let kp := ZF.modelsKP Z
  let ao := lim.1
  obtain ⟨b,bs⟩ := KP.exists_successor kp α
  let bo := KP.successor_isOrdinal kp ao bs
  let φ : UnarySchema 1 := {code := closedₛ (cf_cofinal_map_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => α,fun _ => α⟩
  have sat κ : φ.denote ρ κ ↔ Cf_cofinal_map_d I α κ := readₛ cf_cofinal_map_sat_l I Z.1 ..
  obtain ⟨D,dd⟩ := ZF.separation_exists_d Z φ ρ b
  have good κ := (dd κ).trans (and_congr_right fun _ => sat κ)
  have map τ f (cf : M.IsCofinalOrdinalSequence I f τ α) : Cf_cofinal_map_d I α τ := by
    obtain ⟨R,rr,ru⟩ := cf.isLimit.2.2
    exact ⟨f,cf.isSetFunctionFromTo,fun a ha => ((ru a).mp ha).elim fun y ⟨yr,ay⟩ =>
      ((rr y).mp yr).imp fun i iy => ⟨y,iy,ay⟩⟩
  obtain ⟨F,cf⟩ := lim.hasCofinalOrdinalSequence_self Z I
  obtain ⟨κ,kD,least⟩ := bo.least_eq_l Z.1 (fun κ hk => ((good κ).mp hk).1)
    ⟨α,(good α).mpr ⟨bs.predecessor_mem,map α F cf⟩⟩
  obtain ⟨kb,f,fi,co⟩ := (good κ).mp kD
  have ko := bo.mem kb
  have smaller {μ} (mk : M.mem μ κ) (gc : Cf_cofinal_map_d I α μ) : False :=
    (least μ ((good μ).mpr ⟨bo.transitive κ kb μ mk,gc⟩)).elim
      (fun e => KP.mem_irrefl_d kp κ (e ▸ mk))
      (fun km => KP.mem_irrefl_d kp κ (ko.transitive μ mk κ km))
  have kc : M.IsCardinal I κ := ⟨ko,fun μ mk ⟨e,eb⟩ => by
    obtain ⟨g,gf,gr⟩ := ZF.exists_compositionFunction Z I eb.1.1 fi
    apply smaller mk
    refine ⟨g,gf,fun a ha => ?_⟩
    obtain ⟨i,y,iy,ay⟩ := co a ha
    obtain ⟨j,jm,ji⟩ := eb.2 i (fi.input_mem_of_pairMember iy)
    exact ⟨j,y,(gr j y).mpr ⟨jm,i,ji,iy⟩,ay⟩⟩
  obtain ⟨τ,g,tk,cg⟩ := cf_record_seq_l I Z lim ko fi co
  have eq : τ = κ := by
    rcases KP.ordinal_trichotomy_l kp cg.isIncreasing.1.1.1 ko with e | lt | gt
    · exact e
    · exact (smaller lt (map τ g cg)).elim
    · exact (KP.mem_irrefl_d kp κ (tk κ gt)).elim
  refine ⟨κ,kc,⟨g,eq ▸ cg⟩,?_⟩
  rintro μ ⟨F,cf⟩
  rcases KP.ordinal_trichotomy_l kp ko cf.isIncreasing.1.1.1 with e | lt | gt
  · exact Or.inl e
  · exact Or.inr lt
  · exact (smaller gt (map μ F cf)).elim

end YesMetaZFC.SetTheory.ZF
