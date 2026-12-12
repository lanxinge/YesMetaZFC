import YesMetaZFC.SetTheory.Ideal.ClubSquareGood
import YesMetaZFC.SetTheory.Ideal.ClubSquareLadder
import YesMetaZFC.SetTheory.Ideal.ClubFiltration

/-! # Shelah 引理 4.4 的小族对齐 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_shelah_ready_d / oc_shelah_ready_m (ω κ ν T G β E) in M using I :=
  ⟪Oc_club_d(κ,E) ∧
    ∀ i ∈ E, ∀ χ, ω ∈ χ → Formula.satisfies_isCofinality_iff(χ,i) → ∀ H,
      Oc_shelah_candidate_d(ω,χ,ν,T,G,i,H) →
      ∀ B, Formula.satisfies_orderedPairMem_iff(β,B,H) → Oc_shelah_good_d(H,β,B) ∧
        ∀ S D, Formula.satisfies_orderedPairMem_iff(β,S,G) → Formula.satisfies_orderedPairMem_iff(i,D,S) →
          Oc_shelah_direct_d(β,T,D,B)⟫

set_predicate Oc_shelah_align_d / oc_shelah_align_m (G α β i) in M using I :=
  ⟪∀ S F D E, Formula.satisfies_orderedPairMem_iff(α,S,G) → Formula.satisfies_orderedPairMem_iff(β,F,G) →
    Formula.satisfies_orderedPairMem_iff(i,D,S) → Formula.satisfies_orderedPairMem_iff(i,E,F) →
      β ∈ D ∧ ∀ x, x ∈ E ↔ x ∈ D ∧ x ∈ β⟫

private set_predicate Oc_shelah_align_row_d / oc_shelah_align_row_m (ω κ ν T G α f j E) in M using I :=
  ⟪∃ β, Formula.satisfies_orderedPairMem_iff(j,β,f) ∧
    Oc_shelah_ready_d(ω,κ,ν,T,G,β,E) ∧ ∀ i ∈ E, Oc_shelah_align_d(G,α,β,i)⟫

/-- 对一个已完成的初段，同时保留其证书、过滤一致性和该初段的端点。 -/
theorem oc_shelah_align_one_l (Z : M.Models ZFC) {ω κ ν T G α β R z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (no : M.IsOrdinal ν) (αν : M.mem α ν) (βα : M.mem β α)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (ready : ∃ E, Oc_shelah_ready_d I ω κ ν T G β E) :
    ∃ E, Oc_shelah_ready_d I ω κ ν T G β E ∧ ∀ i, M.mem i E → Oc_shelah_align_d I G α β i := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ao := no.mem αν
  obtain ⟨U,_,aU⟩ := gf.2.2 α αν
  obtain ⟨V,_,bV⟩ := gf.2.2 β (no.transitive α αν β βα)
  have u := (gd α U aU).1
  have v := (gd β V bV).1
  obtain ⟨E,good⟩ := ready
  obtain ⟨C,club,agree⟩ := oc_filtration_agree_l I h hw wk reg (ao.transitive β βα) u v
  obtain ⟨i,A,iA,hA⟩ := u.2.2.2.2.2 β βα
  have ik := (u.2.1 i).mpr ⟨A,iA⟩
  obtain ⟨K,Kc,kr⟩ := oc_tail_club_l kp reg.isLimitOrdinal ik
  obtain ⟨Q,Qc,qr⟩ := oc_inter_club_l I h hw wk reg club Kc
  obtain ⟨P,Pc,pr⟩ := oc_inter_club_l I h hw wk reg good.1 Qc
  refine ⟨P,⟨Pc,fun i ip => good.2 i ((pr i).mp ip).1⟩,?_⟩
  intro l lp S F D E aS bF lD lE
  have eq := gf.1.2 α U S aU aS
  subst S
  have eq := gf.1.2 β V F bV bF
  subst F
  obtain ⟨lc,lk⟩ := (qr l).mp ((pr l).mp lp).2
  exact ⟨u.2.2.2.1 i l A D ((kr l).mp lk).2 iA lD β hA,agree l D E lc lD lE⟩

/-- 对长度小于 λ 的初段列，同时保留归纳所得的闭集并对齐过滤。 -/
theorem oc_shelah_alignment_l (Z : M.Models ZFC) {ω κ ν η T G α R z f}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (no : M.IsOrdinal ν) (αν : M.mem α ν) (hk : M.mem η κ)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (ff : M.IsSetFunctionFromTo I f η α)
    (ready : ∀ j β, M.PairMember I j β f → ∃ E, Oc_shelah_ready_d I ω κ ν T G β E) :
    ∃ C, Oc_club_d κ C ∧ ∀ i j β, M.mem i C → M.PairMember I j β f →
      Oc_shelah_align_d I G α β i ∧
      ∀ χ, M.mem ω χ → M.IsCofinality I χ i → ∀ H, Oc_shelah_candidate_d I ω χ ν T G i H →
        ∀ B, M.PairMember I β B H → Oc_shelah_good_d I H β B ∧
          ∀ S D, M.PairMember I β S G → M.PairMember I i D S → Oc_shelah_direct_d (M := M) β T D B := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let J := kp_pair_l kp
  let φ : BinarySchema 7 := {code := closedₛ (oc_shelah_align_row_m (𝒞 := 𝒞)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push ν |>.push T |>.push G |>.push α |>.push f
  have sat j E : φ.denote ρ j E ↔ Oc_shelah_align_row_d I ω κ ν T G α f j E := readₛ oc_shelah_align_row_sat_l I h.1 ..
  obtain ⟨P,F,Ff,Fr⟩ := ZFC.collect_choice_l J Z φ ρ η (by
    intro j jj
    obtain ⟨β,βα,jβ⟩ := ff.2.2 j jj
    obtain ⟨E,good,align⟩ := oc_shelah_align_one_l I Z hw wk reg no αν βα gf gd (ready j β jβ)
    exact ⟨E,(sat j E).mpr ⟨β,jβ,good,align⟩⟩)
  have f₀ := fn0_of_function_l kp Ff
  have fr j E (je : Rd_entry_d j E F) := (sat j E).mp (Fr j E je)
  obtain ⟨C,club,view⟩ := oc_small_inter_club_l I h hw wk reg hk f₀ (fun j E je =>
    ((fr j E je).elim fun β h => h.2.1.1))
  refine ⟨C,club,fun i j β ic jβ => ?_⟩
  obtain ⟨E,_,jE⟩ := Ff.2.2 j (ff.input_mem_of_pairMember jβ)
  obtain ⟨β',jβ',er,align⟩ := fr j E jE
  have eq := ff.1.2 j β β' jβ jβ'
  subst β'
  have ie := ((view i).mp ic).2 j E jE
  exact ⟨align i ie,er.2 i ie⟩

/-- 对 λ 长的初段列取对角交，每一层同所有较早初段对齐。 -/
theorem oc_shelah_diagonal_l (Z : M.Models ZFC) {ω κ ν T G α R z f}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (no : M.IsOrdinal ν) (αν : M.mem α ν)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F)
    (ff : M.IsSetFunctionFromTo I f κ α)
    (ready : ∀ j β, M.PairMember I j β f → ∃ E, Oc_shelah_ready_d I ω κ ν T G β E) :
    ∃ C, Oc_club_d κ C ∧ ∀ i j β, M.mem i C → M.mem j i → M.PairMember I j β f →
      Oc_shelah_align_d I G α β i ∧
      ∀ χ, M.mem ω χ → M.IsCofinality I χ i → ∀ H, Oc_shelah_candidate_d I ω χ ν T G i H →
        ∀ B, M.PairMember I β B H → Oc_shelah_good_d I H β B ∧
          ∀ S D, M.PairMember I β S G → M.PairMember I i D S → Oc_shelah_direct_d (M := M) β T D B := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let J := kp_pair_l kp
  let φ : BinarySchema 7 := {code := closedₛ (oc_shelah_align_row_m (𝒞 := 𝒞)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push ν |>.push T |>.push G |>.push α |>.push f
  have sat j E : φ.denote ρ j E ↔ Oc_shelah_align_row_d I ω κ ν T G α f j E := readₛ oc_shelah_align_row_sat_l I h.1 ..
  obtain ⟨P,F,Ff,Fr⟩ := ZFC.collect_choice_l J Z φ ρ κ (by
    intro j jj
    obtain ⟨β,βα,jβ⟩ := ff.2.2 j jj
    obtain ⟨E,good,align⟩ := oc_shelah_align_one_l I Z hw wk reg no αν βα gf gd (ready j β jβ)
    exact ⟨E,(sat j E).mpr ⟨β,jβ,good,align⟩⟩)
  have f₀ := fn0_of_function_l kp Ff
  have fr j E (je : Rd_entry_d j E F) := (sat j E).mp (Fr j E je)
  obtain ⟨C,club,view⟩ := oc_diagonal_club_l I h hw wk reg f₀ (fun j E je =>
    ((fr j E je).elim fun β h => h.2.1.1))
  refine ⟨C,club,fun i j β ic ji jβ => ?_⟩
  obtain ⟨E,_,jE⟩ := Ff.2.2 j (ff.input_mem_of_pairMember jβ)
  obtain ⟨β',jβ',er,align⟩ := fr j E jE
  have eq := ff.1.2 j β β' jβ jβ'
  subst β'
  have ie := ((view i).mp ic).2 j E ji jE
  exact ⟨align i ie,er.2 i ie⟩


private set_predicate Oc_shelah_bounds_d / oc_shelah_bounds_m (b S f j k) in M using I :=
  ⟪∃ A y, Formula.satisfies_orderedPairMem_iff(j,A,S) ∧ Formula.satisfies_orderedPairMem_iff(k,y,f) ∧
    ∀ x ∈ A, x ∈ b → x ∈ y⟫

/-- 在闭点 i，截到 b 的过滤列已落在正规列的第 i 个值以下。 -/
theorem oc_shelah_diagonal_bound_l (Z : M.Models ZF) {ω κ α b S f}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (sf : Oc_filtration_d I κ α S) (cf : M.IsCofinality I κ b)
    (fc : M.IsCofinalOrdinalSequence I f κ b) :
    ∃ E, Oc_club_d κ E ∧ ∀ i A y, M.mem i E → M.PairMember I i A S → M.PairMember I i y f →
      M.IsLimitOrdinal i ∧ ∀ x, M.mem x A → M.mem x b → M.mem x y := by
  let kp := ZF.modelsKP Z
  let ko := reg.isCardinal.1
  let bo := fc.isLimitOrdinal.1
  let ff := fc.isSetFunctionFromTo
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  let φ : BinarySchema 3 := {code := closedₛ (oc_shelah_bounds_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => b,fun _ => b⟩ : Env M 1).push S |>.push f
  have sat j k : φ.denote ρ j k ↔ Oc_shelah_bounds_d I b S f j k := readₛ oc_shelah_bounds_sat_l I ..
  obtain ⟨J,jf,jr⟩ := zf_least_in_ordinal_l Z φ ρ ko (by
    intro j jk
    obtain ⟨A,jA⟩ := (sf.2.1 j).mp jk
    obtain ⟨_,a,ak,asize⟩ := sf.2.2.1 j A jA
    obtain ⟨V,vv⟩ := KP.intersection_exists_d kp A b
    obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((vv x).mp hx).1)
    obtain ⟨g,gi⟩ := asize
    obtain ⟨η,e,ηκ,ηc,eb⟩ := ZF.small_enumeration_l I Z reg.isCardinal ak (ZF.exists_compositionInjection Z I hi gi)
    have eb' : M.IsSetFunctionFromTo I e η b :=
      ⟨eb.1.1.1,eb.1.1.2.1,fun i hi => (eb.1.1.2.2 i hi).imp fun x hx => ⟨((vv x).mp hx.1).2,hx.2⟩⟩
    have vr : M.IsRangeOf I V e := fun x => ⟨fun h => (eb.2 x h).imp fun _ h => h.2,
      fun ⟨_,ex⟩ => eb.1.1.output_mem_of_pairMember ex⟩
    obtain ⟨d,db,cover⟩ := (cf.range_bounded_of_domain_mem Z I ηκ eb' vr).exists_bound
    obtain ⟨y,yr,dy⟩ := ((fc.range_isCofinalSubset Z.1 rr).2.2 d).mp db
    obtain ⟨k,ky⟩ := (rr y).mp yr
    exact ⟨k,ff.input_mem_of_pairMember ky,(sat j k).mpr ⟨A,y,jA,ky,fun x xa xb =>
      (cover x ((vv x).mpr ⟨xa,xb⟩)).elim (fun e => e.symm ▸ dy) ((bo.mem (ff.output_mem_of_pairMember ky)).transitive d dy x)⟩⟩)
  obtain ⟨C,club,view⟩ := oc_fn_club_l I Z hw wk reg jf
  refine ⟨C,club,fun i A y ic ia iy => ?_⟩
  obtain ⟨ik,lim,closed⟩ := (view i).mp ic
  refine ⟨lim,fun x xa xb => ?_⟩
  obtain ⟨j,ji,D,jD,xD⟩ := (sf.2.2.2.2.1 i A lim ia x).mp xa
  have jk := ko.transitive i ik j ji
  obtain ⟨k,kk,jk'⟩ := jf.2.1 j jk
  obtain ⟨D',v,jD',kv,bnd⟩ := (sat j k).mp (jr j k jk').2.2
  have e := sf.1.2 j D D' jD jD'
  subst D'
  have vy := fc.isIncreasing.2 k kk i ik (closed j k ji jk') v y kv iy
  exact (bo.mem (ff.output_mem_of_pairMember iy)).transitive v vy x (bnd x xD xb)

end YesMetaZFC.SetTheory.Ideal
