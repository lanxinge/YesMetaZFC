import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.ClubOmegaTail
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # Shelah 引理 4.4 所用的连续共尾列 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 在极限序数处，小共尾性与共尾度严格小于指定基数一致。 -/
theorem oc_short_limit_cf_l (Z : M.Models ZFC) {κ α η}
    (ko : M.IsOrdinal κ) (cf : M.IsCofinality I η α) :
    Oc_short_ordinal_d I κ α ↔ M.mem η κ := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  let lim := fc.isLimitOrdinal
  have range_size {B g δ} (fo : M.IsSetFunctionFromTo I g δ α) (br : M.IsRangeOf I B g)
      (ord : M.IsOrdinal δ) : M.CardinalLessOrEqual I B δ := by
    have fb : M.IsSetFunctionFromTo I g δ B := ⟨fo.1,fo.2.1,fun i hi =>
      (fo.2.2 i hi).imp fun b h => ⟨(br b).mpr ⟨i,h.2⟩,h.2⟩⟩
    exact ZF.ordinal_image_bound_l I h ord (ZF.exists_inclusionInjection h I (fun _ => id)) fb
      (fun b hb => ((br b).mp hb).imp fun i ib => ⟨fo.input_mem_of_pairMember ib,ib⟩)
  refine ⟨?_,?_⟩
  · rintro (empty | ⟨b,s⟩ | ⟨U,ua,un,a,ak,count⟩)
    · exact (lim.2.1.elim empty).elim
    · exact (Oc_acc_d.not_successor_l kp lim.1 s
        ⟨lim.2.1.imp fun _ h => ⟨h,h⟩,fun x hx => (lim.2.2 x hx).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩).elim
    · obtain ⟨δ,dc,g,gb⟩ := ZFC.cardinal_rep_l I Z U
      obtain ⟨j,ji⟩ := count
      obtain ⟨k,ki⟩ := ZF.exists_compositionInjection h I gb.1 ji
      have d_a : δ = a ∨ M.mem δ a :=
        (KP.ordinal_trichotomy_l kp dc.1 (ko.mem ak)).elim Or.inl (fun hb =>
          Or.inr (hb.resolve_right (fun ad => ZF.cardinal_not_le_member_l I h dc ad ⟨k,ki⟩)))
      have dk : M.mem δ κ := d_a.elim (fun eq => eq.symm ▸ ak) (ko.transitive a ak δ)
      have ga : M.IsSetFunctionFromTo I g δ α :=
        ⟨gb.1.1.1,gb.1.1.2.1,fun i hi => (gb.1.1.2.2 i hi).imp fun x h => ⟨ua x h.1,h.2⟩⟩
      have rr : M.IsRangeOf I U g := fun x => ⟨fun xu => (gb.2 x xu).imp fun _ h => h.2,
        fun ⟨_,g⟩ => gb.1.1.output_mem_of_pairMember g⟩
      have co : M.IsCofinalSubset U α := ⟨lim,ua,fun x => ⟨un x,fun ⟨y,yu,xy⟩ => lim.1.transitive y (ua y yu) x xy⟩⟩
      exact (cf.eq_or_mem_of_cofinalFunctionRange h I dc ga rr co).elim (fun eq => eq.symm ▸ dk)
        (ko.transitive δ dk η)
  · intro hη
    obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I fc.isSetFunctionFromTo.1 fc.isSetFunctionFromTo.2.1
    have co := fc.range_isCofinalSubset h.1 rr
    exact Or.inr (Or.inr ⟨R,co.2.1,(fun x hx => (co.2.2 x).mp hx),η,hη,
      range_size fc.isSetFunctionFromTo rr cf.isCardinal.1⟩)

private set_predicate Oc_has_omega_cf_d / oc_has_omega_cf_m (ω W x) in M using I :=
  ⟪x ∈ W ∧ Formula.satisfies_isCofinality_iff(ω,x)⟫

/-- 取非极限项共尾度为 ω 的正规列。极限项的值也在 T 内。 -/
theorem oc_shelah_ladder_l (Z : M.Models ZFC) {ω κ ν α η T W}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ko : M.IsOrdinal κ) (no : M.IsOrdinal ν) (αν : M.mem α ν)
    (cf : M.IsCofinality I η α) (hk : M.MemberSubset η κ) (Tt : Oc_small_ordinals_d I κ ν T)
    (closed : Oc_closed_d α W)
    (dense : ∀ x, M.mem x α → ∃ y, M.mem y W ∧ M.mem x y ∧ M.IsCofinality I ω y) :
    ∃ f R, M.IsCofinalOrdinalSequence I f η α ∧ M.IsContinuousOrdinalSequence I f η ∧
      M.IsRangeOf I R f ∧ Oc_club_d α R ∧ M.MemberSubset R T ∧ M.MemberSubset R W ∧
      (∀ β, M.mem β R → M.IsLimitOrdinal β) ∧
      (∀ j b, M.PairMember I j b f → ¬ M.IsLimitOrdinal j → M.IsCofinality I ω b) ∧
      ∀ j b, M.PairMember I j b f → ∀ χ, M.mem ω χ →
        (χ = η ∨ ¬ M.IsLimitOrdinal j) → ¬ Oc_shelah_exception_d I ω χ b := by
  let h := ZFC.models_zf_l Z
  let ao := no.mem αν
  let φ : UnarySchema 2 := {code := closedₛ (oc_has_omega_cf_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push W
  have sat x : φ.denote ρ x ↔ Oc_has_omega_cf_d I ω W x := readₛ oc_has_omega_cf_sat_l I h.1 ..
  obtain ⟨S,ss⟩ := ZF.separation_exists_d h φ ρ α
  have view x := (ss x).trans (and_congr_right fun _ => sat x)
  obtain ⟨f,fc,norm,select⟩ := ZF.cf_normal_cofinal_l I h cf (fun x hx => ((view x).mp hx).1)
    (fun x xa => (dense x xa).imp fun y hy => ⟨(view y).mpr ⟨closed.1 y hy.1,hy.1,hy.2.2⟩,hy.2.1⟩)
  let ff := fc.isSetFunctionFromTo
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I ff.1 ff.2.1
  have cb := oc_normal_range_club_l I h fc norm rr
  refine ⟨f,R,fc,norm,rr,cb,?_,oc_normal_range_subset_l I h fc norm rr closed
    (fun i x ix non => ((view x).mp (select i x ix non)).2.1),?_,
    (fun i x ix non => ((view x).mp (select i x ix non)).2.2),?_⟩
  · intro b br
    obtain ⟨j,jb⟩ := (rr b).mp br
    have bα := ff.output_mem_of_pairMember jb
    refine (Tt b).mpr ⟨no.transitive α αν b bα,?_⟩
    classical
    by_cases jl : M.IsLimitOrdinal j
    · obtain ⟨g,V,res,vr,pc⟩ := ZF.cf_normal_prefix_l I fc norm jl jb
      obtain ⟨δ,dc⟩ := ZF.cofinality_exists_l I h pc.isLimitOrdinal
      have jk := hk j (ff.input_mem_of_pairMember jb)
      exact (oc_short_limit_cf_l I Z ko dc).mpr ((dc.minimal ⟨g,pc⟩).elim
        (fun e => e.symm ▸ jk) (ko.transitive j jk δ))
    · exact (oc_short_limit_cf_l I Z ko ((view b).mp (select j b jb jl)).2.2).mpr wk
  · intro b br
    obtain ⟨j,jb⟩ := (rr b).mp br
    classical
    by_cases jl : M.IsLimitOrdinal j
    · obtain ⟨_,_,_,_,pc⟩ := ZF.cf_normal_prefix_l I fc norm jl jb
      exact pc.isLimitOrdinal
    · obtain ⟨f,fc⟩ := ((view b).mp (select j b jb jl)).2.2.hasCofinalSequence
      exact fc.isLimitOrdinal
  · intro j b jb χ wχ case' hyp
    obtain ⟨p,bf,cf'⟩ := hyp
    classical
    by_cases jl : M.IsLimitOrdinal j
    · obtain ⟨g,V,res,vr,pc⟩ := ZF.cf_normal_prefix_l I fc norm jl jb
      have e := case'.resolve_right (fun n => n jl)
      have cb := (oc_shelah_exception_limit_l I h hw pc.isLimitOrdinal).mp ⟨p,bf,cf'⟩
      have jη := ff.input_mem_of_pairMember jb
      have ηo := cf.isCardinal.1
      exact ((cb.minimal ⟨g,pc⟩).elim
        (fun q => KP.mem_irrefl_d (ZF.modelsKP h) η ((e.symm.trans q).symm ▸ jη))
        (fun q => KP.mem_irrefl_d (ZF.modelsKP h) η (ηo.transitive j jη η (e ▸ q))))
    · have wc := ((view b).mp (select j b jb jl)).2.2
      obtain ⟨fw,fwb⟩ := wc.hasCofinalSequence
      have cb := (oc_shelah_exception_limit_l I h hw fwb.isLimitOrdinal).mp ⟨p,bf,cf'⟩
      have eq := wc.eq cb
      exact KP.mem_irrefl_d (ZF.modelsKP h) χ (eq ▸ wχ)

end YesMetaZFC.SetTheory.Ideal
