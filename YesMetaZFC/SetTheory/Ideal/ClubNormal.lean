import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.SetTheory.Card.Cofinality.Normal
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength
import YesMetaZFC.SetTheory.InnerModel.Order.HistoryLocal

/-! # 连续共尾列的值域及指定共尾度的闭集点 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Oc_cofinal_above_d / oc_cofinal_above_m (f b i) in M using I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(i,y,f) ∧ b ∈ y⟫

/-- 连续严格递增共尾列的值域是闭无界集。 -/
theorem oc_normal_range_club_l (Z : M.Models ZF) {κ α f R}
    (cf : M.IsCofinalOrdinalSequence I f κ α) (normal : M.IsContinuousOrdinalSequence I f κ)
    (rr : M.IsRangeOf I R f) : Oc_club_d α R := by
  classical
  let kp := ZF.modelsKP Z
  let ao := cf.isLimitOrdinal.1
  let ko := cf.isIncreasing.1.1.1
  let ff := cf.isSetFunctionFromTo
  have rc := cf.range_isCofinalSubset Z.1 rr
  refine ⟨⟨rc.2.1,?_⟩,fun b bα => (rc.2.2 b).mp bα⟩
  intro b bα acc
  apply Classical.byContradiction
  intro no
  let φ : UnarySchema 2 := {code := closedₛ (oc_cofinal_above_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push b
  have sat i : φ.denote ρ i ↔ Oc_cofinal_above_d I f b i := readₛ oc_cofinal_above_sat_l I ..
  obtain ⟨D,dd⟩ := ZF.separation_exists_d Z φ ρ κ
  have above i := (dd i).trans (and_congr_right fun _ => sat i)
  obtain ⟨y,yr,by'⟩ := (rc.2.2 b).mp bα
  obtain ⟨j,jy⟩ := (rr y).mp yr
  obtain ⟨i,id,least⟩ := ko.least_eq_l Z.1 (fun i h => ((above i).mp h).1)
    ⟨j,(above j).mpr ⟨ff.input_mem_of_pairMember jy,y,jy,by'⟩⟩
  obtain ⟨ik,x,ix,bx⟩ := (above i).mp id
  have smaller {k v} (ki : M.mem k i) (kv : M.PairMember I k v f) : M.mem v b := by
    rcases ao.compare_eq_l Z.1 (ff.output_mem_of_pairMember kv) bα with e | lt | gt
    · exact (no ((rr b).mpr ⟨k,e ▸ kv⟩)).elim
    · exact lt
    · exact ((least k ((above k).mpr ⟨ff.input_mem_of_pairMember kv,v,kv,gt⟩)).elim
        (fun e => KP.mem_irrefl_d kp i (e ▸ ki))
        (fun h => KP.mem_irrefl_d kp i ((ko.mem ik).transitive k ki i h))).elim
  have idx {k v} (kv : M.PairMember I k v f) (vb : M.mem v b) : M.mem k i := by
    have kk := ff.input_mem_of_pairMember kv
    have vx := (ao.mem (ff.output_mem_of_pairMember ix)).transitive b bx v vb
    rcases ko.compare_eq_l Z.1 kk ik with e | lt | gt
    · subst k
      exact (KP.mem_irrefl_d kp x (ff.1.2 i v x kv ix ▸ vx)).elim
    · exact lt
    · have xv := cf.isIncreasing.2 i ik k kk gt x v ix kv
      exact (KP.mem_irrefl_d kp x ((ao.mem (ff.output_mem_of_pairMember ix)).transitive v vx x xv)).elim
  rcases js_ordinal_cases_l Z.1 (ko.mem ik) with empty | ⟨k,ki,sc⟩ | lim
  · obtain ⟨v,vb,vr⟩ := acc.1
    obtain ⟨k,kv⟩ := (rr v).mp vr
    exact empty k (idx kv vb)
  · have kk := ko.transitive i ik k ki
    obtain ⟨v,_,kv⟩ := ff.2.2 k kk
    obtain ⟨w,wb,vw,wr⟩ := acc.2 v (smaller ki kv)
    obtain ⟨l,lw⟩ := (rr w).mp wr
    rcases (sc l).mp (idx lw wb) with lt | eq
    · exact KP.mem_irrefl_d kp v ((ao.mem (ff.output_mem_of_pairMember kv)).transitive w
        (cf.isIncreasing.2 l (ff.input_mem_of_pairMember lw) k kk lt w v lw kv) v vw)
    · have e := Z.1.eq_of_same_members l k eq
      subst l
      exact KP.mem_irrefl_d kp v (ff.1.2 k w v lw kv ▸ vw)
  · obtain ⟨F,R',res,rr',union⟩ := normal.2 i ik x ⟨lim,ix⟩
    obtain ⟨v,vr,bv⟩ := (union b).mp bx
    obtain ⟨j,jv⟩ := (rr' v).mp vr
    obtain ⟨ji,jv⟩ := (res.2 j v).mp jv
    exact KP.mem_irrefl_d kp b ((ao.mem bα).transitive v (smaller ji jv) b bv)


/-- 闭集包含正规列的所有非极限项，就包含它的全部值域。 -/
theorem oc_normal_range_subset_l (Z : M.Models ZF) {κ α f R S}
    (cf : M.IsCofinalOrdinalSequence I f κ α) (norm : M.IsContinuousOrdinalSequence I f κ)
    (rr : M.IsRangeOf I R f) (closed : Oc_closed_d α S)
    (select : ∀ j x, M.PairMember I j x f → ¬ M.IsLimitOrdinal j → M.mem x S) :
    M.MemberSubset R S := by
  classical
  let kp := ZF.modelsKP Z
  let ff := cf.isSetFunctionFromTo
  let ko := cf.isIncreasing.1.1.1
  let ao := cf.isLimitOrdinal.1
  intro x xr
  obtain ⟨i,ix⟩ := (rr x).mp xr
  by_cases lim : M.IsLimitOrdinal i
  · have ik := ff.input_mem_of_pairMember ix
    obtain ⟨F,V,res,vr,pc⟩ := ZF.cf_normal_prefix_l I cf norm lim ix
    have xα := ff.output_mem_of_pairMember ix
    have unb t (tx : M.mem t x) : ∃ y, M.mem y x ∧ M.mem t y ∧ M.mem y S := by
      obtain ⟨v,vV,tv⟩ := ((pc.range_isCofinalSubset Z.1 vr).2.2 t).mp tx
      obtain ⟨j,jv⟩ := (vr v).mp vV
      obtain ⟨ji,jv⟩ := (res.2 j v).mp jv
      obtain ⟨s,ss⟩ := KP.exists_successor kp j
      obtain ⟨b,bi,jb⟩ := lim.2.2 j ji
      have si := ordinal_down_l kp (KP.successor_isOrdinal kp (lim.1.mem ji) ss) lim.1
        (fun a ha => ((ss a).mp ha).elim ((lim.1.mem bi).transitive j jb a)
          (fun e => (Z.1.eq_of_same_members a j e).symm ▸ jb)) bi
      have sk := ko.transitive i ik s si
      obtain ⟨y,yα,sy⟩ := ff.2.2 s sk
      have yx := cf.isIncreasing.2 s sk i ik si y x sy ix
      have vy := cf.isIncreasing.2 j (ko.transitive i ik j ji) s sk ss.predecessor_mem v y jv sy
      have non : ¬ M.IsLimitOrdinal s := Oc_acc_d.not_successor_l kp (ko.mem sk) ss ∘
        (fun l => show Oc_acc_d s s from ⟨l.2.1.imp fun _ h => ⟨h,h⟩,
          fun j h => (l.2.2 j h).imp fun _ b => ⟨b.1,b.2,b.1⟩⟩)
      exact ⟨y,yx,(ao.mem yα).transitive v vy t tv,select s y sy non⟩
    obtain ⟨t,tx⟩ := pc.isLimitOrdinal.2.1
    exact closed.2 x xα ⟨(unb t tx).imp fun _ h => ⟨h.1,h.2.2⟩,unb⟩
  · balance [select]
/-- 正则基数 κ 以下，每个闭无界集都包含共尾度为指定较小正则基数的点。 -/
theorem oc_club_cf_member_l (Z : M.Models ZFC) {κ θ C}
    (reg : M.IsRegularCardinal I κ) (tr : M.IsRegularCardinal I θ) (tk : M.mem θ κ)
    (club : Oc_club_d κ C) : ∃ i, M.mem i C ∧ M.IsCofinality I θ i := by
  let h := ZFC.models_zf_l Z
  let ko := reg.isCardinal.1
  obtain ⟨f,cf,norm,select⟩ := ZF.cf_normal_cofinal_l I h reg club.1.1 club.2
  obtain ⟨i,ik,ti⟩ := cf.isSetFunctionFromTo.2.2 θ tk
  obtain ⟨F,R,res,rr,pc⟩ := ZF.cf_normal_prefix_l I cf norm tr.isLimitOrdinal ti
  obtain ⟨Q,qr⟩ := ZF.exists_range_of_setFunction h I cf.isSetFunctionFromTo.1 cf.isSetFunctionFromTo.2.1
  have sub := oc_normal_range_subset_l I h cf norm qr club.1 select
  exact ⟨i,sub i ((qr i).mpr ⟨θ,ti⟩),cf_regular_length_l I Z tr pc⟩

end YesMetaZFC.SetTheory.Ideal
