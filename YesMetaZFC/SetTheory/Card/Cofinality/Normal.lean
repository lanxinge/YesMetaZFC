import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 连续共尾列，可在非极限项指定稠密集合 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Cf_normal_pick_d / cf_normal_pick_m (S f F i x) in M using I :=
  ⟪x ∈ S ∧ (∃ y, Formula.satisfies_orderedPairMem_iff(i,y,f) ∧ y ∈ x) ∧
    ∀ j y, Formula.satisfies_orderedPairMem_iff(j,y,F) → y ∈ x⟫

private set_predicate Cf_normal_step_d / cf_normal_step_m (S f F x) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧
    ((Formula.satisfies_isLimitOrdinal_iff(i) ∧
      ∀ a, a ∈ x ↔ ∃ j y, Formula.satisfies_orderedPairMem_iff(j,y,F) ∧ a ∈ y) ∨
      (¬ Formula.satisfies_isLimitOrdinal_iff(i) ∧ Cf_normal_pick_d(S,f,F,i,x) ∧
        ∀ y ∈ x, ¬ Cf_normal_pick_d(S,f,F,i,y)))⟫

/-- 以给定共尾列为下界，在非极限位置取指定集合的下一点，在极限位置取并。 -/
theorem cf_normal_cofinal_l (Z : M.Models ZF) {κ α S}
    (cf : M.IsCofinality I κ α) (sub : M.MemberSubset S α)
    (un : ∀ x, M.mem x α → ∃ y, M.mem y S ∧ M.mem x y) :
    ∃ g, M.IsCofinalOrdinalSequence I g κ α ∧ M.IsContinuousOrdinalSequence I g κ ∧
      ∀ i x, M.PairMember I i x g → ¬ M.IsLimitOrdinal i → M.mem x S := by
  classical
  let kp := ZF.modelsKP Z
  let ko := cf.isCardinal.1
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  let al := fc.isLimitOrdinal
  let ao := al.1
  let ff := fc.isSetFunctionFromTo
  have kl := fc.length_isLimitOrdinal Z
  let φ : BinarySchema 2 := {code := closedₛ (cf_normal_step_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => S,fun _ => S⟩ : Env M 1).push f
  have sat F x : φ.denote ρ F x ↔ Cf_normal_step_d I S f F x := readₛ cf_normal_step_sat_l I ..
  have exists' F (below : M.IsSequenceInBelow I F κ α) :
      ∃ x, φ.denote ρ F x ∧ M.mem x α ∧ ∀ y, φ.denote ρ F y → y = x := by
    obtain ⟨_,i,ik,io,ff'⟩ := below
    obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I ff'.1 ff'.2.1
    obtain ⟨d,dα,db⟩ := (cf.range_bounded_of_domain_mem Z I ik ff' rr).exists_bound
    have data v (vR : M.mem v R) : M.mem v α :=
      ((rr v).mp vR).elim fun _ p => ff'.output_mem_of_pairMember p
    have read z (h : φ.denote ρ F z) : (M.IsLimitOrdinal i ∧
        ∀ a, M.mem a z ↔ ∃ j y, M.PairMember I j y F ∧ M.mem a y) ∨
        (¬ M.IsLimitOrdinal i ∧ Cf_normal_pick_d I S f F i z ∧
          ∀ y, M.mem y z → ¬ Cf_normal_pick_d I S f F i y) := by
      obtain ⟨j,jd,c⟩ := (sat F z).mp h
      exact (jd.eq Z.1 ff'.2.1) ▸ c
    by_cases li : M.IsLimitOrdinal i
    · obtain ⟨x,xu⟩ := KP.exists_union kp R
      have xo := Structure.IsOrdinal.of_union kp xu (fun v vR => ao.mem (data v vR))
      have xa := ordinal_down_l kp xo ao (fun a ax => by
        obtain ⟨v,vR,av⟩ := (xu a).mp ax
        exact (db v vR).elim (fun e => e ▸ av) ((ao.mem dα).transitive v · a av)) dα
      have hx a : M.mem a x ↔ ∃ j y, M.PairMember I j y F ∧ M.mem a y := (xu a).trans ⟨fun ⟨v,vR,av⟩ => ((rr v).mp vR).imp fun j jv => ⟨v,jv,av⟩,
        fun ⟨j,v,jv,av⟩ => ⟨v,(rr v).mpr ⟨j,jv⟩,av⟩⟩
      refine ⟨x,(sat F x).mpr ⟨i,ff'.2.1,Or.inl ⟨li,hx⟩⟩,xa,?_⟩
      intro y hy
      exact Z.1.eq_of_same_members y x (fun a =>
        (((read y hy).resolve_right (fun h => h.1 li)).2 a).trans (hx a).symm)
    · let ψ : UnarySchema 4 := {code := closedₛ (cf_normal_pick_m (𝒞 := 𝒞)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
      let η := ρ.push F |>.push i
      have sat' x : ψ.denote η x ↔ Cf_normal_pick_d I S f F i x := readₛ cf_normal_pick_sat_l I ..
      obtain ⟨A,aa⟩ := ZF.separation_exists_d Z ψ η α
      have a_view x := (aa x).trans (and_congr_right fun _ => sat' x)
      obtain ⟨y,yα,iy⟩ := ff.2.2 i ik
      have hi : ∃ x, M.mem x A := by
        have up {a} (ad : d = a ∨ M.mem d a) (ya : y = a ∨ M.mem y a) (aα : M.mem a α) :
            ∃ x, M.mem x A := by
          obtain ⟨x,xS,ax⟩ := un a aα
          have xo := ao.mem (sub x xS)
          have dx := ad.elim (fun e => e.symm ▸ ax) (xo.transitive a ax d)
          have yx := ya.elim (fun e => e.symm ▸ ax) (xo.transitive a ax y)
          exact ⟨x,(a_view x).mpr ⟨sub x xS,xS,⟨y,iy,yx⟩,fun j v jv =>
            (db v ((rr v).mpr ⟨j,jv⟩)).elim (fun e => e.symm ▸ dx) (xo.transitive d dx v)⟩⟩
        rcases ao.compare_eq_l Z.1 dα yα with e | dy | yd
        · exact up (Or.inl e) (Or.inl rfl) yα
        · exact up (Or.inr dy) (Or.inl rfl) yα
        · exact up (Or.inl rfl) (Or.inr yd) dα
      obtain ⟨x,xa,least⟩ := ao.least_eq_l Z.1 (fun x hx => ((a_view x).mp hx).1) hi
      have ⟨xα,xpick⟩ := (a_view x).mp xa
      have earlier y (yx : M.mem y x) (hy : Cf_normal_pick_d I S f F i y) : False :=
        (least y ((a_view y).mpr ⟨sub y hy.1,hy⟩)).elim
          (fun e => KP.mem_irrefl_d kp x (e ▸ yx)) (fun xy => KP.mem_irrefl_d kp x ((ao.mem xα).transitive y yx x xy))
      refine ⟨x,(sat F x).mpr ⟨i,ff'.2.1,Or.inr ⟨li,xpick,earlier⟩⟩,xα,?_⟩
      intro y hy
      obtain ⟨_,pick,minimal⟩ := (read y hy).resolve_left (fun h => li h.1)
      exact (least y ((a_view y).mpr ⟨sub y pick.1,pick⟩)).elim Eq.symm
        (fun xy => (minimal x xy xpick).elim)
  obtain ⟨g,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ ko ko (Or.inl rfl)
    (fun F h => (exists' F h).imp fun x h => ⟨h.1,h.2.2⟩) (fun F x below h => by
      obtain ⟨y,_,yα,eq⟩ := exists' F below
      exact (eq x h).symm ▸ yα)
  let gf := run.1.2
  have read i x (ix : M.PairMember I i x g) : ∃ F, M.IsRestrictionOf I F g i ∧
      ((M.IsLimitOrdinal i ∧ ∀ a, M.mem a x ↔ ∃ j y, M.PairMember I j y F ∧ M.mem a y) ∨
        (¬ M.IsLimitOrdinal i ∧ Cf_normal_pick_d I S f F i x ∧
          ∀ y, M.mem y x → ¬ Cf_normal_pick_d I S f F i y)) := by
    have ik := gf.input_mem_of_pairMember ix
    obtain ⟨F,res,step⟩ := run.2 i ik x ix
    obtain ⟨j,jd,c⟩ := (sat F x).mp step
    have e := jd.eq Z.1 (res.isDomainOf gf.2.1 (ko.transitive i ik))
    exact ⟨F,res,e ▸ c⟩
  have inc_succ {i j x y} (ij : M.mem i j) (ix : M.PairMember I i x g) (jy : M.PairMember I j y g)
      (non : ¬ M.IsLimitOrdinal j) : M.mem x y := by
    obtain ⟨F,res,row⟩ := read j y jy
    exact ((row.resolve_left (fun h => non h.1)).2.1).2.2 i x ((res.2 i x).mpr ⟨ij,ix⟩)
  have succ {i} (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ M.SuccessorOf j i := by
    obtain ⟨j,s⟩ := KP.exists_successor kp i
    obtain ⟨k,kk,ik'⟩ := kl.2.2 i ik
    exact ⟨j,ordinal_down_l kp (KP.successor_isOrdinal kp (ko.mem ik) s) ko
      (fun x hx => ((s x).mp hx).elim ((ko.mem kk).transitive i ik' x)
        (fun h => (Z.1.eq_of_same_members x i h).symm ▸ ik')) kk,s⟩
  have nonlim {i j} (s : M.SuccessorOf j i) : ¬ M.IsLimitOrdinal j := by
    intro l
    obtain ⟨b,bj,ib⟩ := l.2.2 i s.predecessor_mem
    exact ((s b).mp bj).elim (fun bi => KP.mem_irrefl_d kp i ((l.1.mem s.predecessor_mem).transitive b bi i ib))
      (fun e => KP.mem_irrefl_d kp i (Z.1.eq_of_same_members b i e ▸ ib))
  have ord : M.IsOrdinalValuedSequence I g κ :=
    ⟨⟨ko,gf.1,gf.2.1⟩,fun _ _ _ e => ao.mem (gf.output_mem_of_pairMember e)⟩
  have inc : M.IsIncreasingOrdinalSequence I g κ := ⟨ord,fun i ik j jk ij x y ix jy => by
    obtain ⟨F,res,row⟩ := read j y jy
    rcases row with ⟨lim,union⟩ | ⟨non,_⟩
    · obtain ⟨k,kk,s⟩ := succ ik
      have kj : M.mem k j := by
        obtain ⟨l,lj,il⟩ := lim.2.2 i ij
        exact ordinal_down_l kp (ko.mem kk) lim.1 (fun x hx => ((s x).mp hx).elim
          ((lim.1.mem lj).transitive i il x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ il)) lj
      obtain ⟨v,vα,kv⟩ := gf.2.2 k kk
      exact (union x).mpr ⟨k,v,(res.2 k v).mpr ⟨kj,kv⟩,inc_succ s.predecessor_mem ix kv (nonlim s)⟩
    · exact inc_succ ij ix jy non⟩
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  refine ⟨g,⟨al,inc,⟨ao,ord,R,rr,?_⟩,fun _ _ _ e => gf.output_mem_of_pairMember e⟩,
    ⟨ord,?_⟩,fun i x ix h => ?_⟩
  · intro x
    refine ⟨fun xα => ?_,fun ⟨y,yr,xy⟩ => ao.transitive y (((rr y).mp yr).elim fun _ e => gf.output_mem_of_pairMember e) x xy⟩
    obtain ⟨R',rr',uu⟩ := fc.isLimit.2.2
    obtain ⟨y,yR,xy⟩ := (uu x).mp xα
    obtain ⟨i,iy⟩ := (rr' y).mp yR
    have ik := ff.input_mem_of_pairMember iy
    obtain ⟨j,jk,s⟩ := succ ik
    obtain ⟨v,vα,jv⟩ := gf.2.2 j jk
    obtain ⟨F,res,row⟩ := read j v jv
    obtain ⟨w,jw,wv⟩ := (row.resolve_left (fun h => nonlim s h.1)).2.1.2.1
    have yw := fc.isIncreasing.2 i ik j jk s.predecessor_mem y w iy jw
    exact ⟨v,(rr v).mpr ⟨j,jv⟩,(ao.mem vα).transitive w wv x
      ((ao.mem (ff.output_mem_of_pairMember jw)).transitive y yw x xy)⟩
  · rintro i ik x ⟨lim,ix⟩
    obtain ⟨F,res,row⟩ := read i x ix
    have fF := res.isSetFunctionFromTo gf (ko.transitive i ik)
    obtain ⟨U,uu⟩ := ZF.exists_range_of_setFunction Z I fF.1 fF.2.1
    exact ⟨F,U,res,uu,fun a =>
      ((row.resolve_right (fun h => h.1 lim)).2 a).trans
        ⟨fun ⟨j,y,jy,ay⟩ => ⟨y,(uu y).mpr ⟨j,jy⟩,ay⟩,
          fun ⟨y,yu,ay⟩ => ((uu y).mp yu).imp fun j jy => ⟨y,jy,ay⟩⟩⟩
  · obtain ⟨F,res,row⟩ := read i x ix
    exact (row.resolve_left (fun r => h r.1)).2.1.1


/-- 读出连续共尾列在非零极限位置的实际共尾初段。 -/
theorem cf_normal_prefix_l {κ α f i β}
    (cf : M.IsCofinalOrdinalSequence I f κ α) (normal : M.IsContinuousOrdinalSequence I f κ)
    (lim : M.IsLimitOrdinal i) (ib : M.PairMember I i β f) :
    ∃ F R, M.IsRestrictionOf I F f i ∧ M.IsRangeOf I R F ∧ M.IsCofinalOrdinalSequence I F i β := by
  let ko := cf.isIncreasing.1.1.1
  let ff := cf.isSetFunctionFromTo
  have ik := ff.input_mem_of_pairMember ib
  obtain ⟨F,R,res,rr,bu⟩ := normal.2 i ik β ⟨lim,ib⟩
  have eo := cf.isLimitOrdinal.1.mem (ff.output_mem_of_pairMember ib)
  have fr := res.isSetFunctionFromTo ff (ko.transitive i ik)
  have below {j v} (jv : M.PairMember I j v F) : M.mem v β := by
    obtain ⟨ji,jv⟩ := (res.2 j v).mp jv
    exact cf.isIncreasing.2 j (ko.transitive i ik j ji) i ik ji v β jv ib
  have βl : M.IsLimitOrdinal β := by
    obtain ⟨j,ji⟩ := lim.2.1
    obtain ⟨v,_,jv⟩ := fr.2.2 j ji
    exact ⟨eo,⟨v,below jv⟩,fun x xb => ((bu x).mp xb).imp fun y h =>
      ⟨((rr y).mp h.1).elim fun _ => below,h.2⟩⟩
  have ord : M.IsOrdinalValuedSequence I F i :=
    ⟨⟨lim.1,fr.1,fr.2.1⟩,fun _ _ _ e => eo.mem (below e)⟩
  refine ⟨F,R,res,rr,⟨βl,⟨ord,?_⟩,⟨eo,ord,R,rr,bu⟩,fun _ _ _ e => below e⟩⟩
  exact fun j ji k ki jk x y jx ky => cf.isIncreasing.2 j (ko.transitive i ik j ji) k
    (ko.transitive i ik k ki) jk x y ((res.2 j x).mp jx).2 ((res.2 k y).mp ky).2
end YesMetaZFC.SetTheory.ZF
