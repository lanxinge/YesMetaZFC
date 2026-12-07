import YesMetaZFC.SetTheory.Boolean.Interval

section _merged_0_Projection
/-! # 相交到主区间的实际完全同态

一次用替换构造 a↦a∧u 的集合图。任意内部上确界的保持由剩余的伴随律推出，
无需选择运算函数，也无需对族的大小作额外限制。
-/
namespace YesMetaZFC.SetTheory.BooleanZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

theorem Bi_d.project_l {B R z u A : M.Domain} (interval : Bi_d I B R u A)
    (source : Boolean_d I B R z) : ∃ F, Cbh_d I B R z A R z F ∧
      ∀ a c, M.PairMember I a c F ↔ M.mem a B ∧ Meet_d I B R a u c := by
  let ρ : Env M 3 := ⟨fun i => [B,R,u].get i,fun _ => B⟩
  let φ : BinarySchema 3 := { code := closedₛ meet_m 𝒞 (.bound 2) (.bound 3) (.bound 1) (.bound 4) .newest }
  have sat a c : φ.denote ρ a c ↔ Meet_d I B R a u c := readₛ meet_sat_d I ..
  obtain_dep ⟨F,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := B) (target := A)
    (fun a ha => (source.meet a u ha interval.bound).imp fun c hc => (sat a c).mpr hc)
    (fun a _ c d hc hd => ((sat a c).mp hc).unique_l I source.order ((sat a d).mp hd))
    (fun a c _ hc => (interval.carrier c).mpr ⟨((sat a c).mp hc).1,
      (meet_bounds_d I source.order ((sat a c).mp hc)).2⟩)
  have graph a c : M.PairMember I a c F ↔ M.mem a B ∧ Meet_d I B R a u c :=
    (values a c).trans (and_congr_right fun _ => sat a c)
  have algebra := interval.boolean_l I source
  refine ⟨F,⟨⟨fn,(graph z z).mpr ⟨source.bot_mem,meet_of_le_l I source.order source.bot_mem interval.bound
    (source.bot_le u interval.bound)⟩,?_,?_⟩,?_⟩,graph⟩
  · intro a b c a' b' c' aa bb cc meet
    have ma := ((graph a a').mp aa).2
    have mb := ((graph b b').mp bb).2
    have mc := ((graph c c').mp cc).2
    apply (interval.meet_l I source (fn.output_mem_of_pairMember aa) (fn.output_mem_of_pairMember bb)).mpr
    refine ⟨mc.1,fun d hd => ?_⟩
    rw [mc.2 d hd,meet.2 d hd,ma.2 d hd,mb.2 d hd]
    exact ⟨fun ⟨⟨da,db⟩,du⟩ => ⟨⟨da,du⟩,⟨db,du⟩⟩,fun ⟨⟨da,du⟩,⟨db,_⟩⟩ => ⟨⟨da,db⟩,du⟩⟩
  · intro a n a' n' aa nn neg
    have ha := fn.input_mem_of_pairMember aa
    have ha' := fn.output_mem_of_pairMember aa
    have ma := ((graph a a').mp aa).2
    have mn := ((graph n n').mp nn).2
    have forward {d m} (hd : M.mem d A) (meet : Meet_d I B R d a m) : Meet_d I A R d a' m := by
      apply (interval.meet_l I source hd ha').mpr
      refine ⟨meet.1,fun x hx => (meet.2 x hx).trans ?_⟩
      exact ⟨fun ⟨xd,xa⟩ => ⟨xd,(ma.2 x hx).mpr ⟨xa,source.order.trans x d u hx
        ((interval.carrier d).mp hd).1 interval.bound xd ((interval.carrier d).mp hd).2⟩⟩,
        fun ⟨xd,xa⟩ => ⟨xd,((ma.2 x hx).mp xa).1⟩⟩
    refine ⟨fn.output_mem_of_pairMember nn,fun d hd => ?_⟩
    have bound := (interval.carrier d).mp hd
    apply (mn.2 d bound.1).trans
    apply (show (M.PairMember I d n R ∧ M.PairMember I d u R) ↔ M.PairMember I d n R from
      ⟨And.left,fun dn => ⟨dn,bound.2⟩⟩).trans
    apply (neg.2 d bound.1).trans
    constructor
    · intro all m meet
      obtain_dep ⟨t,ht⟩ := source.meet d a bound.1 ha
      exact (forward hd ht).unique_l I algebra.order meet ▸ all t ht
    · intro all m meet
      exact all m (forward hd meet)
  · intro D a a' sub sup aa
    have ma := ((graph a a').mp aa).2
    constructor
    · intro x y hx xy
      exact (((graph x y).mp xy).2).mono_l I source.order (sub x hx) interval.bound sup.1 interval.bound
        ma (sup.2.1 x hx) (source.order.refl u interval.bound)
    · intro d hd upper
      obtain_dep ⟨i,imp⟩ := source.imp u d interval.bound ((interval.carrier d).mp hd).1
      apply (imp.adjoint_l I source.order sup.1 ma).mp
      apply sup.2.2 i imp.1
      intro x hx
      obtain_dep ⟨y,_,xy⟩ := fn.2.2 x (sub x hx)
      exact (imp.adjoint_l I source.order (sub x hx) ((graph x y).mp xy).2).mpr (upper x y hx xy)

end YesMetaZFC.SetTheory.BooleanZF
end _merged_0_Projection

section _merged_1_Kernel
/-! # 完全布尔同态的主核及忠实限制

先在原模型分离零纤维，再取其内部上确界 k。完全性证明 f(k)=0；
在 ¬k 以下，差 a∧¬b 同时落在 k 与 ¬k 以下，因而必须为零。
-/
namespace YesMetaZFC.SetTheory.BooleanZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

theorem Cbh_d.kernel_l {B R z C S w F : M.Domain} (hom : Cbh_d I B R z C S w F)
    (source : Cba_d I B R z) (target : Boolean_d I C S w) :
    ∃ N k u A G,
      (∀ a, M.mem a N ↔ M.mem a B ∧ M.PairMember I a w F) ∧ Bsup_d I B R N k ∧
      M.PairMember I k w F ∧ Imp_d I B R k z u ∧
      (∀ a, M.mem a A ↔ M.mem a B ∧ M.PairMember I a u R) ∧
      M.IsRestrictionOf I G F A ∧ Cba_d I A R z ∧ Cbh_d I A R z C S w G ∧ M.IsSetInjectionFromTo I G A C ∧
      (∀ a, M.mem a B → (M.PairMember I a w F ↔ M.PairMember I a k R)) ∧
      (∀ a b x y, M.PairMember I a x G → M.PairMember I b y G →
        (M.PairMember I x y S ↔ M.PairMember I a b R)) ∧
      ∀ a y, M.PairMember I a y F → ∃ d, M.PairMember I d y G := by
  -- 零纤维在原模型内成集；完全性使其上确界仍在核内，故核恰为 ↓k。
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => w),fun _ => F⟩
  let φ : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 1) }
  obtain_dep ⟨N,members⟩ := ZF.separation_exists_d hZF φ ρ B
  have kernel a : M.mem a N ↔ M.mem a B ∧ M.PairMember I a w F :=
    (members a).trans (and_congr_right fun _ => readₛ Formula.satisfies_orderedPairMem_iff I ..)
  have sub : M.MemberSubset N B := fun a ha => ((kernel a).mp ha).1
  obtain_dep ⟨k,sup⟩ := source.sup N sub
  obtain_dep ⟨t,ht,kt⟩ := hom.function.2.2 k sup.1
  have below := (hom.sup N k t sub sup kt).2 w target.bot_mem (by
    intro a y ha ay
    have eq := hom.function.1.2 a y w ay ((kernel a).mp ha).2
    exact eq ▸ target.order.refl w target.bot_mem)
  have eq := target.order.antisymm t w ht target.bot_mem below (target.bot_le t ht)
  have zero : M.PairMember I k w F := eq ▸ kt
  have principal a (ha : M.mem a B) : M.PairMember I a w F ↔ M.PairMember I a k R := by
    constructor
    · intro aw; exact sup.2.1 a ((kernel a).mpr ⟨ha,aw⟩)
    · intro ak
      obtain_dep ⟨x,hx,ax⟩ := hom.function.2.2 a ha
      have eq := target.order.antisymm x w hx target.bot_mem
        (hom.toBh_d.mono_l I source.toBoolean_d target ax zero ak) (target.bot_le x hx)
      exact eq ▸ ax
  obtain_dep ⟨u,neg⟩ := source.imp k z sup.1 source.bot_mem
  let η : Env M 2 := ⟨Fin.cases R (fun _ => u),fun _ => R⟩
  let ψ : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 1) }
  obtain_dep ⟨A,carrier⟩ := ZF.separation_exists_d hZF ψ η B
  have domain a : M.mem a A ↔ M.mem a B ∧ M.PairMember I a u R :=
    (carrier a).trans (and_congr_right fun _ => readₛ Formula.satisfies_orderedPairMem_iff I ..)
  have interval : Bi_d I B R u A := ⟨neg.1,domain⟩
  have algebra := interval.complete_l I source
  obtain_dep ⟨G,cut⟩ := ZF.exists_restriction hZF I F A
  have fn := cut.isSetFunctionFromTo hom.function (fun a ha => ((domain a).mp ha).1)
  obtain_dep ⟨v,hv,uv⟩ := hom.function.2.2 u neg.1
  have top := hom.neg k u w v zero uv neg
  have isTop y (hy : M.mem y C) : M.PairMember I y v S :=
    (top.adjoint_l I target.order hy (meet_comm_d I
      (meet_of_le_l I target.order target.bot_mem hy (target.bot_le y hy)))).mpr
        (target.order.refl w target.bot_mem)
  -- 主区间中的补为 u∧¬a，上确界与原代数一致，故实际限制图仍为完全同态。
  have reduced : Cbh_d I A R z C S w G := by
    refine ⟨⟨fn,(cut.2 z w).mpr ⟨algebra.bot_mem,hom.zero⟩,?_,?_⟩,?_⟩
    · intro a b c a' b' c' aa bb cc meet
      exact hom.meet a b c a' b' c' ((cut.2 a a').mp aa).2 ((cut.2 b b').mp bb).2
        ((cut.2 c c').mp cc).2 ((interval.meet_l I source.toBoolean_d
          (fn.input_mem_of_pairMember aa) (fn.input_mem_of_pairMember bb)).mp meet)
    · intro a n a' n' aa nn relative
      have ha := fn.input_mem_of_pairMember aa
      have aa := ((cut.2 a a').mp aa).2
      have nn := ((cut.2 n n').mp nn).2
      obtain_dep ⟨m,hm⟩ := source.imp a z ((domain a).mp ha).1 source.bot_mem
      obtain_dep ⟨t,ht⟩ := source.meet u m neg.1 hm.1
      have eq := (interval.imp_l I source.toBoolean_d ha hm ht).unique_l I algebra.order relative
      have ht : Meet_d I B R u m n := eq ▸ ht
      obtain_dep ⟨m',hm',mm⟩ := hom.function.2.2 m hm.1
      have eq := (hom.meet u m n v m' n' uv mm nn ht).unique_l I target.order
        (meet_comm_d I (meet_of_le_l I target.order hm' hv (isTop m' hm')))
      exact eq.symm ▸ hom.neg a m a' m' aa mm hm
    · intro D a a' sub sup aa
      have mapped := hom.sup D a a' (fun x hx => ((domain x).mp (sub x hx)).1)
        ((interval.sup_l I source.toBoolean_d sub).mp sup) ((cut.2 a a').mp aa).2
      exact ⟨fun x y hx xy => mapped.1 x y hx ((cut.2 x y).mp xy).2,
        fun d hd bound => mapped.2 d hd (fun x y hx xy => bound x y hx ((cut.2 x y).mpr ⟨sub x hx,xy⟩))⟩
  -- 若 f(a)≤f(b)，则 a∧¬b 同时在 k 与 ¬k 以下，因而为零。
  have reflects a b x y (ax : M.PairMember I a x G) (bb : M.PairMember I b y G)
      (xy : M.PairMember I x y S) : M.PairMember I a b R := by
    have ha := (domain a).mp (fn.input_mem_of_pairMember ax)
    have hb := (domain b).mp (fn.input_mem_of_pairMember bb)
    have ax := ((cut.2 a x).mp ax).2
    have bb := ((cut.2 b y).mp bb).2
    obtain_dep ⟨n,hn⟩ := source.imp b z hb.1 source.bot_mem
    obtain_dep ⟨m,meet⟩ := source.meet a n ha.1 hn.1
    obtain_dep ⟨n',_,nn⟩ := hom.function.2.2 n hn.1
    obtain_dep ⟨m',_,mm⟩ := hom.function.2.2 m meet.1
    have eq := (target.neg_test_l I (hom.function.output_mem_of_pairMember ax)
      (hom.function.output_mem_of_pairMember bb) (hom.neg b n y n' bb nn hn)
      (hom.meet a n m x n' m' ax nn mm meet)).mp xy
    have mk := (principal m meet.1).mp (eq ▸ mm)
    have mu := source.order.trans m a u meet.1 ha.1 neg.1 (meet_bounds_d I source.order meet).1 ha.2
    exact (source.toBoolean_d.neg_test_l I ha.1 hb.1 hn meet).mpr
      (source.toBoolean_d.disjoint_l I sup.1 meet.1 neg mk mu)
  have injective : M.IsSetInjectionFromTo I G A C := ⟨fn,fun a b y ay bb =>
    source.order.antisymm a b ((domain a).mp (fn.input_mem_of_pairMember ay)).1
      ((domain b).mp (fn.input_mem_of_pairMember bb)).1
      (reflects a b y y ay bb (target.order.refl y (fn.output_mem_of_pairMember ay)))
      (reflects b a y y bb ay (target.order.refl y (fn.output_mem_of_pairMember ay)))⟩
  refine_pack ⟨N,k,u,A,G,kernel,sup,zero,neg,domain,cut,algebra,reduced,injective,principal,?_,?_⟩
  · intro a b x y ax bb
    exact ⟨reflects a b x y ax bb,hom.toBh_d.mono_l I source.toBoolean_d target
      ((cut.2 a x).mp ax).2 ((cut.2 b y).mp bb).2⟩
  · intro a y ay
    -- f(a∧u)=f(a)，所以限制没有损失原图的任何像值。
    have ha := hom.function.input_mem_of_pairMember ay
    obtain_dep ⟨d,meet⟩ := source.meet a u ha neg.1
    obtain_dep ⟨d',_,dd⟩ := hom.function.2.2 d meet.1
    have same := (hom.meet a u d y v d' ay uv dd meet).unique_l I target.order
      (meet_of_le_l I target.order (hom.function.output_mem_of_pairMember ay) hv (isTop y (hom.function.output_mem_of_pairMember ay)))
    exact ⟨d,(cut.2 d y).mpr ⟨(domain d).mpr ⟨meet.1,(meet_bounds_d I source.order meet).2⟩,same ▸ dd⟩⟩

end YesMetaZFC.SetTheory.BooleanZF
end _merged_1_Kernel

section _merged_2_ProjectionKernel
/-! # 主区间投影的核约化实例

实际构造相交投影并调用通用核定理。其核上确界恰为 ¬u，忠实限制的
载体恰为原主区间；所得限制为该区间上的实际双射完全同态。
-/
namespace YesMetaZFC.SetTheory.BooleanZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

theorem Cba_d.project_kernel_l {B R z u : M.Domain} (source : Cba_d I B R z) (hu : M.mem u B) :
    ∃ A F N k G, Bi_d I B R u A ∧ Cba_d I A R z ∧ Cbh_d I B R z A R z F ∧
      (∀ a b, M.PairMember I a b F ↔ M.mem a B ∧ Meet_d I B R a u b) ∧
      (∀ a, M.mem a N ↔ M.mem a B ∧ M.PairMember I a z F) ∧ Bsup_d I B R N k ∧
      Imp_d I B R u z k ∧ (∀ a, M.mem a B → (M.PairMember I a z F ↔ M.PairMember I a k R)) ∧
      M.IsRestrictionOf I G F A ∧ Cbh_d I A R z A R z G ∧ M.IsSetBijectionFromTo I G A A := by
  obtain_dep ⟨A,interval⟩ := bi_exists_l I hZF B R u hu
  have algebra := interval.complete_l I source
  obtain_dep ⟨F,hom,graph⟩ := interval.project_l I hZF source.toBoolean_d
  obtain_dep ⟨N,k,v,D,G,kernel,sup,kz,neg,domain,cut,_,reduced,injective,principal,_,range⟩ :=
    hom.kernel_l I hZF source algebra.toBoolean_d
  obtain_dep ⟨n,complement⟩ := source.imp u z hu source.bot_mem
  have kn : M.PairMember I k n R := (complement.adjoint_l I source.order sup.1 ((graph k z).mp kz).2).mpr
    (source.order.refl z source.bot_mem)
  obtain_dep ⟨t,ht,nt⟩ := hom.function.2.2 n complement.1
  have tz := (complement.adjoint_l I source.order complement.1 ((graph n t).mp nt).2).mp
    (source.order.refl n complement.1)
  have teq := source.order.antisymm t z ((interval.carrier t).mp ht).1 source.bot_mem tz
    (source.bot_le t ((interval.carrier t).mp ht).1)
  have nk := (principal n complement.1).mp (teq ▸ nt)
  have eq := source.order.antisymm k n sup.1 complement.1 kn nk
  have complement : Imp_d I B R u z k := eq.symm ▸ complement
  have vu := source.double_neg u k v hu complement neg
  subst v
  have eq : D = A := hZF.1.eq_of_same_members D A (fun a => (domain a).trans (interval.carrier a).symm)
  subst D
  have onto : M.IsSetSurjectiveOnto I G A A := by
    intro y hy
    have yy : M.PairMember I y y F := (graph y y).mpr ⟨((interval.carrier y).mp hy).1,
      meet_of_le_l I source.order ((interval.carrier y).mp hy).1 hu ((interval.carrier y).mp hy).2⟩
    obtain_dep ⟨a,ay⟩ := range y y yy
    exact ⟨a,injective.1.input_mem_of_pairMember ay,ay⟩
  exact_pack ⟨A,F,N,k,G,interval,algebra,hom,graph,kernel,sup,complement,principal,cut,reduced,injective,onto⟩

end YesMetaZFC.SetTheory.BooleanZF
end _merged_2_ProjectionKernel
