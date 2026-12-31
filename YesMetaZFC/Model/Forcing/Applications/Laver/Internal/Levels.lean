import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Control
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Spill

/-! # 标准编号的规则与没有第一步的分界

同一份旧表按模型的自然数编号。标准编号的答案严格低于非标准编号的答案，
编号之间不另要求单调。可以把任意有界的旧函数标准截面预像指定为全部
可由标准编号命中的位置。在其余位置，所有标准编号的答案都严格偏小。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : Structure.{u}} {I : kpair_convention_l.Interpretation M}
  {ω J F B R L r m : M.Domain}

/-- L(t,j) 允许多值。只要求每个标准级都低于每个非标准级。 -/
structure Levels_l (M : Structure.{u}) (ω F L : M.Domain) : Prop where
  total : ∀ t, M.mem t F → ∀ j, M.mem j ω → ∃ y, M.mem y ω ∧ Lc_val_d M L t j y
  gap : ∀ t, M.mem t F → ∀ i j, M.mem i ω → M.mem j ω → Std_d i → ¬ Std_d j →
    ∀ y k, Lc_val_d M L t i y → Lc_val_d M L t j k → M.mem y k

variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
  (all : Lp_family_d I ω J F B) (count : ∃ d : Nat → M.Domain, Function.Surjective d)

namespace Lv_site_d
include Z site

/-- 按前缀长度查表，在地面一次性选择全部历史的下一位。 -/
private theorem select_level_l (lev : Levels_l M ω F L)
    (code : M.IsSetFunctionFromTo I r ω ω) :
    ∃ H, M.IsSetFunctionFromTo I H F ω ∧
      ∀ t k, M.PairMember I t k H → ∀ i j, M.IsDomainOf I i t →
        M.PairMember I i j r → Lc_val_d M L t j k := by
  have z := ZFC.models_zf_l Z
  letₛ A := ⟪t,k ∈ (F ∪ ω as V) | ∀ i j, Formula.satisfies_isDomain_iff(i,t) →
    ⟨i,j⟩[_] ∈ r → Lc_val_d(L,t,j,k)⟫ using I with hA, rel
  apply pick_l Z hV rel
  intro t ft
  obtain ⟨i,hi,fn⟩ := (site.2.2.2.1 t).mp ft
  obtain ⟨j,hj,ij⟩ := code.2.2 i hi
  obtain ⟨k,hk,val⟩ := lev.total t ft j hj
  refine ⟨k,hk,?_⟩
  intro a b d p
  have ai := d.eq z.1 fn.2.1
  subst a
  exact code.1.2 i j b ij p ▸ val

include all count

/-- r 的标准截面预像被内部长度 m 盖住即可。r 和 m 不作为观察者的免费参数。 -/
theoremₛ prescribe_levels_l (lev : Levels_l M ω F L)
    (code : M.IsSetFunctionFromTo I r ω ω) (hm : M.mem m ω)
    (bounded : ∀ i j, M.PairMember I i j r → Std_d j → M.mem i m) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      ∀ j, M.PairMember I i j r →
        (Std_d j → Lc_val_d M L t j k) ∧
        (¬ Std_d j → ∀ l y, M.mem l ω → Std_d l → Lc_val_d M L t l y → M.mem y k) := by
  obtain ⟨H,fn,read⟩ := site.select_level_l Z lev code
  obtain ⟨U,G,run⟩ := site.switch_l Z all count hm fn.2.2 fn
  have ord := site.1.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z))
  refine ⟨U,G,?_⟩
  intro i t k step j ij
  obtain ⟨_,hk,ft,past⟩ := step.history_l site Z
  have hj := code.output_mem_of_pairMember ij
  obtain ⟨early,late⟩ := run i t k step
  refine ⟨fun sj => read _ _ (early (bounded i j ij sj)) i j past.2.1 ij,?_⟩
  intro ns l y hl sl v
  have lt := lev.gap t ft l j hl hj sl ns y
  by_cases a : M.mem i m
  · exact lt k v (read _ _ (early a) i j past.2.1 ij)
  · obtain ⟨d,_,entry⟩ := fn.2.2 _ ft
    exact (ord.mem hk).transitive d (late a d entry) _
      (lt d v (read _ _ entry i j past.2.1 ij))

/-- 取恒等编号就得到恰好在非标准截面失去全部标准规则的泛型。 -/
theoremₛ standard_cut_l (ns : ¬ Omega_std_d ω) (lev : Levels_l M ω F L) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      (Std_d i → Lc_val_d M L t i k) ∧
      (Std_d i ↔ ∃ j, M.mem j ω ∧ Std_d j ∧ Lc_val_d M L t j k) ∧
      (¬ Std_d i → ∀ j y, M.mem j ω → Std_d j → Lc_val_d M L t j y → M.mem y k) := by
  have z := ZFC.models_zf_l Z
  have kp := ZF.modelsKP z
  obtain ⟨⟨m,hm⟩,nm⟩ := omega_nonstd_l ns
  letₛ r := ⟪i,j ∈ ω | i = j⟫ using I with graph, edge
  have refl (i) (hi : M.mem i ω) := (edge i i).mpr ⟨hi,hi,rfl⟩
  have fn : M.IsSetFunctionFromTo I r ω ω :=
    ⟨⟨graph.1,fun _ _ _ p q => ((edge _ _).mp p).2.2.symm.trans ((edge _ _).mp q).2.2⟩,
      fun i => ⟨fun h => ⟨i,refl i h⟩,fun ⟨_,p⟩ => ((edge _ _).mp p).1⟩,
      fun i h => ⟨i,h,refl i h⟩⟩
  obtain ⟨U,G,run⟩ := site.prescribe_levels_l Z all count lev fn hm (by
    intro i j ij std
    obtain rfl := ((edge _ _).mp ij).2.2
    exact ns_above_l kp site.1 hm nm std)
  refine ⟨U,G,fun i t k step => ?_⟩
  have hi := (step.history_l site Z).1
  obtain ⟨early,late⟩ := run i t k step i (refl i hi)
  refine ⟨early,⟨fun h => ⟨i,hi,h,early h⟩,?_⟩,late⟩
  rintro ⟨j,hj,sj,hit⟩
  exact Classical.byContradiction fun hidden => KP.mem_irrefl_d kp k (late hidden j k hj sj hit)

/-- 每级恒猜自己的编号。所有标准位置的值都等于位置本身，
非标准位置的值一律非标准。这里确实构造泛型，并不向模型添加标准部谓词。 -/
theoremₛ standard_digits_l (ns : ¬ Omega_std_d ω) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      (Std_d i ↔ Std_d k) ∧ (Std_d i → k = i) := by
  let z := ZFC.models_zf_l Z
  let kp := ZF.modelsKP z
  let K := kpair_interpretation_l M z.1 (KP.exists_pair kp)
  letₛ D := ⟪ω × ω⟫ using K
  letₛ C := ⟪t,u ∈ (F ∪ D as V) | t ∈ F ∧ u ∈ D ∧
    ∃ j y, kpair_sat_l(u,j,y) ∧ j = y⟫ using K with hC, rel
  have val := table_l z (P := fun _ j y => j = y) hD hV rel
  have lev : Levels_l M ω F C := by
    refine ⟨fun t ft j w => ⟨j,w,(val _ _ _).mpr ⟨ft,w,w,rfl⟩⟩,?_⟩
    intro t _ i j _ w std nj y k a d
    obtain rfl := ((val _ _ _).mp a).2.2.2
    obtain rfl := ((val _ _ _).mp d).2.2.2
    exact ns_above_l kp site.1 w nj std
  obtain ⟨U,G,read⟩ := site.standard_cut_l Z all count ns lev
  refine ⟨U,G,fun i t k step => ?_⟩
  have ft := (step.history_l site Z).2.2.1
  have hk := (step.history_l site Z).2.1
  obtain ⟨early,exact',_⟩ := read i t k step
  have eq (h : Std_d i) : Std_d k := by
    obtain ⟨j,_,hj,v⟩ := exact'.mp h
    exact ((val _ _ _).mp v).2.2.2 ▸ hj
  refine ⟨⟨eq,fun h => exact'.mpr ⟨k,hk,h,(val _ _ _).mpr ⟨ft,hk,hk,rfl⟩⟩⟩,?_⟩
  intro h
  exact ((val _ _ _).mp (early h)).2.2.2.symm

end Lv_site_d
end YesMetaZFC.Model.Forcing.Internal.Laver
