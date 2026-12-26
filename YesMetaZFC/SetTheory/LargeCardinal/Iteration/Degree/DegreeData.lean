import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ObjectImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.LineTest
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterRowGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSingleTerm
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Tuple

/-! # 无下降箭头的逐行性质及其复合
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i y a b r A V n z t h : M.Domain}
variable {H D q p u v w β m E B L Q T U W G ρ σ τ θ K C : M.Domain}
variable {l : M.Domain}

/-- 一条无下降箭头在第 n 行的作用。严格低级要求对象像与缺表反射，
恰在末级则用逐点像的并和生成参数取像。 -/
structure Ild_grade_d (l : M.Models KP) (ω m n θ β j : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) (sy : Spred_d (kp_pair_l l) e Y B S)
    (D ρ E τ : M.Domain) : Prop where
  move : Ild_move_d j D ρ E τ
  blocks : Rg_map_d sx sy D ρ E τ j
  lower : M.mem n m → Ild_object_d j X D ρ Y E τ
  upper : n = m → M.IsLimitOrdinal ρ ∧ Ra_image_union_d j ρ τ ∧
    ∀ p q, Rd_entry_d p q j → Rp_row_gen_d l ω θ n ρ sx p → Rp_row_gen_d l ω β n τ sy q

/-- 与某一具体站间图相容的所有行。行号 m 对应正次数 m+1。 -/
def Ild_degree_d (l : M.Models KP) (ω m θ β j : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) (sy : Spred_d (kp_pair_l l) e Y B S) : Prop :=
  ∀ ⦃n D ρ E τ⦄, M.mem n m ∨ n = m → Rth_level_d l ω c X θ n D ρ →
    Rth_level_d l ω e Y β n E τ → Ild_grade_d l ω m n θ β j sx sy D ρ E τ

/-- 在已选分支的投影族上逐行检查各条站间图。 -/
def Ild_path_d (l : M.Models KP) (ω G H P m : M.Domain) : Prop :=
  ∀ ⦃n⦄, M.mem n m ∨ n = m →
    ∀ ⦃i X A f c R θ D ρ t U C g e S β E τ j⦄,
    ∀ (src : Ild_row_d l ω H P n i X A f c R θ D ρ) (dst : Ild_row_d l ω H P n t U C g e S β E τ),
      It_map_d G i t j → Ild_grade_d l ω m n θ β j src.2.1 dst.2.1 D ρ E τ

/-- 目标参数 y 在每一站都有生成该站的代表。 -/
def Ild_named_d (l : M.Models KP) (ω H P m y : M.Domain) : Prop :=
  ∀ ⦃i X A f c R θ D ρ⦄, ∀ src : Ild_row_d l ω H P m i X A f c R θ D ρ,
    ∃ p, Rd_entry_d p y f ∧ Rp_row_gen_d l ω θ m ρ src.2.1 p

section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (fj : M.IsSetFunctionFromTo I j X U) (fg : M.IsSetFunctionFromTo I g U Y)
    (comp : Cp0_d X U Y j g f)
include k fj fg comp
local_alias "through" => comp.entry_l (fn0_of_function_l k fj) (fn0_of_function_l k fg)

/-- 复合箭头保持投射截面与已存在的真表。 -/
theoremₛ Ild_move_d.comp_l (left : Ild_move_d j D ρ V σ) (right : Ild_move_d g V σ E τ) :
    Ild_move_d f D ρ E τ := by
  intro a y ay
  haveₛ⟨b,ab,by'⟩ := through.mp ay
  haveₛ⟨ls,send⟩ := left _ _ ab
  haveₛ⟨rs,next⟩ := right _ _ by'
  refine ⟨ls.trans rs,?_⟩
  intro p q T W pq tw hit
  haveₛ⟨r,pr,rq⟩ := through.mp pq
  haveₛ⟨L,tl,lw⟩ := through.mp tw
  exact next _ _ _ _ rq lw (send _ _ _ _ pr tl hit)

/-- 中间站的投射若是对象，就不能同时是全高度。 -/
theoremₛ Ild_object_d.comp_l (os : M.IsOrdinal σ)
    (left : Ild_object_d j X D ρ U V σ) (right : Ild_object_d g U V σ Y E τ) :
    Ild_object_d f X D ρ Y E τ := by
  have absurd (h : Ra_height_d σ U) (su : M.mem σ U) :=
    KP.mem_irrefl_d k _ ((h _).mpr ⟨su,os⟩)
  constructor
  · rcases left.1 with rs | ⟨hx,hu⟩ <;> rcases right.1 with st | ⟨full,hy⟩
    · exact .inl (through.mpr ⟨σ,rs,st⟩)
    · exact (absurd full (fj.output_mem_of_pairMember rs)).elim
    · exact (absurd hu (fg.input_mem_of_pairMember st)).elim
    · exact .inr ⟨hx,hy⟩
  intro p q W pq hit
  haveₛ⟨r,pr,rq⟩ := through.mp pq
  haveₛ⟨T,tab⟩ := right.2 _ _ _ rq hit
  exact left.2 _ _ _ pr tab

/-- 复合图的任意有限赋值在中间站一次取齐。 -/
theoremₛ ild_blocks_comp_l (sx : Spred_d I c X A R)
    (su : Spred_d I u U C Q) (sy : Spred_d I e Y B S)
    (left : Rg_map_d sx su D ρ V σ j) (right : Rg_map_d su sy V σ E τ g) :
    Rg_map_d sx sy D ρ E τ f := by
  intro l φ pr cl v w vw
  haveₛ⟨r,pairs⟩ := ew_tuple_l fun i =>
    through.mp (vw i)
  exact (left pr cl (w := r) fun i => (pairs i).1).trans (right pr cl (v := r) fun i => (pairs i).2)
end

section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
include k

/-- 严格低级的对象取像与末行上确界均可复合。
后一种情形，先在中间站把界抬到一个来自原站的更大序数。 -/
theoremₛ Ild_grade_d.comp_l (sx : Spred_d I c X A R) (su : Spred_d I u U C Q) (sy : Spred_d I e Y B S)
    (fj : M.IsSetFunctionFromTo I j X U) (map : Spred_s0map_d I u Q e S g su.1 sy.1)
    (comp : Cp0_d X U Y j g f) (os : M.IsOrdinal σ) (ot : M.IsOrdinal τ)
    (left : Ild_grade_d k ω m n θ γ j sx su D ρ V σ)
    (right : Ild_grade_d k ω m n γ β g su sy V σ E τ) :
    Ild_grade_d k ω m n θ β f sx sy D ρ E τ := by
  have fg := map.inject.1
  have move := left.move.comp_l k fj fg comp right.move
  refine ⟨move,ild_blocks_comp_l k fj fg comp sx su sy left.blocks right.blocks,
    fun h => (left.lower h).comp_l k fj fg comp os (right.lower h),fun eq => ?_⟩
  haveₛ⟨lim,first,names⟩ := left.upper eq
  haveₛ⟨_,last,push⟩ := right.upper eq
  refine ⟨lim,?_,?_⟩
  · intro z
    constructor
    · intro zt
      haveₛ⟨b,bs,y,by',zy⟩ := (last _).mp zt
      haveₛ⟨a,ar,r,ar',br⟩ := (first _).mp bs
      chaseₛ [fg] at r as ⟨w,_,rw⟩
      have aw : Rd_entry_d a w f := by chaseₛ [fj,fg,comp.1,comp.2]
      have yw := (map.mem_l k su sy by' rw).mp br
      have wt := (move _ _ aw).1.mp ar
      exact ⟨a,ar,w,aw,(ot.mem wt).transitive _ yw _ zy⟩
    rintro ⟨a,ar,w,aw,zw⟩
    exact ot.transitive _ ((move _ _ aw).1.mp ar) _ zw
  intro p q pq gen
  haveₛ⟨r,pr,rq⟩ := (comp.entry_l (fn0_of_function_l k fj) (fn0_of_function_l k fg)).mp pq
  exact push _ _ rq (names _ _ pr gen)

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在中间模型上重建同号理论行，得到同一次数的复合箭头。 -/
theoremₛ Ild_degree_d.comp_l (hw : M.IsOmega ω) (og : M.IsOrdinal γ) (ob : M.IsOrdinal β)
    (sx : Spred_d I c X A R) (su : Spred_d I u U C Q) (sy : Spred_d I e Y B S)
    (fj : M.IsSetFunctionFromTo I j X U) (map : Spred_s0map_d I u Q e S g su.1 sy.1)
    (comp : Cp0_d X U Y j g f)
    (left : Ild_degree_d k ω m θ γ j sx su) (right : Ild_degree_d k ω m γ β g su sy) :
    Ild_degree_d k ω m θ β f sx sy := by
  intro n D ρ E τ nm lev dst
  haveₛ⟨V,σ,mid⟩ := rth_level_exists_l Z hw og u U n lev.unfold_l.1
  exact (left nm lev mid).comp_l k sx su sy fj map comp (mid.unfold_l.2.1.ordinal_l og)
    (dst.unfold_l.2.1.ordinal_l ob) (right nm mid dst)

end YesMetaZFC.SetTheory.LargeCardinal
