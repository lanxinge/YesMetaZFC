import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedRigidity
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFork

/-! # 超幂的最小序数支撑和复合图的分解

生成元的向下闭包足以生成目标，且包含于任何能生成目标的序数段。
后段图固定这个支撑时，比较两份分解只需读取较小支撑上的测度。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d d' γ f f' g x y a b δ n h D F F' χ μ : M.Domain}
variable {L U W L' : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 临界点在初等图下被移动。低坐标与 d 值函数在这些坐标处的值却都被固定。 -/
theoremₛ Wd_crit_d.generator_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (cl : Rd_closed_d X)
    (map : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d b) :
    Eg_generator_d ω X j d d := by
  rintro ⟨n,nw,a,inj,f,_,⟨D,space,fn⟩,g,fg,ad⟩
  have aa := map.fixed_tuple_l Z hw tx cl crit.source crit.fixed nw inj.1
  haveₛ⟨x,xd,ax⟩ := fn.2.1 a ((space a).mpr inj.1)
  have single := ra_unival_iff_l.mp (map.unival_l k fg
    (ra_unival_iff_l.mpr (fun {_ _ _} => (fn0_function_l k fn).1.2 _ _ _)))
  have ax' : Rd_entry_d a x g := by
    transferₛ from ax via map.delta using [aa,crit.fixed _ xd,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact KP.mem_irrefl_d k d (single ax' ad ▸ xd)

/-- 所有生成元的向下闭包。临界点本身也占一个坐标。 -/
structure Eg_support_d (ω X j d L χ : M.Domain) : Prop where
  ordinal : M.IsOrdinal χ
  sub : M.MemberSubset χ L
  critical : M.mem d χ
  read : ∀ x, M.mem x χ ↔ ∃ γ, M.mem γ L ∧ Eg_generator_d ω X j d γ ∧ (M.mem x γ ∨ x = γ)

/-- 正次数图的目标未必由普通函数生成，生成元的向下闭包仍包含临界点。 -/
theoremₛ Wd_crit_d.support_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (cl : Rd_closed_d X)
    (map : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d b) (ol : M.IsOrdinal L)
    (dl : M.mem d L) : ∃ χ, Eg_support_d ω X j d L χ := by
  letₛ χ := ⟪x ∈ L | ∃ γ ∈ L, Eg_generator_d(ω,X,j,d,γ) ∧ (x ∈ γ ∨ x = γ)⟫ with cut
  have sub : M.MemberSubset χ L := fun _ e => ((cut _).mp e).1
  have read x : M.mem x χ ↔ ∃ γ, M.mem γ L ∧ Eg_generator_d ω X j d γ ∧ (M.mem x γ ∨ x = γ) := by
    refine (cut x).trans (and_iff_right_of_imp ?_)
    rintro ⟨γ,gl,_,xg | rfl⟩
    · exact ol.transitive _ gl _ xg
    · exact gl
  have high x (xl : M.mem x L) (gen : Eg_generator_d ω X j d x) :=
    (read x).mpr ⟨x,xl,gen,.inr rfl⟩
  have dc := high d dl (crit.generator_l Z hw tx cl map)
  refine ⟨χ,⟨ol.of_transitive_subset sub ?_,sub,dc,read⟩⟩
  intro x xc y yx
  haveₛ⟨γ,gl,gen,le⟩ := (read x).mp xc
  refine (read y).mpr ⟨γ,gl,gen,.inl ?_⟩
  rcases le with xg | rfl
  · exact (ol.mem gl).transitive _ xg _ yx
  · exact yx

theoremₛ Eg_edge_d.support_l (hw) (edge : Eg_edge_d k ω X Y j d L F) :
    ∃ χ, Eg_support_d ω X j d L χ ∧ Eg_hull_d ω X j d χ Y := by
  haveₛ⟨_,crit,_⟩ := edge.critical
  haveₛ⟨χ,supp⟩ := crit.support_l Z hw edge.src.transitive edge.src.closed edge.map edge.length edge.above
  exact ⟨χ,supp,edge.reduce_l Z hw supp.sub fun x xl gen => (supp.read x).mpr ⟨x,xl,gen,.inr rfl⟩⟩

/-- 有限支撑表示给出反向界。任何能生成整个目标的序数段都包含 χ。 -/
theoremₛ Eg_support_d.least_l (hw) (edge) (supp : Eg_support_d ω X j d L χ)
    (ord : M.IsOrdinal δ) (hull : Eg_hull_d ω X j d δ Y) : M.MemberSubset χ δ := by
  intro x xc
  haveₛ⟨γ,gl,gen,le⟩ := (supp.read x).mp xc
  suffices gd : M.mem γ δ by
    rcases le with xg | rfl
    · exact ord.transitive _ gd _ xg
    · exact gd
  apply Classical.byContradiction
  intro no
  have og := edge.length.mem gl
  have sub : M.MemberSubset δ γ := by
    rcases KP.ordinal_trichotomy_l k ord og with rfl | dg | gd
    · exact fun _ h => h
    · exact og.transitive _ dg
    · exact (no gd).elim
  haveₛ⟨_,crit,lb⟩ := edge.critical
  haveₛ⟨n,nw,a,inj,val⟩ := (hull.read γ).mp (edge.hull.low _ gl)
  have fn := (co_inj0_iff_l k).mp inj
  have rep : Eg_span_d ω X j d γ γ :=
    ⟨n,nw,a,(co_inj0_iff_l k).mpr ⟨fn.1.mono_target_l I sub,fn.2⟩,val⟩
  exact rep.not_generator_l Z hw edge.src edge.map crit (lb _ gl) gen

end

section
/-- 复合图的分解。后段固定第一步的最小支撑。 -/
structure Eg_factor_d (k : M.Models KP) (ω X U Y j d L F f g χ : M.Domain) : Prop where
  edge : Eg_edge_d k ω X U j d L F
  support : Eg_support_d ω X j d L χ
  next : Ra_delta_map_d k U Y f
  comp : Cp0_d X U Y j f g
  fixed : ∀ x, M.mem x χ → Rd_entry_d x x f

/-- 两行在较小支撑上测量相同。每个测试只须属于共同的源。 -/
def Eg_compatible_d (ω X χ δ F F' : M.Domain) : Prop :=
  ∃ μ, (μ = χ ∨ μ = δ) ∧ M.MemberSubset μ χ ∧ M.MemberSubset μ δ ∧
    ∀ n, M.mem n ω → ∀ a, Co_inj0_d n μ a → ∀ x, M.mem x X →
      (Eg_hit_d F a x ↔ Eg_hit_d F' a x)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {j' : M.Domain}
variable (left : Eg_factor_d k ω X U Y j d L F f g χ)
include left

theoremₛ Eg_factor_d.fixed_crit_l (x : M.Domain) (le : M.mem x d ∨ x = d) :
    Rd_entry_d x x f := by
  apply left.fixed
  rcases le with lt | rfl
  · exact left.support.ordinal.transitive _ left.support.critical _ lt
  · exact left.support.critical

theoremₛ Eg_factor_d.compatible_l (hw : M.IsOmega ω) (right : Eg_factor_d k ω X W Y j' d' L' F' f' g δ) :
    d = d' ∧ Eg_compatible_d ω X χ δ F F' := by
  have bound : ∃ μ, (μ = χ ∨ μ = δ) ∧ M.MemberSubset μ χ ∧ M.MemberSubset μ δ := by
    rcases KP.ordinal_trichotomy_l k left.support.ordinal right.support.ordinal with rfl | lt | gt
    · exact ⟨_,.inl rfl,fun _ h => h,fun _ h => h⟩
    · exact ⟨χ,.inl rfl,fun _ h => h,right.support.ordinal.transitive _ lt⟩
    · exact ⟨δ,.inr rfl,left.support.ordinal.transitive _ gt,fun _ h => h⟩
  haveₛ⟨μ,eq,sub,sub'⟩ := bound
  obtain ⟨same,tests⟩ := left.edge.fork_l Z left.next left.comp hw right.edge right.next
    right.comp (left.fixed_crit_l Z) (right.fixed_crit_l Z)
    (χ := μ) (fun _ h => left.support.sub _ (sub _ h))
    (fun _ h => right.support.sub _ (sub' _ h))
    fun _ h => ⟨left.fixed _ (sub _ h),right.fixed _ (sub' _ h)⟩
  exact ⟨same,μ,eq,sub,sub',tests⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
