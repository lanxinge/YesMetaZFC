import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionSubsets
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 反射检验决定整个不可达秩层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω d f g x y a δ A V h H D β μ C T ρ θ : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tower : Ek_tower_d ω δ C)
include Z tower

/-- 每件对象分别有一个小传递集作容器。用最小序数界统一编号，
正则性遂把任意一个小族同时放入某个实际的后继层。 -/
theoremₛ Ek_tower_d.bound_l (reg : M.IsRegularCardinal I δ)
    (md : M.mem μ δ) (size : M.CardinalLessOrEqual I A μ) (sub : M.MemberSubset A C) :
    ∃ d θ H, Ek_level_d ω C d θ H ∧ M.MemberSubset A H := by
  let φ : BinarySchema 2 := {code := closedₛ set! (d x δ C)
    ⟪d ∈ δ ∧ ⌜ra_hered_m⌝ₚ(d,C,x)⟫}
  let ρ := envₛ[δ,C]
  have read x d : φ.denote ρ x d ↔ M.mem d δ ∧ Ra_hered_d d C x := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ra_hered_sat_l Z.1]
    rfl
  haveₛ⟨f,fn,sel⟩ := ZF.ordinal_uniformize_l Z φ ρ (D := A) tower.limit.1 (by
    intro x xa
    haveₛ⟨d,_,_,level,xh⟩ := tower.cover _ (sub _ xa)
    have dd := (tower.height _).mpr ⟨level.index.1,level.index.2.1⟩
    exact ⟨d,(read _ _).mpr ⟨dd,(level.hereditary _).mp xh⟩⟩)
    (fun _ _ _ h => ((read _ _).mp h).1)
  haveₛ⟨β,bd,fb⟩ := ZF.ord_range_bound_l I Z reg md size (fn0_function_l k fn)
  haveₛ⟨d,θ,H,level,lt,_⟩ := tower.above_l k bd
  refine ⟨d,θ,H,level,?_⟩
  intro x xa
  haveₛ⟨a,ab,fx⟩ := fb.2.2 x xa
  haveₛ⟨_,T,tc,tr,xt,g,gc,idx⟩ := (read x a).mp (sel _ _ fx)
  have ad := level.index.2.1.transitive _ lt _ ab
  have inj := (co_inj0_iff_l k).mp idx
  exact (level.hereditary _).mpr ⟨T,tc,tr,xt,g,gc,(co_inj0_iff_l k).mpr
    ⟨inj.1.mono_target_l I (level.index.2.1.transitive _ ad),inj.2⟩⟩

/-- 若没有有限列反例，载体精确等于 Hδ。取传递闭包中未收录的最小成员，
它的全部成员已经在载体中，且能被上面的统一界放入一个层。 -/
theoremₛ Ek_tower_d.hereditary_l (reg : M.IsRegularCardinal I δ) :
    H_d I δ C ∨ Ek_failure_d ω δ C := by
  by_cases bad : Ek_failure_d ω δ C
  · exact .inr bad
  left
  intro x
  constructor
  · intro xc
    haveₛ⟨d,_,_,level,xh⟩ := tower.cover _ xc
    haveₛ⟨T,_,tr,xt,f,_,idx⟩ := (level.hereditary _).mp xh
    exact ZF.hmem_of_transitive_l I Z tr xt
      ((tower.height _).mpr ⟨level.index.1,level.index.2.1⟩) ⟨f,(co_inj0_iff_l k).mp idx⟩
  rintro ⟨T,μ,tc,md,f,inj⟩
  apply Classical.byContradiction
  intro miss
  obtainₛ D,read := ⟪y ∈ T | y ∉ C⟫
  haveₛ⟨y,yd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨x,(read x).mpr ⟨tc.2.1,miss⟩⟩
  haveₛ⟨yt,no⟩ := (read _).mp yd
  have sub := tc.1 _ yt
  have low : M.MemberSubset y C := fun a ay => Classical.byContradiction fun h =>
    min _ ((read _).mpr ⟨sub _ ay,h⟩) ay
  obtainₛ _,inc := ⟪y ↪ T⟫ using I via sub
  haveₛ⟨_,_,_,level,yh⟩ := tower.bound_l Z reg md (ZF.exists_compositionInjection Z I inc inj) low
  exact no ((tower.subsets_l Z level.mem yh).resolve_right bad)
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 可数赋值检验还未用到。仅用有限元截面就得到不可达性和整个秩段。 -/
theoremₛ Ek_tower_d.rank_l (tower : Ek_tower_d ω δ C) :
    Ek_failure_d ω δ C ∨ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧
      M.IsStrongLimitCardinal I δ ∧ V_d I δ C := by
  rcases tower.inaccessible_l Z with bad | ⟨wd,reg,strong⟩
  · exact .inl bad
  rcases tower.hereditary_l Z reg with hc | bad
  · haveₛ⟨V,rank⟩ := ZF.v_exists_l I Z tower.limit.1
    have hv := ZFC.inaccessible_hereditary_l I CM tower.omega wd reg strong rank
    exact .inr ⟨wd,reg,strong,h_unique_l I Z.1 hv hc ▸ rank⟩
  exact .inl bad

end YesMetaZFC.SetTheory.LargeCardinal
