import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorSupport

/-! # 含临界点后继的自然长度与截点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e j d x y b r z t h u v w K : M.Domain}

/-- 将支撑截到 r 后的自然长度，计入临界点后继 b。
只读取原图中位于 r 以前的生成元。 -/
set_predicate Eg_natural_d / eg_natural_m (ω X j d b r w) in M using (Extensional M) :=
  ⟪∀ x, x ∈ w ↔ x ∈ b ∨ ∃ y ∈ r, Eg_generator_d(ω,X,j,d,y) ∧
    (x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 自然长度本身是截点。截短到它不会进一步降低生成界。 -/
theoremₛ eg_natural_l (ob : M.IsOrdinal b) (ord : M.IsOrdinal r)
    (br : M.MemberSubset b r) (ω X j d : M.Domain) :
    ∃ w, Eg_natural_d ω X j d b r w ∧ M.IsOrdinal w ∧ M.MemberSubset b w ∧
      M.MemberSubset w r ∧ Eg_bound_d ω X j d r w ∧ Eg_natural_d ω X j d b w w := by
  letₛ w := ⟪x ∈ r | x ∈ b ∨ ∃ y ∈ r, Eg_generator_d(ω,X,j,d,y) ∧
    (x ∈ y ∨ x = y)⟫ with cut
  have sub : M.MemberSubset w r := fun x h => ((cut x).mp h).1
  have read : Eg_natural_d ω X j d b r w := by
    refine fun x => (cut x).trans (and_iff_right_of_imp ?_)
    rintro (xb | ⟨y,yr,_,xy | rfl⟩)
    · exact br _ xb
    · exact ord.transitive _ yr _ xy
    exact yr
  have high : Eg_bound_d ω X j d r w :=
    fun y yr gen => (read _).mpr (.inr ⟨y,yr,gen,.inr rfl⟩)
  refine ⟨w,read,ord.of_transitive_subset sub ?_,fun _ h => (read _).mpr (.inl h),sub,high,?_⟩
  · intro x xw z zx
    apply (read z).mpr
    rcases (read x).mp xw with xb | ⟨y,yr,gen,xy | rfl⟩
    · exact .inl (ob.transitive _ xb _ zx)
    · exact .inr ⟨y,yr,gen,.inl ((ord.mem yr).transitive _ xy _ zx)⟩
    exact .inr ⟨x,yr,gen,.inl zx⟩
  intro x
  exact (read x).trans (or_congr Iff.rfl (exists_congr fun y =>
    ⟨fun h => ⟨high _ h.1 h.2.1,h.2⟩,fun h => ⟨sub _ h.1,h.2⟩⟩))

omit Z in
theoremₛ Eg_natural_d.unique_l (e : Extensional M)
    (u : Eg_natural_d ω X j d b r v) (t : Eg_natural_d ω X j d b r w) : v = w :=
  e.eq_of_same_members _ _ fun x => (u x).trans (t x).symm

end YesMetaZFC.SetTheory.LargeCardinal
