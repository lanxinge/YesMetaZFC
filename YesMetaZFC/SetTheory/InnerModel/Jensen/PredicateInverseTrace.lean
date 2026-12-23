import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 沿有界初等图取回逐点像上的迹
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y j f g P i x y A V z h D D' α β E E' B T W i' : M.Domain}
variable {K : M.Domain}

/-- 任意目标集合在 D 的逐点像上的迹都能在源内取回。 -/
def Ra_trace_d (X Y j D : M.Domain) : Prop :=
  ∀ T, M.mem T Y → ∃ W, M.mem W X ∧
    ∀ x y, M.mem x D → Rd_entry_d x y j → (M.mem x W ↔ M.mem y T)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把迹沿源内的满射从定义域推到值域。允许多个编号给出同一个值。 -/
theoremₛ Ra_trace_d.image_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y) (map : Ra_delta_map_d k X Y j)
    (trace : Ra_trace_d X Y j D) (dx : M.mem D X) (ex : M.mem E X) (fx : M.mem f X)
    (fn : Fn0_d D E f) (onto : ∀ x, M.mem x E → ∃ i, Rd_entry_d i x f) :
    Ra_trace_d X Y j E := by
  haveₛ⟨D',dy,dd⟩ := map.inject.1.2.2 _ dx
  haveₛ⟨E',_,ee⟩ := map.inject.1.2.2 _ ex
  haveₛ⟨g,gy,fg⟩ := map.inject.1.2.2 _ fx
  have out : Fn0_d D' E' g := by
    transferₛ from fn via map.delta using [dd,ee,fg,fn0_delta_l] reading fn0_sat_l
  intro T ty
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (i T g) ⟪∃ y ∈ T, ⌜rd_entry0_m⌝ₚ(i,y,g)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  haveₛ⟨V,vy,read⟩ := ja_separation_l Z ob ly dy φ envₛ[T,g] (by rowₛ)
  have pre i : M.mem i V ↔ M.mem i D' ∧ ∃ y, M.mem y T ∧ Rd_entry_d i y g := by
    refine (read _).trans (and_congr Iff.rfl ?_)
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨P,px,back⟩ := trace V vy
  have eq {x y i} (xy : Rd_entry_d x y j) (ix : Rd_entry_d i x f) : M.mem i P ↔ M.mem y T := by
    have id' := (fn.bound_l ix).1
    haveₛ⟨i',_,ii⟩ := map.inject.1.2.2 _ (ja_value_trans_l K lx _ dx _ id')
    have iy : Rd_entry_d i' y g := by
      transferₛ from ix via map.delta using [ii,xy,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
    refine (back _ _ id' ii).trans ((pre _).trans ⟨?_,fun yt => ⟨(out.bound_l iy).1,y,yt,iy⟩⟩)
    rintro ⟨_,z,zt,iz⟩
    exact (fn0_function_l k out).1.2 _ _ _ iz iy ▸ zt
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ set! (x P f) ⟪∃ i ∈ P, ⌜rd_entry0_m⌝ₚ(i,x,f)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  haveₛ⟨W,wx,cut⟩ := ja_separation_l Z oa lx ex ψ envₛ[P,f] (by rowₛ)
  refine ⟨W,wx,fun x y xe xy => (cut _).trans ((and_iff_right xe).trans ?_)⟩
  have yes : ψ.toUnarySchema.denote envₛ[P,f] x ↔ ∃ i, M.mem i P ∧ Rd_entry_d i x f := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨i,ix⟩ := onto _ xe
  exact yes.trans ⟨fun ⟨_,hit,key⟩ => (eq xy key).mp hit,fun h => ⟨i,(eq xy ix).mpr h,ix⟩⟩

end YesMetaZFC.SetTheory.InnerModel
