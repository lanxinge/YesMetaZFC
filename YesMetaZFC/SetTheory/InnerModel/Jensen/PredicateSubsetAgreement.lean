import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration

/-! # 小集的子集由序数子集确定
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ Y X V U a b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 每个元素都有可在层内由 κ 枚举的传递容器。 -/
def Ra_enumerable_d (κ Y : M.Domain) : Prop :=
  ∀ x, M.mem x Y → ∃ T f, M.mem T Y ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.mem f Y ∧
    Fn0_d κ T f ∧ ∀ y, M.mem y T → ∃ i, Rd_entry_d i y f

structure Ra_agree_d (κ Y X : M.Domain) : Prop where
  index : M.mem κ Y
  sub : M.MemberSubset Y X
  small : Ra_enumerable_d κ Y
  power : ∀ R, M.mem R X → M.MemberSubset R κ → M.mem R Y

namespace Ra_agree_d
variable (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y)
  (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (h : Ra_agree_d κ Y X)
include Z ob ly oa lx h

/-- 拉回到 κ 上分离，再沿原枚举推出。无须在任一层内形成幂集。 -/
theoremₛ subset_l {B R} (by' : M.mem B Y) (rx : M.mem R X) (rb : M.MemberSubset R B) :
    M.mem R Y := by
  obtain_dep ⟨T, f, _, tr, bt, fy, fn, onto⟩ := h.small B by'
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => f), fun _ => R⟩
  have read i : φ.denote ρ i ↔ ∃ z, M.mem z R ∧ Rd_entry_d i z f := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨S, sx, sep⟩ := ja_separation_l Z oa lx (h.sub κ h.index) φ ρ
    (Fin.cases rx (fun _ => h.sub f fy))
  have sy := h.power S sx (fun i si => ((sep i).mp si).1)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases S (fun _ => f), fun _ => S⟩
  have dec x : ψ.denote η x ↔ ∃ i, M.mem i S ∧ Rd_entry_d i x f := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨E, ey, back⟩ := ja_separation_l Z ob ly by' ψ η (Fin.cases sy (fun _ => fy))
  have eq : E = R := by
    apply Z.1.eq_of_same_members
    intro x
    rw [back, dec]
    constructor
    · rintro ⟨_, i, si, ix⟩
      obtain_dep ⟨z, zr, iz⟩ := (read i).mp ((sep i).mp si).2
      exact (fn0_function_l k fn).1.2 i z x iz ix ▸ zr
    · intro xr
      obtain_dep ⟨i, ix⟩ := onto x (tr B bt x (rb x xr))
      exact ⟨rb x xr, i, (sep i).mpr ⟨(fn.bound_l ix).1, (read i).mpr ⟨x, xr, ix⟩⟩, ix⟩
  exact eq ▸ ey

end Ra_agree_d

end YesMetaZFC.SetTheory.InnerModel
