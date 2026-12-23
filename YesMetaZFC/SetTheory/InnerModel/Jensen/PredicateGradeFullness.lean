import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRestriction

/-! # 整表存在与本级投射下界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c d P a A n z D p α η Q T ρ σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 从层内的完整表分离指定的较小截面。 -/
theoremₛ Rth_level_d.restrict_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ot : M.IsOrdinal θ) (wx : M.mem ω X) (lev : Rth_level_d k ω c X θ n D ρ)
    (sx : M.mem σ X) (st : M.mem σ θ) (sub : M.MemberSubset σ d) (line : Rth_at_d D d p Q) :
    ∃ T, M.mem T X ∧ Rth_at_d D σ p T := by
  haveₛ⟨_,px,qx,high⟩ := (lev.entry_l Z hw ot).mp line
  haveₛ⟨T,low⟩ := lev.table_l Z hw σ p
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (z ω a) ⟪⌜rth_scope_m⌝ₚ(ω,a,z)⟫
    delta0 := deltaₛ rth_scope_delta_l .. }
  let η := envₛ[ω,σ]
  have sat z : φ.toUnarySchema.denote η z ↔ Rth_scope_d ω σ z := readₛ rth_scope_sat_l Z.1 ..
  haveₛ⟨P,tx,cut⟩ := ja_separation_l Z oa lx qx φ η (by rowₛ)
  have eq := Z.1.eq_of_same_members P T fun z => (cut z).trans
    ((and_congr Iff.rfl (sat z)).trans (low.restrict_l Z hw ot sub high).symm)
  have inside := eq ▸ tx
  exact ⟨T,inside,(lev.entry_l Z hw ot).mpr ⟨st,px,inside,low⟩⟩

/-- 在给定界有全部表时，该界严格小于本行投射。若投射更低，
对大表按投射的合法查询范围作一次分离即可恢复缺表。 -/
theoremₛ Rth_level_d.above_full_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D σ) (dt : M.mem d θ)
    (full : Rth_full_d X D d) : M.mem d σ := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have od := ot.mem dt
  have pr := lev.unfold_l.2.1
  rcases KP.ordinal_trichotomy_l k od (pr.ordinal_l ot) with eq | lt | gt
  · subst d
    rcases pr.1 with rfl | ⟨_,bad⟩
    · exact (KP.mem_irrefl_d k _ dt).elim
    exact (bad full).elim
  · exact lt
  have st := ot.transitive _ dt _ gt
  have sx := ((ht _).mp st).1
  rcases pr.1 with eq | ⟨_,bad⟩
  · exact (KP.mem_irrefl_d k θ (eq ▸ st)).elim
  apply False.elim
  apply bad
  intro p px
  haveₛ⟨_,_,line⟩ := full _ px
  exact lev.restrict_l Z hw oa lx ot wx sx st (od.transitive _ gt) line

end YesMetaZFC.SetTheory.InnerModel
