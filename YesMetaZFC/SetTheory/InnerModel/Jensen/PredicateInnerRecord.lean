import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTableDomain
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInnerQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryRecognition

/-! # 一次有界分离取出本级的所有完整记录 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e P a b A t h D p α β B Q W G ρ σ : M.Domain}
variable {θ K z q n w l η : M.Domain}

set_predicate Rth_pack_d / rth_pack_m (Y θ P n D σ w) in M using (Extensional M) :=
  ⟪∃ a ∈ θ, ∃ p ∈ Y, ∃ t ∈ Y, rd_triple0_sat_l(w,a,p,t) ∧
    ∀ z ∈ Y, z ∈ t ↔ Rth_step_query_d(Y,P,n,D,σ,a,p,z)⟫

theoremₛ rth_pack_delta_l {l} (Y θ P n D σ w : Term l) :
    (rth_pack_m Y θ P n D σ w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
    (.forallMem _ (.iff (.mem ..) (rth_step_query_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (ot : M.IsOrdinal θ) (ht : Ra_height_d θ Y)
    (read : ∀ b q z, M.mem b Y → M.mem q Y → M.mem z Y →
      (Rth_at_d P b q z ↔ Ra_mc_row_d k ω e Y b q z))
include Z hw ob ly ot ht read

/-- 在 Y 自身上核验整表。即使第 n 行有缺失，也恰好收集所有已经在 Y 中的表。 -/
theoremₛ rth_pack_l (prev : Rth_preceding_d k ω e Y θ n D σ)
    (level : Rth_level_d k ω e Y θ n G ρ) (w : M.Domain) :
    M.mem w G ↔ M.mem w Y ∧ Rth_pack_d Y θ P n D σ w := by
  have tr := ja_value_trans_l K ly
  have cl := (ja_value_closed_l K ob ly).1
  rw [level.record_l Z]
  constructor
  · rintro ⟨a,p,t,tag,hit⟩
    haveₛ⟨at',py,ty,tab⟩ := (level.entry_l Z hw ot).mp hit
    have ay := ((ht a).mp at').1
    exact ⟨cl .triple a p t ay py ty w (rd_triple_value_l Z.1 tag),a,at',p,py,t,ty,tag,
      fun z zy => prev.query_l Z hw ob ly ot ht read ay py zy tab⟩
  rintro ⟨_,a,at',p,py,t,ty,tag,test⟩
  have ay := ((ht a).mp at').1
  haveₛ⟨Q,tab⟩ := level.table_l Z hw a p
  have sub := tab.bounded_l Z hw cl (ja_nat_subset_l Z hw ly py) (tr _ ay)
  have same : t = Q := by
    apply Z.1.eq_of_same_members
    intro z
    have check zy := (test z zy).trans (prev.query_l Z hw ob ly ot ht read ay py zy tab).symm
    exact ⟨fun h => (check (tr _ ty _ h)).mp h,fun h => (check (sub _ h)).mpr h⟩
  exact ⟨a,p,t,tag,(level.entry_l Z hw ot).mpr ⟨at',py,ty,same.symm ▸ tab⟩⟩

variable (outer : Rti_outer_d X) (yx : M.mem Y X) (px : M.mem P X)
include outer yx px

theoremₛ Rth_preceding_d.record_l (tx : M.mem θ X) (dx : M.mem D X) (sx : M.mem σ X)
    (prev : Rth_preceding_d k ω e Y θ n D σ)
    (level : Rth_level_d k ω e Y θ n G ρ) : M.mem G X := by
  have nx := outer.rud.naturals_l Z hw yx _ level.unfold_l.1
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ set! (w Y θ P n D σ) ⟪⌜rth_pack_m⌝ₚ(Y, θ, P, n, D, σ, w)⟫
    delta0 := deltaₛ rth_pack_delta_l .. }
  let η := envₛ[Y,θ,P,n,D,σ]
  have sat w : φ.toUnarySchema.denote η w ↔ Rth_pack_d Y θ P n D σ w :=
    readₛ rth_pack_sat_l Z.1 ..
  haveₛ⟨W,wx,sep⟩ := outer.sep φ η (by rowₛ) yx
  have eq := Z.1.eq_of_same_members W G fun w => (sep w).trans
    ((and_congr_right fun _ => sat w).trans (rth_pack_l Z hw ob ly ot ht read prev level w).symm)
  exact eq ▸ wx

end YesMetaZFC.SetTheory.InnerModel
