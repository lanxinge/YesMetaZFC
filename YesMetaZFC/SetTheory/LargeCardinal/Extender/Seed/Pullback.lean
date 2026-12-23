import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.SortedSupport

/-! # 支撑重排的源内逆像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e d P a b r A n t q v α m E B s ρ K ℓ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在源层内得到按任意有限位置图代入的逆像。 -/
theoremₛ eo_pull_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : InnerModel.Ja_value_d P α X) (dx : M.mem d X)
    (mw : M.mem m ω) (nw : M.mem n ω) (fq : Fn0_d m n q) (ax : M.mem A X) :
    ∃ B, M.mem B X ∧ Es_pull_d m n d q A B := by
  have src := ja_generated_source_l Z hw oa lx dx
  have wx := src.closed.naturals_l Z hw dx
  have mx := wx _ mw
  have nx := wx _ nw
  have qx := rd_finite_seq_mem_l Z hw src.closed nx mw
    (fn0_function_l k (fq.mono_target_l (src.transitive _ nx)))
  haveₛ⟨E,ex,space⟩ := src.space n nw
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ set! (s m n d q A) ⟪∃ t ∈ A, ⌜cp0_m⌝ₚ(m,n,d,q,s,t)⟫
    delta0 := deltaₛ .existsMem _ (cp0_delta_l ..) }
  let ρ := envₛ[m,n,d,q,A]
  have read s : φ.toUnarySchema.denote ρ s ↔ ∃ t, M.mem t A ∧ Cp0_d m n d q s t := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,cp0_sat_l Z.1]
    rfl
  haveₛ⟨B,bx,cut⟩ := ja_separation_l Z oa lx ex φ ρ (by rowₛ)
  exact ⟨B,bx,fun s => (cut _).trans (and_congr (space s) (read s))⟩

/-- 对同一个赋值，先限制到大支撑再重排得到的列就是小支撑的取值。 -/
theoremₛ eo_pull_eval_l (fq : Fn0_d m n q) (fa : Fn0_d n ℓ a)
    (ab : Cp0_d m n ℓ q a b) (pull : Es_pull_d m n d q A B) (fe : Fn0_d ℓ d e)
    (cs : Cp0_d n ℓ d a e s) (ct : Cp0_d m ℓ d b e t) : M.mem s B ↔ M.mem t A := by
  haveₛ⟨r,cr⟩ := cp0_exists_l k fq cs.1
  obtain rfl := cp0_unique_l Z.1 ab.1 fe (Cp0_d.assoc_l fa fq ab fe cs cr) ct
  exact (pull s).trans ⟨fun ⟨_,v,va,cv⟩ => cp0_unique_l Z.1 fq cs.1 cv cr ▸ va,
    fun ra => ⟨cs.1,r,ra,cr⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
