import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Coherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountablePositions

/-! # 单种子支撑族的可数共同赋值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S d g P i a A V n t h H F p B J Q T U : M.Domain}
variable {ρ σ τ ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include CM in
/-- 对每一行选一份支撑和一个正集。先把可数个支撑取并，再在
可数交给出的同一递增列中放置全部坐标，重复出现的位置自动相同。 -/
theoremₛ Eo_family_d.realize_l (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (sample : Nm_sample_d I ω d U) (fam : Eo_family_d k ω d ℓ X U F)
    (Q : M.Domain) (big : ∀ i, M.mem i ω → Ew_big_d ω d ℓ F (fun e => Rd_entry_d i e Q)) :
    ∃ e, Fn0_d ℓ d e ∧ ∀ i, M.mem i ω → Rd_entry_d i e Q := by
  haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw ℓ
  let φ : BinarySchema 4 := {code := closedₛ set! (a i d ℓ U Q)
    ⟪∃ H ∈ U, ∀ e, ⌜eo_on_m⌝ₚ(d,ℓ,H,a,e) → ⌜rd_entry0_m⌝ₚ(i,e,Q)⟫}
  let ρ := envₛ[d,ℓ,U,Q]
  have read i a : φ.denote ρ i a ↔
      ∃ H, M.mem H U ∧ ∀ e, Eo_on_d d ℓ H a e → Rd_entry_d i e Q := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff,eo_on_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨A,fa,pick⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := S) (by
    intro i iw
    haveₛ⟨n,a,V,P,nw,inj,av,pv,ok⟩ := big i iw
    haveₛ⟨_,_,H,hu,hit⟩ := (fam.read nw inj.1 av P).mp pv
    refine ⟨a,(seq a).mpr ⟨n,nw,fn0_function_l k inj.1⟩,(read i a).mpr ⟨H,hu,?_⟩⟩
    intro e p
    haveₛ⟨t,ct⟩ := cp0_exists_l k inj.1 p.1
    exact ok e p.1 t ct (hit e p t ct))
  let ψ : BinarySchema 4 := {code := closedₛ set! (H i d ℓ A Q)
    ⟪∃ a, ⌜rd_entry0_m⌝ₚ(i,a,A) ∧ ∀ e, ⌜eo_on_m⌝ₚ(d,ℓ,H,a,e) → ⌜rd_entry0_m⌝ₚ(i,e,Q)⟫}
  let σ := envₛ[d,ℓ,A,Q]
  have test i H : ψ.denote σ i H ↔
      ∃ a, Rd_entry_d i a A ∧ ∀ e, Eo_on_d d ℓ H a e → Rd_entry_d i e Q := by
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_imp_iff,eo_on_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨B,fb,choice⟩ := ZFC.uniformize_formula_l I CM ψ σ (X := ω) (Y := U) (by
    intro i iw
    haveₛ⟨a,_,ia⟩ := fa.2.2 _ iw
    haveₛ⟨H,hu,ok⟩ := (read _ _).mp (pick _ _ ia)
    exact ⟨H,hu,(test _ _).mpr ⟨a,ia,ok⟩⟩)
  haveₛ⟨T,sub,size,cover⟩ := ew_used_l Z hw seq (fn0_of_function_l k fa)
  haveₛ⟨J,τ,g,jd,card,wt,fg,inc,meet⟩ := sample _ (fn0_of_function_l k fb)
  haveₛ⟨e,fe,on⟩ := eo_placement_l CM ol sub size jd card wt fg inc
  refine ⟨e,fe,fun i iw => ?_⟩
  haveₛ⟨H,_,ih⟩ := fb.2.2 _ iw
  haveₛ⟨a,ia,ok⟩ := (test _ _).mp (choice _ _ ih)
  exact ok _ ((on _ (fun _ _ h => cover _ _ _ _ ia h)).mono_l (meet _ _ ih))

end YesMetaZFC.SetTheory.LargeCardinal
