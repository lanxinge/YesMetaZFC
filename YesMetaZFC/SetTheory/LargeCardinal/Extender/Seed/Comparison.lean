import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Compatible

/-! # 单种子超幂中两项的同时比较
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R d P i x y a r n h H F q p v w α η J : M.Domain}
variable {s U G ρ K ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X) (dx : M.mem d X)
    (base : Eo_seed_d I ω d X U) (fam : Eo_family_d k ω d ℓ X U F)
    (raw : Ew_raw_d ω d ℓ X X F G R) (col : Wc_map_d G R Y J)
include CM hw ol oa lx dx base fam raw col

/-- 同一赋值同时读出相等与隶属，可为该赋值另行指定正集和支撑。 -/
theoremₛ Eo_family_d.compare_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J)
    (hu : M.mem H U) (nw : M.mem n ω) (fa : Fn0_d n ℓ a) :
    ∃ e v w, Eo_on_d d ℓ H a e ∧ Ew_value_d d ℓ p e v ∧ Ew_value_d d ℓ q e w ∧
      (x = y ↔ v = w) ∧ (M.mem x y ↔ M.mem v w) := by
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  let η := envₛ[x,y]
  have val : ∀ i, Rd_entry_d (ps i) (η.bound i) J := by rowₛ
  have nodes i := (raw.node _).mp (col.function.bound_l (val i)).1
  have eq := raw.agree_l Z hw oa lx dx fam.source col val (φ := set! (v w) ⟪v = w⟫)
    (.atom ..) (by closedₛ)
  have mem := raw.agree_l Z hw oa lx dx fam.source col val (φ := set! (v w) ⟪v ∈ w⟫)
    (.mem ..) (by closedₛ)
  haveₛ⟨e,h,r,s⟩ := fam.along_l CM hw ol base (Ew_big_d.and_l Z fam.source hw eq mem) hu nw fa
  haveₛ⟨ρ,env⟩ := ew_env_l k nodes h.1
  refine ⟨e,ρ.bound 0,ρ.bound 1,h,env 0,env 1,?_,s ρ env⟩
  have same := r ρ env
  rw [Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1] at same
  exact same

end YesMetaZFC.SetTheory.LargeCardinal
