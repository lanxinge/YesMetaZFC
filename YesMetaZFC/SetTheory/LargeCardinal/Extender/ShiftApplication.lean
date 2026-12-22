import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftRelation

/-! # 未坍塌移位像对函数求值封闭

在目标上知道函数在指定实参处有值。把这个有界事实反射到源上，
在源上选取代表，再将求值等式送回目标。两边都不使用良基性。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s)
    (push : Ew_push_d ω ζ ζ' F F' π s)
    (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω δ ζ' Y F' G' R')
    (target : Ew_source_d k ω δ ζ' Y F') (motion : Ew_motion_d ζ ζ' δ π s G G' L)
include hw ob lx base map dd sub inj push raw out target motion

theoremₛ Ew_motion_d.apply_l (pp : Rd_entry_d p p' L) (qq : Rd_entry_d q q' L)
    (defined : Ew_big_d ω δ ζ' F' (fun e => ∀ x f, Ew_value_d δ ζ' p' e x →
      Ew_value_d δ ζ' q' e f → ∃ y, Rd_entry_d x y f)) :
    ∃ r r', Rd_entry_d r r' L ∧ Ew_big_d ω δ ζ' F' (fun e =>
      ∀ x f y, Ew_value_d δ ζ' p' e x → Ew_value_d δ ζ' q' e f →
        Ew_value_d δ ζ' r' e y → Rd_entry_d x y f) := by
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  let qs : Fin 2 → M.Domain := Fin.cases p' (fun _ => q')
  have old {u v} (uv : Rd_entry_d u v L) := (raw.node u).mp (motion.1.bound_l uv).1
  have new {u v} (uv : Rd_entry_d u v L) := (out.node v).mp (motion.1.bound_l uv).2
  have src : ∀ i, Ew_node_d ω d ζ X (ps i) := Fin.cases (old pp) (fun _ => old qq)
  have dst : ∀ i, Ew_node_d ω δ ζ' Y (qs i) := Fin.cases (new pp) (fun _ => new qq)
  have move : ∀ i, Ew_move_d ζ ζ' δ π s (ps i) (qs i) := Fin.cases (motion.2 pp) (fun _ => motion.2 qq)
  let φ := wc_row_m (.newest : Term 2) (.bound 1)
  have sat (ρ : Env M 2) : Formula.satisfies ρ φ ↔ ∃ y, Rd_entry_d (ρ.bound 0) y (ρ.bound 1) :=
    wc_row_sat_l Z.1 ρ .newest (.bound 1)
  have yes : Ew_true_d ω δ ζ' F' qs φ :=
    defined.mono_l fun _ _ ok η env => (sat η).mpr (ok _ _ (env 0) (env 1))
  have low := (ew_shift_iff_l Z hw ob lx base map dd sub inj push target src dst move
    (φ := φ) (wc_row_delta_l ..) (by simp -implicitDefEqProofs [φ])).mpr yes
  let ψ := rd_entry0_m (.bound 1 : Term 3) .newest (.bound 2)
  have truth (ρ : Env M 3) : Formula.satisfies ρ ψ ↔ Rd_entry_d (ρ.bound 1) (ρ.bound 0) (ρ.bound 2) :=
    rd_entry0_sat_l Z.1 ..
  have hd : ψ.IsDelta0 := rd_entry0_delta_l ..
  have hc : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ]
  rcases ew_witness_l Z hw ob lx (map.inject.1.input_mem_of_pairMember dd) base src hd hc with
    ⟨T,tr,_,no⟩ | ⟨r,nr,found⟩
  · obtain_dep ⟨e,fe,ok,miss⟩ := Ew_big_d.compatible_l Z base hw low no
    obtain ⟨ρ,env⟩ := ew_env_l k src fe
    obtain_dep ⟨y,xy⟩ := (sat ρ).mp (ok ρ env)
    obtain ⟨bounds,bad⟩ := miss ρ env
    exact (bad y (rd_entry_transitive_l tr (bounds 1) xy).2 ((truth (ρ.push y)).mpr xy)).elim
  · obtain_dep ⟨r',_,rr⟩ := motion.1.2.1 r ((raw.node r).mpr nr)
    have high := found.shift_l Z hw ob lx base map dd sub inj push
      (qs := Fin.cases r' qs) (Fin.cases nr src) (Fin.cases (new rr) dst) (Fin.cases (motion.2 rr) move) hd hc
    refine ⟨r,r',rr,Ew_big_d.mono_l high fun _ _ row x f y px qf ry => ?_⟩
    let η : Env M 3 := ⟨Fin.cases y (Fin.cases x (fun _ => f)),fun _ => x⟩
    exact (truth η).mp (row η (Fin.cases ry (Fin.cases px (fun _ => qf))))

end YesMetaZFC.SetTheory.LargeCardinal
