import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportExistence

/-! # 有限支撑零次商的有界 Łoś 定理

源层只需是实际的谓词 Jensen 层。选择发生在包含有限多个代表函数
的较低传递集合上，不需要源层满足收集公理。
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
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable {l : Nat} {ps : Fin l → M.Domain} {η : Env M l} {φ ψ : Formula 1 l}
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col

theoremₛ Ew_raw_d.agree_l (val : ∀ i, Rd_entry_d (ps i) (η.bound i) J)
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) : Ew_agree_d ω d ζ F ps η φ := by
  induction hd with
  | falsum | truth => exact base.all_l Z hw fun _ _ _ _ => Iff.rfl
  | mem s t =>
    obtain ⟨i,rfl⟩ := rt_term_l s hc.1
    obtain ⟨j,rfl⟩ := rt_term_l t hc.2
    have nodes l := (raw.node _).mp (col.function.bound_l (val l)).1
    exact ew_binary_l Z hw ob lx dx base nodes (.mem ..) hc i j M.mem (fun _ => Iff.rfl)
      ((raw.member_l Z hw ob lx dx base col (val i) (val j)).trans (ew_cmp_iff_l false))
  | atom r hr ts =>
    obtain ⟨i,hi⟩ := rt_term_l (ts 0) (hc 0)
    obtain ⟨j,hj⟩ := rt_term_l (ts 1) (hc 1)
    have nodes l := (raw.node _).mp (col.function.bound_l (val l)).1
    cases r with
    | extensionalEq =>
      refine ew_binary_l Z hw ob lx dx base nodes (.atom ..) hc i j Eq ?_
        ((raw.equal_l Z hw ob lx dx base col (val i) (val j)).trans (ew_cmp_iff_l true))
      intro ρ
      rw [Formula.satisfies_atom_extensionalEq_iff,hi,hj]
      change (∀ z, M.mem z (ρ.bound i) ↔ M.mem z (ρ.bound j)) ↔ ρ.bound i = ρ.bound j
      exact ⟨Z.1.eq_of_same_members _ _,fun e => e ▸ fun _ => Iff.rfl⟩
    | subset =>
      refine ew_binary_l Z hw ob lx dx base nodes (.atom ..) hc i j M.MemberSubset ?_
        (raw.subset_l Z hw ob lx dx base col (val i) (val j))
      intro ρ
      rw [Formula.satisfies_atom_subset_iff,hi,hj]
      rfl
  | neg _ ih => exact (ih val hc).neg_l
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    refine (Ew_big_d.and_l Z base hw (ih val hc.1) (jh val hc.2)).mono_l fun _ _ both ρ env => ?_
    first
    | exact and_congr (both.1 ρ env) (both.2 ρ env)
    | exact or_congr (both.1 ρ env) (both.2 ρ env)
    | exact imp_congr (both.1 ρ env) (both.2 ρ env)
    | exact iff_congr (both.1 ρ env) (both.2 ρ env)
  | existsMem s h ih =>
    obtain ⟨hs,cb⟩ := (Formula.existsMem_freeClosed s _).mp hc
    obtain ⟨i,rfl⟩ := rt_term_l s hs
    exact raw.exists_l Z hw ob lx dx base col val i h cb fun _ _ qx => ih (Fin.cases qx val) cb
  | forallMem s h ih =>
    obtain ⟨hs,cb⟩ := (Formula.forallMem_freeClosed s _).mp hc
    obtain ⟨i,rfl⟩ := rt_term_l s hs
    have counter := raw.exists_l Z hw ob lx dx base col val i (.neg h) cb
      fun _ _ qx => (ih (Fin.cases qx val) cb).neg_l
    refine Ew_big_d.mono_l counter fun _ _ neg ρ env => ?_
    have eq := not_congr (neg ρ env)
    simpa only [Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_neg_iff,not_exists,not_and,Classical.not_not] using eq

theoremₛ Ew_raw_d.los_l (val : ∀ i, Rd_entry_d (ps i) (η.bound i) J)
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    Formula.satisfies η φ ↔ Ew_true_d ω d ζ F ps φ :=
  (raw.agree_l Z hw ob lx dx base col val hd hc).truth_l Z hw base
    (fun i => (raw.node _).mp (col.function.bound_l (val i)).1)

end YesMetaZFC.SetTheory.LargeCardinal
