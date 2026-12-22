import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDecision

/-! # 有界存在量词的逐点判据

正向把坍塌像中的解取回一个名字。反向在源层中选择解的代表函数，
再由坍塌的隶属判据恢复量词界。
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

theoremₛ Ew_raw_d.exists_l (val : ∀ i, Rd_entry_d (ps i) (η.bound i) J) (i : Fin l)
    {φ : Formula 1 (l+1)} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (body : ∀ q x, Rd_entry_d q x J → Ew_agree_d ω d ζ F (Fin.cases q ps) (η.push x) φ) :
    Ew_agree_d ω d ζ F ps η (Formula.existsMem (.bound i) φ) := by
  have node {p x} (px : Rd_entry_d p x J) := (raw.node p).mp (col.function.bound_l px).1
  have nodes j := node (val j)
  have read (ρ : Env M l) : Formula.satisfies ρ (Formula.existsMem (.bound i) φ) ↔
      ∃ x, M.mem x (ρ.bound i) ∧ Formula.satisfies (ρ.push x) φ :=
    Formula.satisfies_existsMem_iff ..
  by_cases hit : Formula.satisfies η (Formula.existsMem (.bound i) φ)
  · obtain_dep ⟨x,xi,sat⟩ := (read η).mp hit
    obtain_dep ⟨q,_,qx⟩ := col.onto x (col.transitive _ (col.function.bound_l (val i)).2 _ xi)
    have mem := (ew_cmp_iff_l false).mp ((raw.member_l Z hw ob lx dx base col qx (val i)).mp xi)
    refine (mem.and_l Z base hw (body q x qx)).mono_l fun e fe both ρ env => ⟨?_,fun _ => hit⟩
    obtain_dep ⟨y,_,qy,_⟩ := (node qx).value_l k fe
    exact fun _ => (read ρ).mpr ⟨y,both.1 _ _ qy (env i),(both.2 _ (env.push_l qy)).mp sat⟩
  let ψ : Formula 1 (l+1) := .conj (.mem .newest (.bound i.succ)) φ
  have split (ρ : Env M l) (x : M.Domain) :
      Formula.satisfies (ρ.push x) ψ ↔ M.mem x (ρ.bound i) ∧ Formula.satisfies (ρ.push x) φ := Iff.rfl
  rcases ew_witness_l Z hw ob lx dx base nodes (φ := ψ) (.conj (.mem ..) hd) ⟨⟨rfl,rfl⟩,hc⟩ with
      ⟨T,tr,_,no⟩ | ⟨q,nq,yes⟩
  · refine no.mono_l fun _ _ miss ρ env => ⟨fun h => (hit h).elim,fun h => ?_⟩
    obtain_dep ⟨x,xi,sat⟩ := (read ρ).mp h
    obtain ⟨inside,empty⟩ := miss ρ env
    exact (empty x (tr _ (inside i) _ xi) ((split ρ x).mpr ⟨xi,sat⟩)).elim
  · obtain_dep ⟨x,_,qx⟩ := col.function.2.1 q ((raw.node q).mpr nq)
    apply (hit ((read η).mpr ⟨x,?_,?_⟩)).elim
    · apply (raw.member_l Z hw ob lx dx base col qx (val i)).mpr
      apply (ew_cmp_iff_l false).mpr
      refine Ew_big_d.mono_l yes fun e fe sat y z qy iz => ?_
      obtain ⟨ρ,env⟩ := ew_env_l k nodes fe
      obtain rfl := (nodes i).unique_l k fe (env i) iz
      exact ((split ρ y).mp (sat _ (env.push_l qy))).1
    · obtain_dep ⟨e,fe,sat,eq⟩ := Ew_big_d.compatible_l Z base hw yes (body q x qx)
      obtain ⟨ρ,env⟩ := ew_env_l k nodes fe
      obtain_dep ⟨y,_,qy,_⟩ := nq.value_l k fe
      exact (eq _ (env.push_l qy)).mpr ((split ρ y).mp (sat _ (env.push_l qy))).2

end YesMetaZFC.SetTheory.LargeCardinal
