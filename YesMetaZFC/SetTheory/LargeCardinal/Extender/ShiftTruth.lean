import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftMeasures
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftRefinement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftTable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportDecision

/-! # 零次移位保持逐点有界真值

只向前搬运正测试。先扩大支撑使测试和所有实参能同时读取，再将整表
送出并限制到目标的大集。反方向在需要时只需对否定式使用同一结论。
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
variable {r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable {l : Nat} {ps qs : Fin l → M.Domain} {φ : Formula 1 l}
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s)
    (push : Ew_push_d ω ζ ζ' F F' π s)
include hw ob lx base map dd sub inj push

theoremₛ Ew_true_d.shift_l (nodes : ∀ i, Ew_node_d ω d ζ X (ps i))
    (next : ∀ i, Ew_node_d ω δ ζ' Y (qs i)) (move : ∀ i, Ew_move_d ζ ζ' δ π s (ps i) (qs i))
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) (yes : Ew_true_d ω d ζ F ps φ) :
    Ew_true_d ω δ ζ' F' qs φ := by
  have dx := map.inject.1.input_mem_of_pairMember dd
  have src := ja_generated_source_l Z hw ob lx dx
  obtain_dep ⟨n,r,P,T,nw,tag,px,hit,tx,f,reps,tab⟩ := yes.table_l Z hw ob lx dx base nodes
  obtain_dep ⟨r',rr⟩ := cp0_exists_l k tag.1 inj.1
  obtain_dep ⟨P',_,pp⟩ := map.inject.1.2.2 P px
  obtain_dep ⟨T',_,tt⟩ := map.inject.1.2.2 T tx
  obtain_dep ⟨g,out⟩ := Classical.axiomOfChoice fun i => map.inject.1.2.2 (f i) (reps i).2.1
  have gg i := (out i).2
  have high := tab.image_l Z map tt pp gg hd hc
  obtain_dep ⟨Q,⟨U,ru,qu⟩,small⟩ := push nw tag rr pp hit
  refine ⟨n,r',U,Q,nw,ew_move_inj_l k tag inj rr,ru,qu,?_⟩
  intro e fe t ct tq η env
  obtain_dep ⟨v,vt,val,sat⟩ := high t (small _ tq)
  have eq : v = η.bound := by
    funext i
    have one := (move i).refined_l Z hw src base.nonempty map dd sub inj.1 (nodes i) nw tag
      (reps i).1 (reps i).2 (gg i) tt rr fe ct (vt i) (val i)
    exact (next i).unique_l k fe one (env i)
  exact (Formula.closed_env_l φ hc (ρ := ⟨v,fun _ => T'⟩) (η := η) eq).mp sat

/-- 商未必良基时也能反射真值。先在源端二择，目标端用有限相容性排除反面。 -/
theoremₛ ew_shift_iff_l (target : Ew_source_d k ω δ ζ' Y F')
    (nodes : ∀ i, Ew_node_d ω d ζ X (ps i))
    (next : ∀ i, Ew_node_d ω δ ζ' Y (qs i)) (move : ∀ i, Ew_move_d ζ ζ' δ π s (ps i) (qs i))
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    Ew_true_d ω d ζ F ps φ ↔ Ew_true_d ω δ ζ' F' qs φ := by
  refine ⟨fun h => h.shift_l Z hw ob lx base map dd sub inj push nodes next move hd hc,fun h => ?_⟩
  rcases ew_decide_l Z hw ob lx (map.inject.1.input_mem_of_pairMember dd) base nodes hd hc with yes | no
  · exact yes
  have neg := no.shift_l Z hw ob lx base map dd sub inj push nodes next move (.neg hd) hc
  obtain_dep ⟨e,fe,positive,negative⟩ := Ew_big_d.compatible_l Z target hw h neg
  obtain ⟨ρ,env⟩ := ew_env_l k next fe
  exact (negative ρ env (positive ρ env)).elim

omit hw ob lx base map dd sub inj push in
theoremₛ ew_cmp_truth_l {o : Bool} {φ : Formula 1 2}
    (read : ∀ ρ : Env M 2, Formula.satisfies ρ φ ↔
      if o then ρ.bound 0 = ρ.bound 1 else M.mem (ρ.bound 0) (ρ.bound 1)) :
    Ew_cmp_d o ω d ζ F p q ↔ Ew_true_d ω d ζ F (Fin.cases p (fun _ => q) : Fin 2 → M.Domain) φ := by
  refine (ew_cmp_iff_l o).trans ⟨fun h => h.mono_l fun _ _ sat ρ env =>
    (read ρ).mpr (sat _ _ (env 0) (env 1)),fun h => ?_⟩
  refine Ew_big_d.mono_l h fun _ _ sat x y px qy => ?_
  let η : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  exact (read η).mp (sat η (Fin.cases px (fun _ => qy)))

theoremₛ Ew_cmp_d.shift_l {o : Bool}
    (np : Ew_node_d ω d ζ X p) (nq : Ew_node_d ω d ζ X q)
    (up : Ew_node_d ω δ ζ' Y p') (uq : Ew_node_d ω δ ζ' Y q')
    (pp : Ew_move_d ζ ζ' δ π s p p') (qq : Ew_move_d ζ ζ' δ π s q q')
    (cmp : Ew_cmp_d o ω d ζ F p q) : Ew_cmp_d o ω δ ζ' F' p' q' := by
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  let qs : Fin 2 → M.Domain := Fin.cases p' (fun _ => q')
  let φ : Formula 1 2 := if o then Formula.extensionalEq .newest (.bound 1) else .mem .newest (.bound 1)
  have read (ρ : Env M 2) :
      Formula.satisfies ρ φ ↔ if o then ρ.bound 0 = ρ.bound 1 else M.mem (ρ.bound 0) (ρ.bound 1) := by
    cases o
    · exact Iff.rfl
    · exact Formula.satisfies_extensionalEq_iff_eq Z.1 ρ .newest (.bound 1)
  have hd : φ.IsDelta0 := by cases o; exact .mem ..; exact .atom ..
  have hc : φ.FreeClosed := by cases o <;> simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  exact (ew_cmp_truth_l read).mpr (((ew_cmp_truth_l read).mp cmp).shift_l Z hw ob lx base map dd sub inj
    push (ps := ps) (qs := qs) (Fin.cases np (fun _ => nq)) (Fin.cases up (fun _ => uq))
    (Fin.cases pp (fun _ => qq)) hd hc)

end YesMetaZFC.SetTheory.LargeCardinal
