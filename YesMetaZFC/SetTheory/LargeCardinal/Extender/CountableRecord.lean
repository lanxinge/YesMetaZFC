import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteRecord

/-! # 可数复制的四元检验

一个四元组就能核验全部有限基运算，二元及一元条件允许重复实参。
真基数用局部初段检查，谓词只查截面，不对任意代表断言无界 Łoś。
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
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ Ew_source_d.finite_l (hw : M.IsOmega ω) (base : Ew_source_d k ω d ζ X F)
    {α : Type} (L : List α) {φ : α → M.Domain → Prop}
    (hit : ∀ i, i ∈ L → Ew_big_d ω d ζ F (φ i)) :
    Ew_big_d ω d ζ F (fun e => ∀ i, i ∈ L → φ i e) := by
  induction L with
  | nil => exact base.all_l Z hw fun _ _ _ h => (List.not_mem_nil h).elim
  | cons i L ih =>
    have a := hit i (List.mem_cons_self ..)
    have b := ih (fun j h => hit j (List.mem_cons_of_mem _ h))
    exact (a.and_l Z base hw b).mono_l fun _ _ both j h =>
      (List.mem_cons.mp h).elim (fun e => e.symm ▸ both.1) (both.2 j)

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col
variable (diag : Ew_diag_d d ζ J j) (fin : Ra_fin_map_d k X P Y Q j)
    (co : Ra_cofinal_d Y j) (cl : Ra_closed_d P X)
include diag fin co cl
variable (acc : Ra_acceptable_d k A β)
include acc

theoremₛ Ew_raw_d.record_l (pa : Rd_entry_d p a J) (qb : Rd_entry_d q b J)
    (rc : Rd_entry_d r c J) (sh : Rd_entry_d s h J) :
    Ew_big_d ω d ζ F (fun e => ∀ x y z t, Ew_value_d d ζ p e x → Ew_value_d d ζ q e y →
      Ew_value_d d ζ r e z → Ew_value_d d ζ s e t → Ra_record_d X P Y Q a b c h x y z t) := by
  let ps : Fin 4 → M.Domain := Fin.cases p (Fin.cases q (Fin.cases r (fun _ => s)))
  let η (x y z t : M.Domain) : Env M 4 := ⟨Fin.cases x (Fin.cases y (Fin.cases z (fun _ => t))),fun _ => X⟩
  have val : ∀ i, Rd_entry_d (ps i) ((η a b c h).bound i) J :=
    Fin.cases pa (Fin.cases qb (Fin.cases rc (fun _ => sh)))
  have agree {φ : Formula 1 4} (hd : φ.IsDelta0) (hc : φ.FreeClosed) :=
    raw.agree_l Z hw ob lx dx base col val hd hc
  have eq := agree (φ := Formula.extensionalEq .newest (.bound 1)) (.atom ..) (by simp -implicitDefEqProofs)
  have mem := agree (φ := .mem .newest (.bound 1)) (.mem ..) ⟨rfl,rfl⟩
  have tr := agree (φ := Formula.isTransitive .newest) (Formula.isTransitive_delta0 _)
    (by simp -implicitDefEqProofs)
  let op (o : Rd_sym) := rd_graph_m o (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have rud := base.finite_l Z hw rd_menu_l
    (φ := fun o e => ∀ ρ : Env M 4, Ew_env_d d ζ ps e ρ →
      (Formula.satisfies (η a b c h) (op o) ↔ Formula.satisfies ρ (op o)))
    (fun o _ => agree (φ := op o) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl))
  have cut := raw.cut_test_l Z hw ob lx dx base col diag fin co cl pa qb
  have card : Ew_big_d ω d ζ F (fun e => Ra_card_d a Y →
      ∀ x, Ew_value_d d ζ p e x → Ra_card_d x X) := by
    by_cases trueCard : Ra_card_d a Y
    · exact (raw.cardinal_test_l Z hw ob lx dx base col acc pa trueCard).mono_l fun _ _ h _ => h
    · exact base.all_l Z hw fun _ _ h => (trueCard h).elim
  have basic := (Ew_big_d.and_l Z base hw eq mem).and_l Z base hw tr
  have tests := (cut.and_l Z base hw card).and_l Z base hw rud
  refine (basic.and_l Z base hw tests).mono_l ?_
  intro e _ both x y z t px qy rz st
  obtain ⟨⟨⟨same,member⟩,trans⟩,⟨cap,keep⟩,all⟩ := both
  have env : Ew_env_d d ζ ps e (η x y z t) := Fin.cases px (Fin.cases qy (Fin.cases rz (fun _ => st)))
  have equal := same _ env
  have closed := trans _ env
  simp only [Formula.satisfies_extensionalEq_iff_eq Z.1] at equal
  simp only [Formula.satisfies_isTransitive_iff] at closed
  refine ⟨equal,member _ env,closed.mp,(cap x y px qy).mp,fun ca => keep ca x px,?_⟩
  rintro ⟨o,om,yes,no⟩
  have test := all o om _ env
  simp only [op,rd_graph_sat_l k] at test
  exact no (test.mp yes)

end YesMetaZFC.SetTheory.LargeCardinal
