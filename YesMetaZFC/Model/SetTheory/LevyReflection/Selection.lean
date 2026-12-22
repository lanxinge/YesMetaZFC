import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.SetTheory.Descriptive.Selection.Realization

/-! # 可数坍塌内收回相容选择的全部可能值

只反射删点记录的存在性。外部选择不一定属于坍塌，
但它可能使用的点的全体在坍塌中。因而外部唯一的投影也能收回。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}
variable {Φ : List Lr_formula}

variable (l : M.Models KP) in
private set_predicate Lr_selection_d / lr_selection_m (A R D P U α B F X) in M using l,l.1 :=
  ⟪Dpc_pool_d(A,R,P) ∧ Dpc_kernel_d(P,D,U,α,B,F) ∧
    (∀ p ∈ U, p ⊆ X) ∧ ∀ x ∈ X, ∃ p ∈ U, x ∈ p⟫

private theoremₛ lr_selection_delta_l {n} (A R D P U α B F X : Term n) :
    (lr_selection_m A R D P U α B F X).IsDelta0 :=
  .conj (dpc_pool_delta_l ..) (.conj (dpc_kernel_delta_l ..)
    (.conj (.forallMem _ (.atom ..)) (.forallMem _ (.existsMem _ (.mem ..)))))

variable (l : M.Models KP) in
private set_predicate Lr_possible_d / lr_possible_m (A R D) in M using l,l.1 :=
  ⟪∃ P U α B F X, Lr_selection_d(A,R,D,P,U,α,B,F,X)⟫

local_alias "sel" => (⟨3,lr_possible_m .newest (.bound 1) (.bound 2),
  by simp -implicitDefEqProofs⟩ : Lr_formula)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ lr_possible_l (A R D : M.Domain) : Lr_possible_d A R D := by
  obtain_dep ⟨P,pool⟩ := dpc_pool_l Z A R
  obtain_dep ⟨U,α,B,F,hist⟩ := dpc_kernel_l Z P D
  obtainₛ X,un := ⟪⋃U⟫
  exact ⟨P,U,α,B,F,X,pool,hist,fun p pu x xp => (un x).mpr ⟨p,pu,xp⟩,fun x h => (un x).mp h⟩

variable (hw : M.IsOmega ω) (dc : Dc_d I ω)
include hw dc

private theoremₛ Lr_map_d.selection_l (m : Lr_map_d k ω N j Φ) (read : sel ∈ Φ)
    (an : M.mem A N) (rn : M.mem R N) (dn : M.mem D N) (sm : M.CardinalLessOrEqual I D ω) :
    ∃ X, M.mem X N ∧ ∀ x, M.mem x X ↔ ∃ S, Dpc_select_d A R D S ∧ M.mem x S := by
  obtain_dep ⟨A',aa⟩ := m.value_l an
  obtain_dep ⟨R',rr⟩ := m.value_l rn
  obtain_dep ⟨D',dd⟩ := m.value_l dn
  let N₀ := rt_model_l N m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let a : N₀.Domain := ⟨A,an⟩
  let r : N₀.Domain := ⟨R,rn⟩
  let d : N₀.Domain := ⟨D,dn⟩
  let ρ : Env N₀ 3 := ⟨fun i => [a,r,d].get i,fun _ => a⟩
  let η : Env M 3 := ⟨fun i => [A',R',D'].get i,fun _ => A'⟩
  have law := m.sat_l Z hw read ρ η (Fin.cases aa (Fin.cases rr (Fin.cases dd (fun i => i.elim0))))
  have low : Lr_possible_d a r d :=
    (lr_possible_sat_l l ρ .newest (.bound 1) (.bound 2)).mp (law.mpr
      ((lr_possible_sat_l k η .newest (.bound 1) (.bound 2)).mpr (lr_possible_l Z A' R' D')))
  obtain_dep ⟨P,U,α,B,F,X,h⟩ := low
  let ν : Env N₀ 9 := ⟨fun i => [a,r,d,P,U,α,B,F,X].get i,fun _ => a⟩
  let ν' : Env M 9 := image_env_l (M := N₀) (N := M) Subtype.val ν
  have test := (rt_model_delta_l m.trans m.ne_l (φ := lr_selection_m .newest (.bound 1)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8))
    (lr_selection_delta_l ..) ν).mp ((lr_selection_sat_l l ν ..).mpr h)
  obtain ⟨pool,hist,inc,cover⟩ := (lr_selection_sat_l k ν' .newest (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mp test
  have un : M.IsUnionOf X.val U.val :=
    fun x => ⟨cover x,fun h => h.elim fun p t => inc p t.1 x t.2⟩
  exact ⟨X.val,X.property,hist.points_l Z hw dc sm pool un⟩

def Lr_choices_d (N : M.Domain) : Prop :=
  ∀ ⦃A R D⦄, M.mem A N → M.mem R N → M.mem D N →
    ∃ X, M.mem X N ∧ ∀ x, M.mem x X ↔ ∃ S, Dpc_select_d A R D S ∧ M.mem x S

theoremₛ ZF.lr_choices_l :
    ∃ φ : Lr_formula, ∀ {N j Φ}, Lr_map_d k ω N j Φ → φ ∈ Φ →
      M.CardinalLessOrEqual I N ω → Lr_choices_d N := by
  refine ⟨sel,fun {_ _ _} m read small {_ _ _} an rn dn =>
    m.selection_l Z hw dc read an rn dn ?_⟩
  balance [ZF.exists_compositionInjection, m.trans] via [small, ZF.exists_inclusionInjection Z I (m.trans _ dn)]

end YesMetaZFC.SetTheory
