import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Tests

/-! # 共尾枝在指定指标集上的带标号系统

取 U = B ∩ J。不要求 U 本身在原树中向下封闭。
向下闭包留给整条枝 B，直极限只沿 U 上的箭头取。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ : M.Domain}
variable {Φ : List Lr_formula}

structure Itb_cut_d (T J B U K : M.Domain) : Prop where
  nodes : ∀ i, M.mem i U ↔ M.mem i J ∧ M.mem i B
  order : ∀ i j, Rd_entry_d i j K ↔ M.mem i U ∧ M.mem j U ∧ Rd_entry_d i j T

theoremₛ itb_cut_l (k : M.Models KP) (tree : It_order_d α T) (branch : It_branch_d α T B)
    (J : M.Domain) : ∃ U K, Itb_cut_d T J B U K ∧ Di_order_d U K := by
  obtainₛ U,meet := ⟪i ∈ J | i ∈ B⟫ via₀ k
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  obtain_dep ⟨K,rel⟩ := rw_rel_exists_l k φ ρ U
  have read i j : Rd_entry_d i j K ↔ M.mem i U ∧ M.mem j U ∧ Rd_entry_d i j T :=
    (rel.entry_l k).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ rd_entry0_sat_l k.1 ..)
  have ub : M.MemberSubset U B := fun _ h => ((meet _).mp h).2
  have refl i iu := (read i i).mpr ⟨iu,iu,tree.refl i (branch.subset _ (ub _ iu))⟩
  refine ⟨U,K,⟨meet,read⟩,refl,?_,fun i j ij => ⟨((read _ _).mp ij).1,((read _ _).mp ij).2.1⟩,?_⟩
  · intro i j r ij jr
    obtain ⟨iu,_,a⟩ := (read _ _).mp ij
    obtain ⟨_,ru,b⟩ := (read _ _).mp jr
    exact (read i r).mpr ⟨iu,ru,tree.trans _ _ _ a b⟩
  · intro i j iu ju
    rcases branch.chain _ _ (ub _ iu) (ub _ ju) with ij | ji
    · exact ⟨j,ju,(read i j).mpr ⟨iu,ju,ij⟩,refl j ju⟩
    · exact ⟨i,iu,refl i iu,(read j i).mpr ⟨ju,iu,ji⟩⟩

theoremₛ Itb_cut_d.sub_l (h : Itb_cut_d T J B U K) : M.MemberSubset U J :=
  fun i iu => ((h.nodes i).mp iu).1

theoremₛ Itb_cut_d.linear_l (h : Itb_cut_d T J B U K) (branch : It_branch_d α T B)
    (i j : M.Domain) (iu : M.mem i U) (ju : M.mem j U) : Rd_entry_d i j K ∨ Rd_entry_d j i K :=
  (branch.chain _ _ ((h.nodes _).mp iu).2 ((h.nodes _).mp ju).2).imp
    (fun a => (h.order _ _).mpr ⟨iu,ju,a⟩) (fun b => (h.order _ _).mpr ⟨ju,iu,b⟩)

variable (rows : It_rows_d J O G A p h t) (sys : It_system_d U K O G X π F r)
    (cut : Itb_cut_d T J B U K)
include rows sys cut

theoremₛ It_system_d.trace_iff_l (branch : It_branch_d α T B) :
    Itb_trace_d α T A p B X ↔
      ∀ i, M.mem i α → ∃ x j, Rd_entry_d x j π ∧ (i = j ∨ M.mem i j) := by
  have sub := sys.subrows_l rows cut.sub_l
  have active {x i} (xi : Rd_entry_d x i p) :=
    (sys.row_l rows xi).trans ((cut.nodes i).trans (and_iff_right (rows.tags.projection.bound_l xi).2))
  constructor
  · intro trace i ia
    obtain_dep ⟨x,j,xx,xj,le⟩ := trace.cofinal i ia
    obtain_dep ⟨v,tag,_⟩ := rows.tags.label_l xj
    exact ⟨x,j,(sys.tags.index _ _ _ tag).mpr xx,le⟩
  · intro co
    refine ⟨branch,sub,fun {_ _} => active,?_⟩
    intro i ia
    obtain_dep ⟨x,j,xj,le⟩ := co i ia
    have xx := (sys.tags.projection.bound_l xj).1
    obtain_dep ⟨v,tag,_⟩ := sys.tags.label_l xj
    exact ⟨x,j,xx,(rows.tags.index _ _ _ tag).mpr (sub _ xx),le⟩

theoremₛ It_system_d.trace_domain_l (e : Extensional M) (trace : Itb_trace_d α T A p B X') : X = X' := by
  apply e.eq_of_same_members
  intro x
  by_cases xa : M.mem x A
  · obtain_dep ⟨i,_,xi⟩ := rows.tags.projection.2.1 _ xa
    exact (sys.row_l rows xi).trans (((cut.nodes i).trans (and_iff_right
      (rows.tags.projection.bound_l xi).2)).trans (trace.active xi).symm)
  exact iff_of_false (mt (sys.subrows_l rows cut.sub_l x) xa) (mt (trace.names x) xa)

end YesMetaZFC.SetTheory.LargeCardinal
