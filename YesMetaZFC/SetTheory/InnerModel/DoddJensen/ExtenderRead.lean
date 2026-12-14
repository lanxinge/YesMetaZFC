import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal

/-! # 用原层矩阵读出扩张中的隶属
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_frame_d.read_l {ξ η E F} (s : Dj_frame_d k κ X δ Y j)
    (xd : M.mem ξ δ) (yd : M.mem η δ) (ef : Rd_entry_d E F j) {P}
    (read : ∀ i, M.mem i κ → ∀ a, M.mem a κ → (Rd_entry_d i a E ↔ P i a)) :
    Dj_two_d κ j ξ η P ↔ Rd_entry_d ξ η F := by
  refine ⟨?_, fun hit => ⟨E, F, ef, hit, fun i ik a ak => (read i ik a ak).mp⟩⟩
  rintro ⟨R, S, rs, xy, pos⟩
  let φ : Formula 1 3 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4))))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ x, M.mem x a → ∀ y, M.mem y a → Rd_entry_d x y b → Rd_entry_d x y c := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1]
    rfl
  have abs := s.delta (p := φ) (.forallMem _ (.forallMem _ (.imp
    (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (ρ κ R E) (ρ δ S F) (Fin.cases s.move (Fin.cases rs (fun _ => ef)))
  have good := (sat κ R E).mpr (fun i ik a ak ia => (read i ik a ak).mpr (pos i ik a ak ia))
  exact (sat δ S F).mp (abs.mp good) ξ xd η yd xy

namespace Dj_real_d
variable {θ : M.Domain} (s : Dj_real_d k κ X θ δ Y j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

variable {x y : Dj_term_m G δ} {u v : M.Domain}

theoremₛ matrix_l {P Q} (xu : x.value F u) (yv : y.value F v) (pq : Rd_entry_d P Q j)
    (read : ∀ i a b c, Rd_entry_d i b x.fn → Rd_entry_d a c y.fn → (Rd_entry_d i a P ↔ M.mem b c)) :
    M.mem u v ↔ Rd_entry_d x.pt y.pt Q := by
  refine (s.member_l Z xu yv).trans (s.read_l Z (s.sub _ x.index) (s.sub _ y.index) pq ?_)
  intro i ik l lk
  have fx := s.functions _ x.member
  have fy := s.functions _ y.member
  obtain_dep ⟨b, _, ib⟩ := fx.2.1 i ik
  obtain_dep ⟨c, _, lc⟩ := fy.2.1 l lk
  exact (read i l b c ib lc).trans (dj_apply_iff_l fx fy ib lc M.mem).symm

theoremₛ id_order_l {g ξ η} (gg : M.mem g G)
    (id : ∀ i a, Rd_entry_d i a g → i = a) (xd : M.mem ξ δ) (yd : M.mem η δ)
    (xu : Dj_realize_d F g ξ u) (yv : Dj_realize_d F g η v) :
    M.mem u v ↔ M.mem ξ η := by
  have fn := (s.inject).1
  have kx := fn.input_mem_of_pairMember s.move
  obtain_dep ⟨P, px, rel⟩ := s.closed.exists_l k .mem kx kx kx
  obtain_dep ⟨Q, _, pq⟩ := fn.2.2 P px
  let φ := rd_graph_m .mem (.newest : Term 2) .newest .newest (.bound 1)
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have read a b : Formula.satisfies (ρ a b) φ ↔ Rd_fun_d .mem a a a b := rd_graph_sat_l k ..
  have law := s.delta (p := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ κ P) (ρ θ Q) (Fin.cases s.move (fun _ => pq))
  have out := (read θ Q).mp (law.mp ((read κ P).mpr rel))
  have edge {A R : M.Domain} (r : Rd_fun_d .mem A A A R) {x y : M.Domain} (xa : M.mem x A) (ya : M.mem y A) :
      Rd_entry_d x y R ↔ M.mem x y := by
    constructor
    · rintro ⟨p, pair, pr⟩
      obtain_dep ⟨_, _, _, _, xy, tag⟩ := (r p).mp pr
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
      exact xy
    · intro xy
      obtain_dep ⟨p, pair⟩ := I.total x y
      exact ⟨p, pair, (r p).mpr ⟨x, y, xa, ya, xy, pair⟩⟩
  refine (s.matrix_l Z (x := ⟨g, ξ, gg, xd⟩) (y := ⟨g, η, gg, yd⟩) xu yv pq ?_).trans (edge out (s.sub _ xd) (s.sub _ yd))
  intro i l p q ip lq
  have eq := edge rel ((s.functions _ gg).bound_l ip).1 ((s.functions _ gg).bound_l lq).1
  exact eq.trans (by rw [id i p ip, id l q lq])

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
