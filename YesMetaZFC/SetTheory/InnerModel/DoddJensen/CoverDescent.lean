import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstPower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniverse
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 核心模型函数超幂的下降集

良基性的失败用无极小元的非空函数集表示。检验下降本身只用有界量词，
属于 K 的条件则逐个代表函数从目标拉回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ α β j B U W D E : M.Domain} {Φ : List Lr_formula}

set_predicate Dj_down_d / dj_down_m (κ U α D) in M :=
  ⟪(∃ f ∈ D, ⊤) ∧ ∀ f ∈ D, Fn0_d(κ,α,f) ∧ ∃ g ∈ D, ∃ P ∈ U, Dj_pointwise_d(P,α,α,g,f)⟫

theoremₛ dj_down_delta_l {n} (κ U α D : Term n) : (dj_down_m κ U α D).IsDelta0 :=
  .conj (.existsMem _ .truth) (.forallMem _ (.conj (fn0_delta_l ..)
    (.existsMem _ (.existsMem _ (dj_pointwise_delta_l ..)))))

variable (p : M.Models KP) in
set_predicate Dj_descent_d / dj_descent_m (ω κ U α) in M using p, p.1 :=
  ⟪∃ D, Dj_down_d(κ,U,α,D) ∧ ∀ f ∈ D, Dj_core_d(ω,f)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_descent_d.least_l (oa : M.IsOrdinal α) (desc : Dj_descent_d k ω κ U α) :
    ∃ b, M.IsOrdinal b ∧ Dj_descent_d k ω κ U b ∧ ∀ i, M.mem i b → ¬ Dj_descent_d k ω κ U i := by
  let ρ : Env M 3 := ⟨Fin.cases ω (Fin.cases κ (fun _ => U)), fun _ => ω⟩
  let φ : UnarySchema 3 := ⟨closedₛ dj_descent_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  have read b : φ.denote ρ b ↔ Dj_descent_d k ω κ U b := readₛ dj_descent_sat_l k ..
  obtain_dep ⟨b, ob, ib, min⟩ := ZF.ordinal_min_l Z φ ρ oa ((read _).mpr desc)
  exact ⟨b, ob, (read _).mp ib, fun i hi d => min i hi ((read _).mpr d)⟩

variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ)
include hw h

theoremₛ dj_down_image_l {ν} (kn : Rd_entry_d κ ν j) (uw : Rd_entry_d U W j)
    (ab : Rd_entry_d α β j) (de : Rd_entry_d D E j) : Dj_down_d κ U α D ↔ Dj_down_d ν W β E := by
  let φ := dj_down_m (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ρ (x y a d : M.Domain) : Env M 4 := ⟨fun i => [x,y,a,d].get i, fun _ => x⟩
  have read x y a d : Formula.satisfies (ρ x y a d) φ ↔ Dj_down_d x y a d := dj_down_sat_l Z.1 ..
  have eq := h.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (dj_down_delta_l ..)
    (ρ κ U α D) (ρ ν W β E) (Fin.cases kn (Fin.cases uw (Fin.cases ab (Fin.cases de (fun i => i.elim0)))))
  exact (read κ U α D).symm.trans (eq.trans (read ν W β E))

private set_predicate Dj_eval_d / dj_eval_m (κ j D y) in M :=
  ⟪∃ f ∈ D, ∃ F, rd_entry0_sat_l(f,F,j) ∧ rd_entry0_sat_l(κ,y,F)⟫

/-- 代表函数都在壳中时，在 κ 处求值把下降集送到真实的成员下降集。 -/
theoremₛ Dj_down_d.impossible_l (kd : Rd_entry_d κ δ j) (lt : M.mem κ δ)
    (u : Ed_filter_d I j κ κ U) (ab)
    (sub : M.MemberSubset D B) (down : Dj_down_d κ U α D) : False := by
  obtainₛ E, cut := ⟪y ∈ β | Dj_eval_d(κ, j, D, y)⟫
  obtain_dep ⟨_, _, _, _, _, tr, src, dst, map, _⟩ := h.graph
  have eval {f F} (fd : M.mem f D) (ff : Rd_entry_d f F j) :=
    (map.function_l Z hw h.trans tr src dst kd ab ff).mp (down.2 f fd).1
  obtain_dep ⟨f, fd, _⟩ := down.1
  obtain_dep ⟨F, ff⟩ := h.value_l (sub f fd)
  obtain_dep ⟨y, yb, ky⟩ := (eval fd ff).2.1 κ lt
  have ye := (cut y).mpr ⟨yb, ⟨f, fd, F, ff, ky⟩⟩
  obtain_dep ⟨z, ze, min⟩ := KP.mem_minimal_exists_d k ⟨y, ye⟩
  obtain_dep ⟨g, gd, G, gg, kz⟩ := ((cut z).mp ze).2
  obtain_dep ⟨s, sd, P, pu, below⟩ := (down.2 g gd).2
  obtain_dep ⟨S, ss⟩ := h.value_l (sub s sd)
  obtain_dep ⟨_, Q, pq, kq⟩ := (u P).mp pu
  obtain_dep ⟨a, av, b, _, ka, kb, low⟩ := (dj_pointwise_image_l Z hw h pq ab ab ss gg).mp below κ kq
  exact min a ((cut a).mpr ⟨av, ⟨s, sd, S, ss, ka⟩⟩)
    ((fn0_function_l k (eval gd gg)).1.2 κ b z kb kz ▸ low)

end YesMetaZFC.SetTheory.InnerModel
