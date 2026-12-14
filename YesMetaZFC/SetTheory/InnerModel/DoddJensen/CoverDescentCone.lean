import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescent
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs

/-! # 沿测度一集截短下降集

只需一个代表在测度一集上有界，就能把它以下的下降反例压入这个界。
截短函数在界外取固定值，仍是 K 中的实际函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U α β Y f g P : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

private set_predicate Dj_clip_d / dj_clip_m (β f d i y) in M :=
  ⟪rd_entry0_sat_l(i,y,f) ∨ (esp_eq(y,d) ∧ ∀ z ∈ β, ¬ rd_entry0_sat_l(i,z,f))⟫

private set_predicate Dj_match_d / dj_match_m (β P f g) in M :=
  ⟪∀ i ∈ P, ∃ y ∈ β, rd_entry0_sat_l(i,y,f) ∧ rd_entry0_sat_l(i,y,g)⟫

variable (p : M.Models KP) in
private set_predicate Dj_cone_d / dj_cone_m (ω κ U β Y g) in M using p, p.1 :=
  ⟪Dj_core_d(ω,g) ∧ Fn0_d(κ,β,g) ∧ ∃ f ∈ Y, ∃ P ∈ U, Dj_match_d(β,P,f,g)⟫

theoremₛ dj_clip_l {d} (ck : Dj_core_d k ω κ) (cb : Dj_core_d k ω β)
    (db : M.mem d β) (cf : Dj_core_d k ω f) (fn : Fn0_d κ α f) :
    ∃ g, Dj_core_d k ω g ∧ Fn0_d κ β g ∧
      ∀ i y, M.mem y β → Rd_entry_d i y f → Rd_entry_d i y g := by
  let ρ : Env M 3 := ⟨Fin.cases β (Fin.cases f (fun _ => d)), fun _ => d⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_clip_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..)
      (.conj (.atom ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))) }
  have read i y : φ.denote ρ i y ↔ Dj_clip_d β f d i y := readₛ dj_clip_sat_l Z.1 ..
  have single {i x y} (xb : M.mem x β) (yb : M.mem y β)
      (p : Dj_clip_d β f d i x) (q : Dj_clip_d β f d i y) : x = y := by
    rcases p with e | ⟨rfl, out⟩ <;> rcases q with h | ⟨rfl, none⟩
    · exact (fn0_function_l k fn).1.2 i x y e h
    · exact (none x xb e).elim
    · exact (out y yb h).elim
    · rfl
  obtain_dep ⟨g, cg, gg, spec⟩ := ck.graph_l Z hw cb φ ρ
    (Fin.cases cb (Fin.cases cf (fun _ => cb.transitive_l Z db))) (by
      intro i _
      by_cases yes : ∃ y, M.mem y β ∧ Rd_entry_d i y f
      · obtain_dep ⟨y, yb, iy⟩ := yes
        exact ⟨y, yb, (read i y).mpr (.inl iy)⟩
      · exact ⟨d, db, (read i d).mpr (.inr ⟨rfl, fun z zb iz => yes ⟨z, zb, iz⟩⟩)⟩)
    (fun i _ x y xb yb p q => single xb yb ((read i x).mp p) ((read i y).mp q))
  refine ⟨g, cg, gg, fun i y yb iy => ?_⟩
  obtain_dep ⟨x, xb, ix⟩ := gg.2.1 i (fn.bound_l iy).1
  exact single xb yb ((read i x).mp (spec i x ix)) (.inl iy) ▸ ix

open FilterZF

theoremₛ Dj_down_d.shrink_l (ok : M.IsOrdinal κ) (ob : M.IsOrdinal β)
    (base : Base_d κ U) (proper : Proper_d U) (down : Dj_down_d κ U α Y)
    (core : ∀ f, M.mem f Y → Dj_core_d k ω f)
    (fy : M.mem f Y) (pu : M.mem P U)
    (bound : ∀ i, M.mem i P → ∃ y, M.mem y β ∧ Rd_entry_d i y f) :
    Dj_descent_d k ω κ U β := by
  obtain_dep ⟨i, ip⟩ := proper P pu
  obtain_dep ⟨d, db, _⟩ := bound i ip
  obtainₛ B, space := ⟪κ ⟶ β⟫ using I
  obtainₛ E, sep := ⟪g ∈ B | Dj_cone_d(ω, κ, U, β, Y, g)⟫
  have read g : M.mem g E ↔ Dj_cone_d k ω κ U β Y g :=
    (sep g).trans ⟨fun e => e.2,
      fun p => ⟨(space g).mpr (fn0_function_l k p.2.1), p⟩⟩
  have clip {x} (xy : M.mem x Y) := dj_clip_l Z hw (dj_core_ordinal_l Z κ ok)
    (dj_core_ordinal_l Z β ob) db (core x xy) (down.2 x xy).1
  obtain_dep ⟨r, cr, fn, keep⟩ := clip fy
  have re : M.mem r E := by
    refine (read r).mpr ⟨cr, fn, f, fy, P, pu, fun j jp => ?_⟩
    obtain_dep ⟨y, yb, jy⟩ := bound j jp
    exact ⟨y, yb, jy, keep j y yb jy⟩
  refine ⟨E, ⟨⟨r, re, trivial⟩, fun x xe => ?_⟩, fun x xe => ((read x).mp xe).1⟩
  obtain_dep ⟨_, xx, g, gy, A, au, same⟩ := (read x).mp xe
  obtain_dep ⟨fg, h, hy, B, bu, below⟩ := down.2 g gy
  obtain_dep ⟨L, lu, la, lb⟩ := base.meet A B au bu
  obtain_dep ⟨s, cs, fs, old⟩ := clip hy
  have step j (jl : M.mem j L) :
      ∃ a b, M.mem a β ∧ M.mem b β ∧ Rd_entry_d j a h ∧ Rd_entry_d j a s ∧ Rd_entry_d j b x ∧ M.mem a b := by
    obtain_dep ⟨a, _, b, _, ja, jb, ab⟩ := below j (lb j jl)
    obtain_dep ⟨b', bb, jb', bx⟩ := same j (la j jl)
    have eq := (fn0_function_l k fg).1.2 j b b' jb jb'
    subst b'
    have ba := ob.transitive b bb a ab
    exact ⟨a, b, ba, bb, ja, old j a ba ja, bx, ab⟩
  refine ⟨xx, s, (read s).mpr ⟨cs, fs, h, hy, L, lu, ?_⟩, L, lu, ?_⟩
  · intro j jl
    obtain_dep ⟨a, _, ab, _, ja, js, _⟩ := step j jl
    exact ⟨a, ab, ja, js⟩
  · intro j jl
    obtain_dep ⟨a, b, ab, bb, _, js, bx, lt⟩ := step j jl
    exact ⟨a, ab, b, bb, js, bx, lt⟩

end YesMetaZFC.SetTheory.InnerModel
