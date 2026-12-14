import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations

/-! # K 内的有界图和函数复合
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X A δ Y B j T G H f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

/-- 两个 K 集上的有界二元分离。直接给出规范有序对集合，允许多值和空纤维。 -/
theoremₛ Dj_core_d.relation_l (ca : Dj_core_d k ω A) (cb : Dj_core_d k ω B)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (par : ∀ i, Dj_core_d k ω (ρ.bound i)) :
    ∃ f, Dj_core_d k ω f ∧ ∀ p, M.mem p f ↔
      ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y ∧ φ.denote ρ x y := by
  obtainₛ P, prod := ⟪A ×ₖ B⟫
  let e (i : Fin n) : Term (n+5) := .bound i.succ.succ.succ.succ.succ
  let ψ : Delta0UnarySchema (n+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, e]]
      Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (binary_pred_m φ.toBinarySchema e (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.delta0.bind_l _))) }
  let η := (ρ.push B).push A
  have read p : ψ.denote η p ↔ ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y ∧ φ.denote ρ x y := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, kpair0_sat_l Z.1,
      binary_pred_sat_l]
    rfl
  obtain_dep ⟨f, cf, sep⟩ := (ca.product_l Z hw cb prod).sep_l Z hw ψ η (Fin.cases ca (Fin.cases cb par))
  refine ⟨f, cf, fun p => (sep p).trans ?_⟩
  exact ⟨fun h => (read p).mp h.2, fun h => ⟨by
    obtain_dep ⟨x, xa, y, yb, pair, _⟩ := h
    exact (prod p).mpr ⟨x, xa, y, yb, pair⟩, (read p).mpr h⟩⟩

theoremₛ Dj_core_d.graph_l (ca cb)
    .. (φ ρ par)
    (total : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ φ.denote ρ x y)
    (single : ∀ x, M.mem x A → ∀ y z, M.mem y B → M.mem z B → φ.denote ρ x y → φ.denote ρ x z → y = z) :
    ∃ f, Dj_core_d k ω f ∧ Fn0_d A B f ∧ ∀ x y, Rd_entry_d x y f → φ.denote ρ x y := by
  obtain_dep ⟨f, cf, read⟩ := ca.relation_l Z hw cb φ ρ par
  have sound x y (xy : Rd_entry_d x y f) : φ.denote ρ x y := by
    obtain_dep ⟨p, pair, pf⟩ := xy
    obtain_dep ⟨_, _, _, _, tag, val⟩ := (read p).mp pf
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
    exact val
  refine ⟨f, cf, ⟨?_, fun x xa => ?_, ?_⟩, sound⟩
  · intro p pf
    obtain_dep ⟨x, xa, y, yb, pair, _⟩ := (read p).mp pf
    exact ⟨x, xa, y, yb, pair⟩
  · obtain_dep ⟨y, yb, val⟩ := total x xa
    obtain_dep ⟨p, pair⟩ := I.total x y
    exact ⟨y, yb, p, pair, (read p).mpr ⟨x, xa, y, yb, pair, val⟩⟩
  · exact fun x xa y yb z zb xy xz => single x xa y z yb zb (sound x y xy) (sound x z xz)

theoremₛ Dj_core_d.comp_l (ca cb) (ct : Dj_core_d k ω T)
    (cf : Dj_core_d k ω f) (cg : Dj_core_d k ω g) (ff : Fn0_d A B f) (fg : Fn0_d B T g) :
    ∃ h, Dj_core_d k ω h ∧ Cp0_d A B T f g h := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (rd_entry0_m .newest (.bound 1) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases B (Fin.cases f (fun _ => g)), fun _ => g⟩
  have read i w : φ.denote ρ i w ↔ ∃ v, M.mem v B ∧ Rd_entry_d i v f ∧ Rd_entry_d v w g := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨h, ch, fn, sel⟩ := ca.graph_l Z hw ct φ ρ (Fin.cases cb (Fin.cases cf (fun _ => cg))) (by
    intro i hi
    obtain_dep ⟨v, vb, iv⟩ := ff.2.1 i hi
    obtain_dep ⟨w, wt, vw⟩ := fg.2.1 v vb
    exact ⟨w, wt, (read i w).mpr ⟨v, vb, iv, vw⟩⟩) (by
    intro i _ x y _ _ hx hy
    obtain_dep ⟨u, _, iu, ux⟩ := (read i x).mp hx
    obtain_dep ⟨v, _, iv, vy⟩ := (read i y).mp hy
    exact (fn0_function_l k fg).1.2 v x y ((fn0_function_l k ff).1.2 i u v iu iv ▸ ux) vy)
  refine ⟨h, ch, fn, fun i hi => ?_⟩
  obtain_dep ⟨w, wt, iw⟩ := fn.2.1 i hi
  obtain_dep ⟨v, vb, iv, vw⟩ := (read i w).mp (sel i w iw)
  exact ⟨v, vb, w, wt, iv, vw, iw⟩

end YesMetaZFC.SetTheory.InnerModel
