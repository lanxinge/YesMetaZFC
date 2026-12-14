import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWellFounded
import YesMetaZFC.SetTheory.Collapse.NumericReference

/-! # 把逆坍塌的正确性从序数关系提升到传递集合
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw h

namespace Dj_lift_d

private theoremₛ iso_image_l {S R T f S' R' T' f'} (ss : Rd_entry_d S S' j) (rr : Rd_entry_d R R' j)
    (tt : Rd_entry_d T T' j) (ff : Rd_entry_d f f' j) (iso : Wc_iso_d S R T f) : Wc_iso_d S' R' T' f' := by
  let ψ := wc_iso_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ρ (a b c d : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,d].get i, fun _ => a⟩
  have read a b c d : Formula.satisfies (ρ a b c d) ψ ↔ Wc_iso_d a b c d := wc_iso_sat_l Z.1 ..
  have eq := h.toLr_map_d.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ]) (wc_iso_delta_l ..)
    (ρ S R T f) (ρ S' R' T' f') (Fin.cases ss (Fin.cases rr (Fin.cases tt (Fin.cases ff (fun i => i.elim0)))))
  exact (read S' R' T' f').mp (eq.mp ((read S R T f).mpr iso))

/-- 编号域在 η 的某个真初段内时，把成员矩阵送到 K，再在 K 内做真正的
良基坍塌。τ 的基数性保证坍塌和图都在所选秩段内，因而能一起反射回来。 -/
theoremₛ collapse_l {S R T f α} {u}
    (ut : u.val = τ) (card : D.IsCardinal J u) (ae : M.mem α η) (sub : M.MemberSubset S α)
    (sa : M.mem S A) (ra : M.mem R A) (iso) :
    M.mem T A ∧ M.mem f A ∧ ∃ β H, Rd_entry_d α β j ∧ Rd_entry_d T H j ∧
      M.TransitiveSet H ∧ Dj_small_d k ω β H := by
  obtain_dep ⟨G, V, ag, rank, lim, _, read⟩ := h.slice
  let e : D.Domain → M.Domain := Subtype.val
  have im := dj_core_inner_l Z ω
  have m := h.toLr_map_d
  obtain_dep ⟨β, ab⟩ := m.value_l (m.trans _ (m.src_l h.image) _ ae)
  obtain_dep ⟨S', ss⟩ := m.value_l (h.subLevel _ sa)
  obtain_dep ⟨R', rr⟩ := m.value_l (h.subLevel _ ra)
  let v : D.Domain := ⟨β, h.target _ _ (h.transLevel _ h.index _ ae) ab⟩
  let s : D.Domain := ⟨S', h.target _ _ sa ss⟩
  let r : D.Domain := ⟨R', h.target _ _ ra rr⟩
  have bt := (m.mem_l Z hw ab h.image).mp ae
  have sv : M.MemberSubset S' β := by
    obtain_dep ⟨_, _, _, _, _, tv, src, dst, g, _⟩ := m.graph
    exact (g.subset_l Z hw m.trans tv src dst ss ab).mp sub
  have vs := v_subset_mem_l I rank (ZF.v_ordinal_mem_l I Z rank bt) sv
  obtain ⟨wf, ext⟩ := h.well_l Z hw (a := s) (r := r) ag rank read ss rr vs iso
  obtain_dep ⟨L, F, out⟩ := wc_iso_exists_l l (ZF.separates_l W) wf ext
  obtainₛ _, rev := ⟪invₛ(F)⟫ via W, (out.bijection_l l)
  obtainₛ _, inc := ⟪s ↪ v⟫ using J via W, (fun x xs => sv x.val xs)
  have size := ZF.exists_compositionInjection W J rev.1 inc
  obtain_dep ⟨U, hu⟩ := ZF.v_exists_l J W card.1
  have vu : D.mem v u := Eq.mpr (congrArg (M.mem β) ut) bt
  have lu := ZF.rk_transitive_mem_l J W out.transitive card vu size hu
  have rank' : V_d I u.val V := ut.symm ▸ rank
  have lv := (rk_image_mem_l W Z e im.inj im.full hu rank' L).mp lu
  let env : Env D 4 := ⟨fun i => [s,r,L,F].get i, fun _ => s⟩
  have code : Wc_iso_d S' R' L.val F.val :=
    (wc_iso_sat_l Z.1 (image_env_l e env) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e im.inj im.full (wc_iso_delta_l ..) env).mp
        ((wc_iso_sat_l W.1 env (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr out))
  obtainₛ Q, sq := ⟪S' ×ₖ L.val⟫
  have fv := v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim vs lv sq) (B := F.val)
    (fun p pf => (sq p).mpr (code.function.1 p pf))
  let φ : Formula 1 3 := Formula.existsMem (.bound 0) (Formula.existsMem (.bound 1)
    (wc_iso_m (.bound 3) (.bound 4) (.bound 1) .newest))
  let ρ (D s r : M.Domain) : Env M 3 := ⟨Fin.cases D (Fin.cases s (fun _ => r)), fun _ => D⟩
  have sat D s r : Formula.satisfies (ρ D s r) φ ↔ ∃ U, M.mem U D ∧ ∃ g, M.mem g D ∧ Wc_iso_d s r U g := by
    simp only [φ, Formula.satisfies_existsMem_iff, wc_iso_sat_l Z.1]; rfl
  have rel := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.existsMem _ (.existsMem _ (wc_iso_delta_l ..))) (ρ A S R) (ρ G S' R')
    (Fin.cases ag (Fin.cases ss (fun _ => rr)))
  obtain_dep ⟨T', ta, f', fa, iso'⟩ := (sat A S R).mp (rel.mpr ((sat G S' R').mpr
    ⟨L.val, (read _ lv).mpr L.property, F.val, (read _ fv).mpr F.property, code⟩))
  have et := iso'.unique_l Z iso
  have ef := iso'.graph_unique_l Z iso
  subst T' f'
  obtain_dep ⟨H, th⟩ := m.value_l (h.subLevel _ ta)
  obtain_dep ⟨g, fg⟩ := m.value_l (h.subLevel _ fa)
  have eq := (h.iso_image_l Z hw ss rr th fg iso).unique_l Z code
  exact ⟨ta, fa, β, L.val, ab, eq ▸ th, code.transitive, dj_core_small_l Z hw (a := L) (d := v) size⟩

theoremₛ fixed_collapse_l .. (ss : Rd_entry_d S S j) (rr : Rd_entry_d R R j)
    (ta : M.mem T A) (fa : M.mem f A) (size : M.CardinalLessOrEqual I T μ) (iso) :
    Rd_entry_d T T j ∧ ∀ x, M.mem x T → Rd_entry_d x x j := by
  have m := h.toLr_map_d
  obtain_dep ⟨U', tu⟩ := m.value_l (h.subLevel _ ta)
  obtain_dep ⟨g', fg⟩ := m.value_l (h.subLevel _ fa)
  have eq := (h.iso_image_l Z hw ss rr tu fg iso).unique_l Z iso
  have tt : Rd_entry_d T T j := eq ▸ tu
  exact ⟨tt, (m.fixed_l Z hw iso.transitive (fun x xt => (h.capture tt size x xt).imp fun _ p => p.2)).2⟩

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
