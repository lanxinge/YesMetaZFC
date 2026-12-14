import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerAlgebra

/-! # 有界公式、固定参数和原测度的序列解释
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_tower_d
variable (t : Dj_tower_d k Λ ω κ L U δ V j X Y H)
include t


private theoremₛ empty_l : ∃ R, Dj_good_d Λ ω δ j H R := by
  obtain_dep ⟨o, zero, ow⟩ := t.omega.1.1
  obtainₛ B, fn, read := ⟪ω ↦ o⟫ using I via ow
  have none x y : ¬ Rd_entry_d x y o := fun ⟨p, _, po⟩ => zero p po
  refine ⟨o, (dj_good_iff_l).mpr ⟨o, B, ow, ?_⟩⟩
  intro a _
  have e := (read a.i o).mpr ⟨a.iw, rfl⟩
  have ok := t.limit.1
  have ok' := ok.empty_mem_of_nonempty k t.limit.2.1 zero
  refine ⟨o, ⟨e, fun S h => fn.1.2 a.i S o h e⟩, t.host.trans_l Z κ t.host.1 o ok',
    fun x y u v _ _ => iff_of_false (none x y) (none u v), ?_⟩
  intro i _ _ T it
  obtain rfl := ((read i T).mp it).2
  intro ξ xd _ _ _ _ u v _ _
  exact ((t.root.frame_l Z).principal_l Z xd).mono_l fun _ _ x y _ _ => iff_of_false (none x y) (none u v)

/-- 一个固定参数可与两枚变化的标签同时检验。 -/
theoremₛ bounded_l {d} (dl : M.mem d L) {φ} (b : φ.IsDelta0) (c : φ.FreeClosed)
    (P : M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ (ρ : Env M 3), Formula.satisfies ρ φ ↔ P (ρ.bound 2) (ρ.bound 1) (ρ.bound 0)) :
    Rj_rel_d L (Dj_good_d Λ ω δ j H) (P d) := by
  obtain_dep ⟨_, r⟩ := t.empty_l Z
  let e : Fin 3 → Term 7 := Fin.cases .newest (Fin.cases (.bound 1) (fun _ => .bound 6))
  let ψ : Delta0BinarySchema 5 := {
    code := closedₛ[(Definitional.Formula.freeClosed_bind_iff_of_closed e
        (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) φ).mpr c] φ.bind e
    delta0 := deltaₛ b.bind_l e }
  let ρ (u x y : M.Domain) : Env M 3 := ⟨Fin.cases y (Fin.cases x (fun _ => u)), fun _ => x⟩
  apply t.operate_l Z r r dl ψ (fun _ _ _ _ => P)
  · intro D W A B u x y
    simp only [ψ, schema_eval, Formula.satisfies_bind]
    exact read _
  · intro a a' _ v _ x y z w xz yw
    have m := (t.base_l Z a').delta_l Z b c (ρ d x y) (ρ v.c z w) (Fin.cases yw (Fin.cases xz (fun _ => v.par)))
    exact (read (ρ d x y)).symm.trans (m.trans (read (ρ v.c z w)))
  · intro a b' c' _ v w _ vw T T' _ src dst
    refine t.law_l Z vw.succ src dst ?_
    intro ξ xd f fg g gg u z fu gz
    have s := (t.step b' c' vw.succ).ext
    obtain_dep ⟨d', h, dd, hg, con, hw⟩ := t.constant_l Z vw.succ xd w.par
    have eq := ((t.base_l Z b').inject_l Z).1.1.2 d d' v.c dd v.par
    subst d'
    let q : Fin 3 → M.Domain := Fin.cases g (Fin.cases f (fun _ => h))
    have hit := s.los_l Z (t.choice_l Z b') b c ξ xd q (Fin.cases gg (Fin.cases fg (fun _ => hg)))
      (ρ w.c u z) (Fin.cases gz (Fin.cases fu (fun _ => hw)))
    refine (s.inter_l Z (s.principal_l Z xd) hit).mono_l ?_
    intro i hi x y ix iy
    let p : Fin 3 → M.Domain := Fin.cases y (Fin.cases x (fun _ => v.c))
    have val := hi.2 p (Fin.cases iy (Fin.cases ix (fun _ => con i hi.1)))
    exact (read ⟨p, fun _ => i⟩).symm.trans (val.trans (read (ρ w.c u z)))

theoremₛ predicate_l : Rj_rel_d L (Dj_good_d Λ ω δ j H) (fun x _ => M.mem x U) := by
  obtain_dep ⟨_, r⟩ := t.empty_l Z
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ .mem (.bound 1) (.bound 3)
    delta0 := deltaₛ .mem .. }
  apply t.operate_l Z r r (t.index_l Z) φ (fun _ A _ _ _ x _ => M.mem x A)
  · intro D W A B c x y
    simp only [φ, schema_eval, Formula.satisfies_mem_iff]; rfl
  · intro a b _ _ _ x _ u _ xu _
    obtain_dep ⟨_, _, _, _, src, dst, p⟩ := (t.base_l Z b).graph
    exact p.pred_l k src dst xu
  · intro a b c _ _ _ _ bc T T' _ src dst
    refine t.law_l Z bc.succ src dst ?_
    intro ξ xd f fg g _ u v fu _
    have step := t.step b c bc.succ
    obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
    let x : Dj_term_m b.G δ := ⟨f, ξ, fg, xd⟩
    have hit := step.ext.measure_l Z (t.pool_l Z b) sq (t.square sq) (x := x)
      (t.choice_l Z b) t.origin t.target (t.present_l Z b) fu
    have ud := step.ext.bound_l Z (x := x) fu
    exact hit.mono_l fun _ h y _ iy _ => (h y iy).trans
      (((ra_cut_iff_l.mp step.cut u).trans (and_iff_right ud)).symm)

theoremₛ trans_l : M.TransitiveSet L := by
  obtain_dep ⟨_, _, iw⟩ := t.omega.1.1
  obtain_dep ⟨a, _⟩ := t.log.node_l Z iw
  obtain_dep ⟨_, _, lev⟩ := (t.base_l Z a).level
  exact ja_value_trans_l K lev

theoremₛ pair_l {x y z} (xl : M.mem x L) (yl : M.mem y L) (p : KPair_d M z x y) : M.mem z L := by
  obtain_dep ⟨_, _, iw⟩ := t.omega.1.1
  obtain_dep ⟨a, _⟩ := t.log.node_l Z iw
  exact (t.base_l Z a).closed_l Z .opair x y x xl yl xl z (rd_opair_value_l Z.1 p)

theoremₛ algebra_l : Rj_algebra_d κ L (Dj_good_d Λ ω δ j H) := by
  refine ⟨t.trans_l Z, fun x y z hx hy h => t.pair_l Z hx hy h, t.index_l Z, t.limit.2.1,
    fun d hd φ b c P read => t.bounded_l Z hd b c P read, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ r s => dj_tower_comp_l Z t r s
  · exact fun _ _ r s => dj_tower_and_l Z t r s
  · exact fun _ r => dj_tower_neg_l Z t r
  · exact fun _ r => dj_tower_flip_l Z t r

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel
