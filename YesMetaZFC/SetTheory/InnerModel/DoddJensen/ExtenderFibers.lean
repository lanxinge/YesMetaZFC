import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCritical

/-! # 双坐标关系的测度纤维
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_base_d
variable (s : Dj_base_d k κ X U δ Y V j)
include s

/-- 任意可检验的矩阵可取为方块的子集，因而它的两端纤维都由指标序数所界。 -/
theoremₛ bounded_matrix_l {R} (mat : Dj_matrix_in_d κ X R) :
    ∃ E D, Rd_entry_d E D j ∧ (∀ i t, Rd_entry_d i t E → M.mem i κ) ∧
      (∀ i t, Rd_entry_d i t D → M.mem i δ) ∧
      ∀ i, M.mem i κ → ∀ t, M.mem t κ → (Rd_entry_d i t E ↔ R i t) := by
  obtain_dep ⟨L, lx, read⟩ := mat
  obtain_dep ⟨_, _, _, _, sx, sy, m⟩ := s.graph
  obtain_dep ⟨_, _, lev⟩ := s.level
  have kx := m.inject.1.input_mem_of_pairMember s.move
  obtain_dep ⟨Q, qx, sq⟩ := (s.closed_l Z).exists_l k .prod kx kx kx
  obtain_dep ⟨Q', _, qq⟩ := m.inject.1.2.2 Q qx
  obtain_dep ⟨L', _, ll⟩ := m.inject.1.2.2 L lx
  have sq' := (m.rud_l I k sx sy (ja_value_trans_l K lev) s.trans .prod s.move s.move s.move qq).mp sq
  let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have sat x p : φ.denote (ρ x) p ↔ M.mem p x := readₛ Formula.satisfies_mem_iff ..
  obtain_dep ⟨E, D, ed, cut, cut'⟩ := (s.frame_l Z).separate_l Z qq φ (ρ L) (ρ L') (fun _ => ll)
  have bound {Q a U L} (sq : Rd_fun_d .prod a a a Q)
      (sep : ∀ p, M.mem p U ↔ M.mem p Q ∧ φ.denote (ρ L) p) :
      ∀ i t, Rd_entry_d i t U → M.mem i a := by
    rintro i t ⟨p, pair, pu⟩
    obtain_dep ⟨_, _, ha, _, tag⟩ := (sq p).mp ((sep p).mp pu).1
    exact (kpair_injective_l M tag pair).1 ▸ ha
  refine ⟨E, D, ed, bound sq cut, bound sq' cut', fun i ik t tk => Iff.trans ?_ (read i ik t tk)⟩
  exact ⟨fun ⟨p, tag, pe⟩ => ⟨p, tag, (sat L p).mp ((cut p).mp pe).2⟩,
    fun ⟨p, tag, pl⟩ => ⟨p, tag, (cut p).mpr ⟨(sq p).mpr ⟨i, t, ik, tk, tag⟩, (sat L p).mpr pl⟩⟩⟩

/-- 全部纤维组成一个集合，在这个集合上取谓词迹即可同时计算每个坐标的测度值。 -/
theoremₛ fiber_l {E D} (ed : Rd_entry_d E D j) :
    ∃ R S, Rd_entry_d R S j ∧
      (∀ i, M.mem i R ↔ M.mem i κ ∧ ∃ x, M.mem x U ∧ Rd_fiber_d E i x) ∧
      (∀ i, M.mem i S ↔ M.mem i δ ∧ ∃ x, M.mem x V ∧ Rd_fiber_d D i x) := by
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := s.graph
  obtain_dep ⟨_, oa, lx⟩ := s.level
  have ex := m.inject.1.input_mem_of_pairMember ed
  have kx := m.inject.1.input_mem_of_pairMember s.move
  have tx := ja_value_trans_l K lx
  have cl := ja_value_closed_l K oa lx
  obtain_dep ⟨P, px, fibers⟩ := cl.1.exists_l k .fibers ex kx ex
  obtain_dep ⟨Q, cut⟩ := ra_cut_exists_l k U P
  obtain_dep ⟨P', _, pp⟩ := m.inject.1.2.2 P px
  obtain_dep ⟨Q', _, qq⟩ := m.inject.1.2.2 Q (cl.2 P px Q cut)
  have fibers' := (m.rud_l I k src dst tx s.trans .fibers ed s.move ed pp).mp fibers
  have cut' := (m.cut_l I k src dst tx s.trans pp qq).mp cut
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_fiber0_m (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (rd_fiber0_delta_l ..) }
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have sat a b i : φ.denote (ρ a b) i ↔ ∃ v, M.mem v a ∧ Rd_fiber_d b i v := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, rd_fiber0_sat_l Z.1]
    rfl
  obtain_dep ⟨R, S, rs, sep, sep'⟩ := (s.frame_l Z).separate_l Z s.move φ (ρ Q E) (ρ Q' D) (Fin.cases qq (fun _ => ed))
  have law {P Q U κ R E} (hp : Rd_fun_d .fibers E κ E P) (hq : Ra_cut_d U P Q)
      (hr : ∀ i, M.mem i R ↔ M.mem i κ ∧ φ.denote (ρ Q E) i) i := (hr i).trans
    (and_congr_right fun hi => (sat Q E i).trans (show (∃ x, M.mem x Q ∧ Rd_fiber_d E i x) ↔
      ∃ x, M.mem x U ∧ Rd_fiber_d E i x from exists_congr fun x =>
        ⟨fun h => ⟨(hq.1 x h.1).2, h.2⟩, fun h => ⟨hq.2 x ((hp x).mpr ⟨i, hi, h.2⟩) h.1, h.2⟩⟩))
  exact ⟨R, S, rs, law fibers cut sep, law fibers' cut' sep'⟩

end Dj_base_d

end YesMetaZFC.SetTheory.InnerModel
