import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGenerationBox

/-! # 扩张坍塌仍是相对 Jensen 层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 用目标层的规范良序选取含生成证书的传递容器。 -/
theoremₛ Dj_present_d.box_family_l {L D W p g} (hw : M.IsOmega ω)
    (ok : M.IsOrdinal κ) (pres : Dj_present_d k ω κ L U δ D W p A)
    (pool : Dj_pool_d k ω κ A G) (gg : M.mem g G) :
    ∃ h, M.mem h G ∧ ∀ i x y, Rd_entry_d i x g → Rd_entry_d i y h → Ra_box_d W x y := by
  obtain ⟨s, level, cd, cw, _, ran⟩ := pres.base_l Z
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := s.graph
  obtain_dep ⟨a, oa, ll⟩ := s.level
  obtain_dep ⟨b, ob, ld⟩ := level
  obtain_dep ⟨β, P, oβ, order, cp⟩ := cw.order_l Z hw ob ld
  have wo := (ra_order_coherence_l K oβ order).2.1
  obtain ⟨fg, cg⟩ := (pool _).mp gg
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (ra_box_m (.bound 5) .newest (.bound 2)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (ra_box_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases g (fun _ => W)), fun _ => D⟩
  have read y i : φ.denote ρ y i ↔ ∃ x, M.mem x D ∧ Rd_entry_d i x g ∧ Ra_box_d W x y := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, ra_box_sat_l k]
    rfl
  have sat {i x y} (ix : Rd_entry_d i x g) (val : φ.denote ρ y i) : Ra_box_d W x y := by
    obtain_dep ⟨v, _, iv, box⟩ := (read y i).mp val
    exact (fn0_function_l k fg).1.2 i v x iv ix ▸ box
  have ex i (ik : M.mem i κ) : ∃ v, M.mem v A ∧ Rw_fiber_min_d (φ.denote ρ) D P v i := by
    obtain_dep ⟨x, xa, ix⟩ := fg.2.1 i ik
    obtain_dep ⟨u, ux⟩ := (ran x).mp xa
    obtain_dep ⟨v, inA, vd, box, min⟩ := m.box_l Z hw oa ll ob ld oβ order src dst ux
    exact ⟨v, (ran v).mpr inA, vd, (read v i).mpr ⟨x, m.inject.1.output_mem_of_pairMember ux, ix, box⟩,
      fun z zd zv hz => min z zd zv (sat ix hz)⟩
  obtain_dep ⟨h, ch, fh, pick⟩ := (dj_core_ordinal_l Z (ω := ω) κ ok).choice_l Z hw cd cp wo φ ρ
    (Fin.cases cd (Fin.cases cg (fun _ => cw))) (fun i ik => (ex i ik).imp fun _ q => ⟨q.2.1, q.2.2.1⟩)
  refine ⟨h, (pool h).mpr ⟨fh.retarget_l ?_, ch⟩, fun i _ y ix iy => sat ix (pick i y iy).2.1⟩
  intro i y iy
  obtain_dep ⟨v, va, min⟩ := ex i (fh.bound_l iy).1
  exact rw_fiber_min_unique_l k wo min (pick i y iy) ▸ va

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q L D W p : M.Domain} (pool : Dj_pool_d k ω κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → Dj_core_d k ω R → M.mem R X)
  (choice : Dj_choice_d κ X G) (origin : ∀ a, M.mem a U → M.MemberSubset a κ)
  (target : ∀ a, M.mem a V → M.MemberSubset a δ) (pres : Dj_present_d k ω κ L U δ D W p A)
include s pool sq full choice origin target pres

/-- 生成证书与容器上的谓词迹一同搬运，由所有元素的证书恢复整层。 -/
theoremₛ level_l : Ra_level_d V T := by
  have tr := s.trans_l Z
  have cl := s.closed_l Z pool sq full choice origin target pres
  apply ra_covered_level_l Z tr cl
  intro u ut
  obtain_dep ⟨t, tu⟩ := s.onto_l Z ut
  obtain_dep ⟨g, gg, box⟩ := pres.box_family_l Z s.omega s.limit.1 pool t.member
  obtain_dep ⟨r, rg, cut⟩ := pres.cut_family_l Z s.omega s.limit.1 pool gg
  obtain_dep ⟨w, wt, gw⟩ := s.value_l Z ⟨g, t.pt, gg, t.index⟩
  obtain_dep ⟨v, _, rv⟩ := s.value_l Z ⟨r, t.pt, rg, t.index⟩
  have wv := s.cut_l Z pool sq full choice origin target pres t.index gg rg gw rv
    ((s.principal_l Z t.index).mono_l fun i _ => cut i)
  let φ := ra_box_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔ Ra_box_d a b c := ra_box_sat_l k ..
  have test := s.los_l Z choice (φ := φ) (ra_box_delta_l ..) (ra_box_m_freeClosed _ _ _ rfl rfl rfl)
    t.pt t.index (Fin.cases r (Fin.cases t.fn (fun _ => g))) (Fin.cases rg (Fin.cases t.member (fun _ => gg)))
    (ρ v u w) (Fin.cases rv (Fin.cases tu (fun _ => gw)))
  obtain_dep ⟨i, ik, hi⟩ := s.realize_l Z (s.principal_l Z t.index) test
  obtain_dep ⟨a, _, ia⟩ := (s.functions _ rg).2.1 i ik
  obtain_dep ⟨b, _, ib⟩ := (s.functions _ t.member).2.1 i ik
  obtain_dep ⟨c, _, ic⟩ := (s.functions _ gg).2.1 i ik
  have h := box i b c ib ic
  have val := (ra_box_local_l h.1 (cut i c a ic ia)).mp h
  have move := hi (ρ a b c).bound (Fin.cases ia (Fin.cases ib (fun _ => ic)))
  have cert := (read v u w).mp (move.mp ((Formula.closed_env_l φ (ra_box_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ := ρ a b c) (η := ⟨(ρ a b c).bound, fun _ => i⟩) rfl).mp ((read a b c).mpr val)))
  exact ra_box_sound_l Z s.omega tr wt ((ra_box_local_l cert.1 wv).mpr cert)

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
