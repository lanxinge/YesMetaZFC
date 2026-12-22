import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMap

/-! # 含生成见证的传递容器
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α L X t w : M.Domain}

variable (l : M.Models KP) in
/-- 所有生成数据由一个传递集合界定。谓词只在这个集合上取值。 -/
set_predicate Ra_box_d / ra_box_m (A t w) in M using l, l.1 :=
  ⟪Formula.satisfies_isTransitive_iff(w) ∧ ∃ a ∈ w, ∃ B ∈ w, ∃ H ∈ w, ∃ n ∈ w, ∃ F ∈ w,
    ∃ T ∈ w, ∃ D ∈ w, Ra_cut_d(A,T,D) ∧ Ra_generation_d(D,t,a,B,H,n,F,T)⟫

theoremₛ ra_box_delta_l {n} (A t w : Term n) : (ra_box_m A t w).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (ra_cut_delta_l ..) (ra_generation_delta_l ..)

theoremₛ ra_box_local_l {S D} (sw : ∀ T, M.mem T w → M.MemberSubset T S)
    (cut : Ra_cut_d A S D) : Ra_box_d A t w ↔ Ra_box_d D t w := by
  have agree {T R} (tw : M.mem T w) : Ra_cut_d A T R ↔ Ra_cut_d D T R := by
    rw [ra_cut_iff_l, ra_cut_iff_l]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun xt =>
      ((ra_cut_iff_l.mp cut x).trans (and_iff_right (sw T tw x xt))).symm)
  constructor
  · rintro ⟨tr, a, aw, B, bw, H, hw, n, nw, F, fw, T, tw, U, uw, cu, gen⟩
    exact ⟨tr, a, aw, B, bw, H, hw, n, nw, F, fw, T, tw, U, uw, (agree tw).mp cu, gen⟩
  · rintro ⟨tr, a, aw, B, bw, H, hw, n, nw, F, fw, T, tw, U, uw, cu, gen⟩
    exact ⟨tr, a, aw, B, bw, H, hw, n, nw, F, fw, T, tw, U, uw, (agree tw).mpr cu, gen⟩

theoremₛ ra_box_sound_l (Z : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet X) (wx : M.mem w X) (h : Ra_box_d A t w) : Ra_covered_d A X t := by
  obtain_dep ⟨_, _, _, B, bw, _, _, _, _, _, _, _, _, _, _, cut, gen⟩ := h
  balance [ra_generation_sound_l, tr]

/-- 一个集合及其所有成员共用同一份传递见证界。 -/
theoremₛ ra_box_uniform_l (Z hw)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (tx : M.mem t X) :
    ∃ w, M.mem w X ∧ ∀ x, x = t ∨ M.mem x t → Ra_box_d A x w := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨a, B, H, n, F, T, D, cut, gen⟩ := ra_generation_uniform_l Z hw oa lx tx
  let v : Fin 7 → {x // M.mem x X} := fun i => [a,B,H,n,F,T,D].get i
  let l := (List.ofFn v).map Subtype.val
  obtain_dep ⟨S, sx, ts, _⟩ := ja_transitive_enclosure_l Z lx tx
  obtain_dep ⟨w, wx, tr, _, all⟩ := rd_finite_enclosed_l k
    (ja_value_closed_l (ZF.models_kpi_l Z) oa lx).1 sx ts l (by
      intro z zl
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp zl
      exact ja_transitive_enclosure_l Z lx u.property)
  have mem i := all (v i).val (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
  exact ⟨w, wx, fun x hx => ⟨tr, a.val, mem 0, B.val, mem 1, H.val, mem 2, n.val, mem 3,
    F.val, mem 4, T.val, mem 5, D.val, mem 6, cut, gen x hx⟩⟩

theoremₛ Spred_s0map_d.box_minimum_l (Z) {B β Y P a b c R d S j u}
    (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
    (op : M.IsOrdinal α) (ol : Ra_order_value_d A α X L) (oq : M.IsOrdinal β) (ord : Ra_order_value_d B β Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tu : Rd_entry_d t u j) {v} (wv : Rd_entry_d w v j)
    (val : Ra_box_d A t w) (least : ∀ z, M.mem z X → Rd_entry_d z w L → ¬ Ra_box_d A t z) :
    Ra_box_d B u v ∧ ∀ z, M.mem z Y → Rd_entry_d z v P → ¬ Ra_box_d B u z := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have wx := f.inject.1.input_mem_of_pairMember wv
  obtain_dep ⟨T, _, U, _, wt, lo, hi, tU, _⟩ := f.order_segment_l Z oa lx ob ly op ol oq ord sx sy wx
  obtain_dep ⟨C, cx, tc, tc'⟩ := ja_transitive_enclosure_l Z lx (f.inject.1.input_mem_of_pairMember tU)
  obtain_dep ⟨D, _, cd⟩ := f.inject.1.2.2 C cx
  have td := (f.transitive_l I k sx sy tx ty cd).mp tc
  have ud := (f.mem_l k sx sy tU cd).mp tc'
  obtain_dep ⟨E, cut⟩ := ra_cut_exists_l k A C
  obtain_dep ⟨H, _, eh⟩ := f.inject.1.2.2 E ((ja_value_closed_l K oa lx).2 C cx E cut)
  have cut' := (f.cut_l I k sx sy tx ty cd eh).mp cut
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ra_box_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ ra_box_delta_l .. }
  let η (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have src z (zt : M.mem z T) : ψ.denote (η E t) z ↔ Ra_box_d A t z :=
    (show ψ.denote (η E t) z ↔ Ra_box_d E t z from readₛ ra_box_sat_l k ..).trans
      (ra_box_local_l (fun a az => tc a (tc z (tc T tc' z zt) a az)) cut).symm
  have dst z (zu : M.mem z U) : ψ.denote (η H u) z ↔ Ra_box_d B u z :=
    (show ψ.denote (η H u) z ↔ Ra_box_d H u z from readₛ ra_box_sat_l k ..).trans
      (ra_box_local_l (fun a az => td a (td z (td U ud z zu) a az)) cut').symm
  obtain ⟨good, first⟩ := f.minimum_l Z oa lx ob ly op ol oq ord sx sy ψ (η E t) (η H u)
    (Fin.cases eh (fun _ => tu)) wv ((src w wt).mpr val)
    (fun z zx zw h => least z zx zw ((src z ((lo.2 z w wt).mp zw).1).mp h))
  have vu := (f.mem_l k sx sy wv tU).mp wt
  exact ⟨(dst v vu).mp good,
    fun z zy zv h => first z zy zv ((dst z ((hi.2 z v vu).mp zv).1).mpr h)⟩

theoremₛ Spred_s0map_d.box_l (Z) {B β Y P a b c R d S j u}
    (hw) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y) (oq : M.IsOrdinal β) (ord : Ra_order_value_d B β Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tu : Rd_entry_d t u j) :
    ∃ v, (∃ w, Rd_entry_d w v j) ∧ M.mem v Y ∧ Ra_box_d B u v ∧
      ∀ z, M.mem z Y → Rd_entry_d z v P → ¬ Ra_box_d B u z := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨α, L, op, ol⟩ := ja_order_rep_l Z oa lx
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ ra_box_m (.bound 2) .newest (.bound 1)
    delta0 := deltaₛ ra_box_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => t⟩
  have read w : φ.denote ρ w t ↔ Ra_box_d A t w := readₛ ra_box_sat_l k ..
  obtain_dep ⟨w, wx, val, least⟩ := rw_fiber_min_exists_l k φ ρ (ra_order_coherence_l K op ol).2.1
    ((ra_box_uniform_l Z hw oa lx (f.inject.1.input_mem_of_pairMember tu)).imp fun v h =>
      ⟨h.1, (read v).mpr (h.2 t (.inl rfl))⟩)
  obtain_dep ⟨v, vy, wv⟩ := f.inject.1.2.2 w wx
  exact ⟨v,⟨w,wv⟩,vy,f.box_minimum_l Z oa lx ob ly op ol oq ord sx sy tu wv ((read w).mp val)
    (fun z zx zw good => least z zx zw ((read z).mpr good))⟩

end YesMetaZFC.SetTheory.InnerModel
