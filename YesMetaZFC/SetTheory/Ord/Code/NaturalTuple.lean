import YesMetaZFC.SetTheory.Ord.Code.FiniteCertificate
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound

/-! # 自然数四元组的有界读回

规则号与三个坐标使用三次原序数配对。只要外层码在给定的自然数方块内，
全部中间码及坐标也在方块内。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

set_predicate Oc_quad_d / oc_quad_m[𝒞] (a b c d z) in M using J :=
  ⟪∃ x y, Oc_pair_d(c, d, y) ∧ Oc_pair_d(b, y, x) ∧ Oc_pair_d(a, x, z)⟫

set_predicate Oc_sq_quad_d / oc_sq_quad_m (t X P a b c d z) in M :=
  ⟪∃ x ∈ t, ∃ y ∈ t, Oc_sq_entry_d(X, P, c, d, y) ∧
    Oc_sq_entry_d(X, P, b, y, x) ∧ Oc_sq_entry_d(X, P, a, x, z)⟫

theorem oc_sq_quad_delta_l {n} (t X P a b c d z : Term n) : (oc_sq_quad_m t X P a b c d z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (oc_sq_entry_delta_l ..)
    (.conj (oc_sq_entry_delta_l ..) (oc_sq_entry_delta_l ..))))

theorem oc_quad_exists_l (Z : M.Models ZF) {ω a b c d : M.Domain} (hw : M.IsOmega ω)
    (ha : M.mem a ω) (hb : M.mem b ω) (hc : M.mem c ω) (hd : M.mem d ω) :
    ∃ z, M.mem z ω ∧ Oc_quad_d J a b c d z := by
  let o := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨y, hy⟩ := oc_pair_exists_l J Z (o.mem hc) (o.mem hd)
  have yw := oc_pair_natural_l J Z hw hc hd hy
  obtain_dep ⟨x, hx⟩ := oc_pair_exists_l J Z (o.mem hb) (o.mem yw)
  have xw := oc_pair_natural_l J Z hw hb yw hx
  obtain_dep ⟨z, hz⟩ := oc_pair_exists_l J Z (o.mem ha) (o.mem xw)
  exact ⟨z, oc_pair_natural_l J Z hw ha xw hz, x, y, hy, hx, hz⟩

theorem Oc_quad_d.injective_l (Z : M.Models ZF) {a b c d a' b' c' d' z : M.Domain}
    (e : Oc_quad_d J a b c d z) (f : Oc_quad_d J a' b' c' d' z) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain_dep ⟨x, y, hy, hx, hz⟩ := e
  obtain_dep ⟨x', y', hy', hx', hz'⟩ := f
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l J Z hz hz'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l J Z hx hx'
  exact ⟨rfl, rfl, oc_pair_injective_l J Z hy hy'⟩

local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem Oc_square_d.quad_l (Z : M.Models ZF) {t X η P a b c d z : M.Domain}
    (sq : Oc_square_d t X η P) (ha : M.mem a t) (hb : M.mem b t) (hc : M.mem c t) (hd : M.mem d t)
    (h : Oc_sq_quad_d t X P a b c d z) : Oc_quad_d I a b c d z := by
  obtain_dep ⟨x, hx, y, hy, p, q, r⟩ := h
  exact ⟨x, y, (sq.entry_l Z hc hd).mp p, (sq.entry_l Z hb hy).mp q, (sq.entry_l Z ha hx).mp r⟩

theorem Oc_quad_d.square_l (Z : M.Models ZF) {ω t X η P a b c d z : M.Domain}
    (hw : M.IsOmega ω) (ht : M.mem t ω) (sq : Oc_square_d t X η P)
    (ha : M.mem a ω) (hb : M.mem b ω) (hc : M.mem c ω) (hd : M.mem d ω)
    (hz : M.mem z t) (h : Oc_quad_d I a b c d z) :
    M.mem a t ∧ M.mem b t ∧ M.mem c t ∧ M.mem d t ∧ Oc_sq_quad_d t X P a b c d z := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  have below {a b c} (ha : M.mem a ω) (hb : M.mem b ω) (hc : M.mem c t) (p : Oc_pair_d I a b c) :
      M.mem a t ∧ M.mem b t :=
    ⟨KP.ordinal_mem_transitive_of_subset_l k (ow.mem ha) ((ow.mem ht).mem hc)
        (oc_pair_left_bound_l I Z hw ha hb p) (ow.mem ht).transitive hc,
      KP.ordinal_mem_transitive_of_subset_l k (ow.mem hb) ((ow.mem ht).mem hc)
        (oc_pair_right_bound_l I Z hw ha hb p) (ow.mem ht).transitive hc⟩
  obtain_dep ⟨x, y, p, q, r⟩ := h
  have yw := oc_pair_natural_l I Z hw hc hd p
  have xw := oc_pair_natural_l I Z hw hb yw q
  obtain ⟨at', xt⟩ := below ha xw hz r
  obtain ⟨bt, yt⟩ := below hb yw xt q
  obtain ⟨ct, dt⟩ := below hc hd yt p
  exact ⟨at', bt, ct, dt, x, xt, y, yt, (sq.entry_l Z ct dt).mpr p,
    (sq.entry_l Z bt yt).mpr q, (sq.entry_l Z at' xt).mpr r⟩

end YesMetaZFC.SetTheory
