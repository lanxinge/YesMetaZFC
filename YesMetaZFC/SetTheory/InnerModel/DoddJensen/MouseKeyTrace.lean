import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseGeneratorTrace

/-! # 传递载体上比较记录的读回

只要求原像是 KP 模型。原像中的迭代历史在外部仍然是同一历史，
不要求内部用来比较的序数在背景中仍为正则基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v

theoremₛ Dj_key_d.image_l {M : Structure.{u}} {N : Structure.{v}} (l : N.Models KP) (k : M.Models KP)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y)
    {w θ F D X U a ρ p : N.Domain}
    (st : ∀ t, Dj_std1_d l w D X U ρ t → Dj_std1_d k (e w) (e D) (e X) (e U) (e ρ) (e t))
    (h : Dj_key_d l w θ F D X U a ρ p) :
    Dj_key_d k (e w) (e θ) (e F) (e D) (e X) (e U) (e a) (e ρ) (e p) := by
  have entry {f i j : N.Domain} := (image_entry_iff_l e ei full (KP.exists_pair l) k.1 i j f).mp
  obtain_dep ⟨oa, fin, op, t, β, L, Q, G, K, V, z, f, Y, P, c, R,
    std, step, rec, zero, leg, at', qt, cut, lev⟩ := h
  have hist := ((dj_history0_iff_l l).mp rec).image_l l k e ei full
  have at₁ : Dj_at_d (e Q) (e K) (e V) (e θ) (e θ) (e Y) (e P) (e c) (e R) :=
    ⟨entry at'.1, entry at'.2.1, entry at'.2.2.1,
      (smdl0_iff_l k).mpr (image_smdl_l e ei full l k ((smdl0_iff_l l).mp at'.2.2.2))⟩
  refine ⟨(KP.kp_ord_image_l l k e ei full).mp oa, ?_, ?_, e t, e β, e L, e Q, e G, e K, e V,
    e z, e f, e Y, e P, e c, e R, st t std, (image_successor_iff_l l k.1 e ei full).mp step,
    (dj_history0_iff_l k).mpr hist, ?_, (it_map_image_l l k e ei full).mp leg, at₁,
    entry qt, cut.image_l e ei full, lev.image_l e ei full⟩
  · obtain_dep ⟨n, nw, g, inj⟩ := fin
    exact ⟨e n, (image_member_l e ei full).mpr nw, e g, KP.kp_injection_image_l l k e ei full inj⟩
  · intro y hy
    obtain_dep ⟨i, hi, rfl⟩ := (full p y).mp hy
    exact (KP.kp_ord_image_l l k e ei full).mp (op i hi)
  · intro y hy
    obtain_dep ⟨i, hi, _⟩ := (full z y).mp hy
    exact zero i hi

variable {M : Structure.{u}} {B : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KP)
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
variable {w : N.Domain} (hw : M.IsOmega w.val)
include tr hw

omit hw l in
theoremₛ rt_triple_image_l {s a b c : N.Domain} (h : Rd_triple_d s a b c) :
    Rd_triple_d s.val a.val b.val c.val := by
  obtain_dep ⟨p, hp, hs⟩ := h
  exact ⟨p.val, image_kpair_l e (rt_model_full_l tr ne) hp, image_kpair_l e (rt_model_full_l tr ne) hs⟩

theoremₛ Dj_mouse_key_d.read_l {θ F s i}
    (mouse : Dj_mouse_code_d k w.val s.val)
    (all : ∀ D X U, Rd_triple_d s D X U → Dj_hulls_d l w D X U)
    (h : Dj_mouse_key_d l w θ F s i) : Dj_mouse_key_d k w.val θ.val F.val s.val i.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  obtain_dep ⟨D, X, U, code, m, ⟨μ, mt, f, inj⟩, a, ρ, p, mark, key⟩ := h
  have tag := rt_triple_image_l tr ne code
  obtain_dep ⟨_, _, _, c, mouse⟩ := mouse
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tag c
  exact ⟨D.val, X.val, U.val, tag, mouse,
    ⟨μ.val, mt, f.val, KP.kp_injection_image_l l k e ei (rt_model_full_l tr ne) inj⟩,
    a.val, ρ.val, p.val, rt_triple_image_l tr ne mark, key.image_l l k e ei (rt_model_full_l tr ne)
      (fun _ => (all D X U code).standard_l Z tr ne l hw m.2.2.1)⟩

omit hw l in
theoremₛ Dj_tuple_lt_d.read_l {x y : N.Domain} (h : Dj_tuple_lt_d x y) : Dj_tuple_lt_d x.val y.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  obtain_dep ⟨a, ρ, p, b, σ, q, u, v, cmp⟩ := h
  refine ⟨a.val, ρ.val, p.val, b.val, σ.val, q.val, rt_triple_image_l tr ne u, rt_triple_image_l tr ne v, ?_⟩
  exact cmp.imp id (fun h => ⟨congrArg e h.1, h.2.imp id fun g => ⟨congrArg e g.1,
    (Op_lt_d.image_iff_l e ei (rt_model_full_l tr ne) (p := p) (q := q)).mpr g.2⟩⟩)

end YesMetaZFC.SetTheory.InnerModel
