import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Order
import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.Model.Forcing.Homogeneous.HOD

/-! # 泛型商中的地嵌入与任意函数名称的坐标矩阵 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 将当前泛型和一份规范嵌入的证据保持在同一解释中。 -/
structure World (z : M.Models ZF) (B R : M.Domain) (U : M.Domain → Prop)
    (b : M.Domain) (e : M.Domain → Name_quot_l M B R B U) : Prop where
  order : Lv_order_d M B R
  generic : Generic_d M B R B U
  chosen : U b
  checks : ∀ a t, Check_d M b a t → Qval_d M B R B U t (e a)
  full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y
  inj : Function.Injective e

variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

theoremₛ world_l (z : M.Models ZF) (O : Lv_order_d M B R) (G : Generic_d M B R B U) :
    ∃ b e, World z B R U b e := by
  obtain ⟨b, hb⟩ := G.inhabited
  obtain ⟨e, c, f, i⟩ := check_map_l (O.cond_l z) z G hb
  exact ⟨b, e, O, G, hb, c, f, i⟩

namespace World
variable (W : World z B R U b e)
include W

theorem cond : Cond_order_d M B R B := W.order.cond_l z
theorem inB : M.mem b B := (W.generic.proper b W.chosen).1
theorem zf : (E).Models ZF := preserves_zf_l W.cond z W.generic

theoremₛ ground_l (a : M.Domain) : Gval_d M B R B U a (e a) :=
  (gval_check_map_l W.cond z W.generic W.chosen e W.checks a (e a)).mpr rfl

theoremₛ ground_iff_l (a : M.Domain) (y : (E).Domain) : Gval_d M B R B U a y ↔ e a = y :=
  gval_check_map_l W.cond z W.generic W.chosen e W.checks a y

theoremₛ entry_l (a x g : M.Domain) : Entry_d M a x g ↔ Entry_d E (e a) (e x) (e g) :=
  image_entry_iff_l e W.inj W.full (KP.exists_pair (ZF.modelsKP z)) W.zf.1 a x g

theoremₛ member_l (a x : M.Domain) : M.mem x a ↔ e x ∈ e a :=
  ⟨fun h => (W.full _ _).mpr ⟨x, h, rfl⟩, fun h => by
    obtain ⟨y, m, eq⟩ := (W.full a _).mp h
    exact W.inj eq ▸ m⟩

end World

/-- 由规范名称的唯一性和关系力迫的正则性得到旧值标签的正则性。 -/
theoremₛ old_regular_l (z : M.Models ZF) (O : Cond_order_d M B R B)
    (hb : M.mem b B) {τ} (hτ : Name_d M B τ) (i x : M.Domain) :
    Regular_d M B R B (fun P => Old_value_d M B R B b τ P i x) := by
  refine ⟨old_value_lower_l O z hb hτ, ?_⟩
  intro P m ne d
  obtain ⟨s, cs, ns, us⟩ := zf_check_l M z hb i
  obtain ⟨t, ct, nt, ut⟩ := zf_check_l M z hb x
  refine ⟨s, cs, t, ct, (rel_force_regular_l O z hτ ns nt).2 P m ne ?_⟩
  intro Q q
  obtain ⟨V, v, a, h, c, g, y⟩ := d Q q
  have e := us a h
  have f := ut c g
  subst a
  subst c
  exact ⟨V, v, y⟩

/-- 直接由任意集合函数名称分离地面三元表，单值和稠密性均由力迫定理给出。 -/
theoremₛ name_table_l (z : M.Models ZF) (O : Lv_order_d M B R) (hb : M.mem b B)
    (hp : Below_d M B R B p b) {s t τ} (cs : Check_d M b κ s) (ct : Check_d M b X t)
    (fn : Fn_name_d M B R B p s t τ) :
    ∃ C, Lv_rows_d M B κ X C p ∧ ∀ P i x, Lc_val_d M C P i x ↔
      M.mem P B ∧ M.mem i κ ∧ M.mem x X ∧ Old_value_d M B R B b τ P i x := by
  letₛ D := ⟪κ × X⟫ using K
  letₛ C := ⟪P, u ∈ (B ∪ D as Y) | P ∈ B ∧ u ∈ D ∧
    ∃ i x, kpair_sat_l(u, i, x) ∧ Old_value_d(B, R, B, b, τ, P, i, x)⟫ using K with hC, rel
  have g := table_l z (P := Old_value_d M B R B b τ) hD hY rel
  have order := O.cond_l z
  refine ⟨C, ⟨hp.1, ?_, ?_⟩, g⟩
  · intro P m Q q l i x v
    obtain ⟨_, h, k, y⟩ := (g P i x).mp v
    exact (g Q i x).mpr ⟨q, h, k, old_value_lower_l order z hb fn.2.2.1 P Q m
      (O.below_l z m q l) y⟩
  · intro T m d
    have tp := O.below_l z hp.1 m d
    have tb := below_trans_l order hb tp hp
    refine ⟨fun i x v => ⟨((g _ _ _).mp v).2.1, ((g _ _ _).mp v).2.2.1⟩, ?_, ?_, ?_⟩
    · intro i x y v w
      exact old_value_unique_l order z fn hp.1 hb tp tb
        ((g _ _ _).mp v).2.2.2 ((g _ _ _).mp w).2.2.2
    · intro i h
      obtain ⟨Q, q, x, a, v⟩ := old_value_dense_l order z fn hb hp cs ct h T tp
      exact ⟨Q, q.1, O.sub_l q.2.2, x, (g _ _ _).mpr ⟨q.1, h, a, v⟩⟩
    · intro i h x n dense
      refine (g _ _ _).mpr ⟨m, h, n, (old_regular_l z order hb fn.2.2.1 i x).2 T m tp.2.1 ?_⟩
      intro P v
      obtain ⟨Q, q, l, y⟩ := dense P v.1 (O.sub_l v.2.2)
      exact ⟨Q, O.below_l z v.1 q l, ((g _ _ _).mp y).2.2.2⟩

end YesMetaZFC.Model.Forcing.Internal.Laver
