import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 传递内类的包含映射

全体序数都在像中，成员像逐集合满。类的定义性与满足的理论在用到它们
的地方另行证明，单纯的传递绝对性不需要对类作额外假定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {P : Structure.{w}}

structure Im_d (e : N.Domain → M.Domain) : Prop where
  inj : Function.Injective e
  full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y
  ord : ∀ a, M.IsOrdinal a → ∃ b, e b = a

namespace Im_d
variable {e : N.Domain → M.Domain} (h : Im_d (M := M) (N := N) e)
include h

theorem mem_l {x a} : M.mem (e x) (e a) ↔ N.mem x a :=
  KP.kp_mem_image_l e h.inj h.full

theorem comp_l {f : P.Domain → N.Domain} (g : Im_d (M := N) (N := P) f)
    (l : N.Models KP) (k : M.Models KP) : Im_d (M := M) (N := P) (e ∘ f) := by
  refine ⟨h.inj.comp g.inj, ?_, ?_⟩
  · intro a y
    apply (h.full (f a) y).trans
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain_dep ⟨c, hc, rfl⟩ := (g.full a b).mp hb
      exact ⟨c, hc, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨f b, g.mem_l.mpr hb, rfl⟩
  · intro a oa
    obtain_dep ⟨b, rfl⟩ := h.ord a oa
    obtain_dep ⟨c, rfl⟩ := g.ord b ((KP.kp_ord_image_l l k e h.inj h.full).mpr oa)
    exact ⟨c, rfl⟩

theorem under_l {a : N.Domain} {x : M.Domain} (xa : M.mem x (e a)) : ∃ u, e u = x :=
  ((h.full a x).mp xa).imp fun _ p => p.2

theorem insert_l {a p t : N.Domain} (add : ∀ x, N.mem x t ↔ N.mem x a ∨ x = p) :
    ∀ x, M.mem x (e t) ↔ M.mem x (e a) ∨ x = e p := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨b, hb, rfl⟩ := (h.full t x).mp hx
    exact ((add b).mp hb).imp h.mem_l.mpr (congrArg e)
  · rintro (hx | rfl)
    · obtain_dep ⟨b, hb, rfl⟩ := (h.full a x).mp hx
      exact h.mem_l.mpr ((add b).mpr (.inl hb))
    · exact h.mem_l.mpr ((add p).mpr (.inr rfl))

end Im_d

theorem Relative.la_inner_l (Z : M.Models ZF) {S : M.Domain} (tr : M.TransitiveSet S) :
    Im_d (M := M) (N := la_model_l S (ZF.models_kpi_l Z)) Subtype.val :=
  ⟨fun _ _ eq => Subtype.ext eq, la_full_l S (ZF.models_kpi_l Z) tr,
    fun a oa => ⟨⟨a, la_ordinal_l S (ZF.models_kpi_l Z) tr oa⟩, rfl⟩⟩

end YesMetaZFC.SetTheory.InnerModel
