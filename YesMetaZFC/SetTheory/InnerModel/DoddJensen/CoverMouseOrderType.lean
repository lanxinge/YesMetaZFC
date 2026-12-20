import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 临界点在子壳中的序型

用一个递增枚举作证书。只检查临界点 z 以下的成员，
故更换 z 以下相同的壳不会改变枚举的长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project LargeCardinal
universe u
variable {M : Structure.{u}} {A B z a b f g : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_trace_enum_d / dj_trace_enum_m (z A a f) in M using k,k.1 :=
  ⟪KP.ord0_sat_l(a) ∧ Fn0_d(a,z,f) ∧
    (∀ x ∈ z, x ∈ A ↔ ∃ i ∈ a, rd_entry0_sat_l(i,x,f)) ∧
    ∀ i ∈ a, ∀ j ∈ a, ∀ x ∈ z, ∀ y ∈ z, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) →
      (i ∈ j ↔ x ∈ y)⟫

theoremₛ dj_trace_enum_delta_l {n} (z A a f : Term n) : (dj_trace_enum_m z A a f).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) (.conj
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (.mem ..))))))))))

namespace Dj_trace_enum_d
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Dj_trace_enum_d z A a f)
include h

theoremₛ congr_l (same : ∀ x, M.mem x z → (M.mem x A ↔ M.mem x B)) : Dj_trace_enum_d z B a f :=
  ⟨h.1,h.2.1,fun x xz => (same x xz).symm.trans (h.2.2.1 x xz),h.2.2.2⟩

theoremₛ order_l {i j x y} (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y f) :
    M.mem i j ↔ M.mem x y :=
  let u := h.2.1.bound_l ix
  let v := h.2.1.bound_l jy
  h.2.2.2 i u.1 j v.1 x u.2 y v.2 ix jy

include Z

private theoremₛ no_short_l (p : Dj_trace_enum_d z A b g) (ab : M.mem a b) : False := by
  obtainₛ (point) F,fn,read := ⟪i ∈ b ↦ j ∈ a | ∃ x, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(j,x,f)⟫ using I
  case value =>
    intro i ib
    obtain_dep ⟨x,xz,ix⟩ := p.2.1.2.1 i ib
    have xa := (p.2.2.1 x xz).mpr ⟨i,ib,ix⟩
    obtain_dep ⟨j,ja,jx⟩ := (h.2.2.1 x xz).mp xa
    refine ⟨j,ja,⟨x,ix,jx⟩,?_⟩
    rintro l ⟨y,iy,ly⟩
    obtain rfl := (fn0_function_l k p.2.1).1.2 i x y ix iy
    rcases h.1.compare_eq_l Z.1 ja (h.2.1.bound_l ly).1 with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d k _ ((h.order_l jx ly).mp lt)).elim
    · exact (KP.mem_irrefl_d k _ ((h.order_l ly jx).mp gt)).elim
  obtain_dep ⟨t,ta,at'⟩ := fn.2.2 a ab
  refine nm_no_drop_l I Z p.1 fn ?_ a t at' ta
  intro i j u v ij iu jv
  obtain_dep ⟨_,x,ix,ux⟩ := (read i u).mp iu
  obtain_dep ⟨_,y,jy,vy⟩ := (read j v).mp jv
  exact (h.order_l ux vy).mpr ((p.order_l ix jy).mp ij)

theoremₛ unique_l (p : Dj_trace_enum_d z A b g) : a = b := by
  rcases KP.ordinal_trichotomy_l k h.1 p.1 with e | lt | gt
  · exact e
  · exact (h.no_short_l Z p lt).elim
  · exact (p.no_short_l Z h gt).elim

end Dj_trace_enum_d
end YesMetaZFC.SetTheory.InnerModel
