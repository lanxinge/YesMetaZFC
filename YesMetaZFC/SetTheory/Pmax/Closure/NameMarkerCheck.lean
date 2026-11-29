import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # 名称覆盖的单个标记档案检查 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Cl_name_count_inside0_d / cl_name_count_inside0_m (D ω x) in M using ext :=
  ⟪∃ T ∈ D, ∃ f ∈ D, kc_cover_sat_l(ω,T,f,x)⟫

theorem cl_name_count_inside0_delta_l {n} (D ω x : Term n) :
    (cl_name_count_inside0_m D ω x).IsDelta0 :=
  .existsMem _ (.existsMem _ (kc_cover_delta_l ..))

variable (ext : Extensional M) in
set_predicate Cl_name_marker_bits0_d / cl_name_marker_bits0_m (ω κ D T E V U) in M using ext :=
  ⟪ω ∈ D ∧ ∀ α ∈ κ, ∃ p ∈ T, Cl_name_count_inside0_d(D,ω,p) ∧
    (α ∈ E → rd_entry0_sat_l(p,α,V)) ∧ ((¬ α ∈ E) → rd_entry0_sat_l(p,α,U))⟫

theorem cl_name_marker_bits0_delta_l {n} (ω κ D T E V U : Term n) :
    (cl_name_marker_bits0_m ω κ D T E V U).IsDelta0 :=
  .conj (.mem ..) (.forallMem _ (.existsMem _ (.conj (cl_name_count_inside0_delta_l ..)
    (.conj (.imp (.mem ..) (rd_entry0_delta_l ..)) (.imp (.neg (.mem ..)) (rd_entry0_delta_l ..))))))

theorem cl_name_marker_bits0_iff_l {ω κ D T E V U : M.Domain} :
    Cl_name_marker_bits0_d ω κ D T E V U ↔ M.mem ω D ∧
      ∀ α, M.mem α κ → ∃ p, M.mem p T ∧ Kh_counted_in_d D ω p ∧
        (M.mem α E → Rd_entry_d p α V) ∧ (¬ M.mem α E → Rd_entry_d p α U) :=
  Iff.rfl

theorem cl_name_marker_bits0_image_l {N : Structure.{v}}
    (k : Extensional N) (K : Extensional M) (j : N.Domain → M.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, M.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω κ D T E V U : N.Domain} :
    Cl_name_marker_bits0_d ω κ D T E V U ↔
      Cl_name_marker_bits0_d (j ω) (j κ) (j D) (j T) (j E) (j V) (j U) := by
  let ρ : Env N 7 := ⟨fun i => [ω,κ,D,T,E,V,U].get i,fun _ => ω⟩
  exact (cl_name_marker_bits0_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l j ji jf (cl_name_marker_bits0_delta_l ..) ρ).trans
      (cl_name_marker_bits0_sat_l K (image_env_l j ρ) ..))

end YesMetaZFC.SetTheory.Pmax
