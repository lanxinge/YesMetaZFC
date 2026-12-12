import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureDiagramExtend
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemImage
import YesMetaZFC.Model.SetTheory.Embedding.Reflect

/-! # 单测度线性迭代图的传递绝对性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include k l ei full

theorem kp_domain_image_l {D F : M.Domain} (h : M.IsDomainOf (kp_pair_l k) D F) :
    N.IsDomainOf (kp_pair_l l) (e D) (e F) := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨a, ha, rfl⟩ := (full D x).mp hx
    obtain_dep ⟨b, ab⟩ := (h a).mp ha
    exact ⟨e b, KP.kp_edge_image_l k l e ei full ab⟩
  · rintro ⟨y, xy⟩
    obtain_dep ⟨a, b, ab, rfl, _⟩ := image_entry_pull_l k l.1 e ei full xy
    exact (image_member_l e ei full).mpr ((h a).mpr ⟨b, ab⟩)

theorem dj_linear_order_image_l {α L : M.Domain} (h : It_order_d α L)
    (linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L) :
    It_order_d (e α) (e L) ∧ ∀ i j, N.mem i (e α) → N.mem j (e α) → Rd_entry_d i j (e L) ∨ Rd_entry_d j i (e L) := by
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  have read (a b : M.Domain) : Rd_entry_d a b L ↔ Rd_entry_d (e a) (e b) (e L) := by
    balance [image_entry_iff_l, KP.exists_pair, l.1]
  have lin' (x y : N.Domain) (hx : N.mem x (e α)) (hy : N.mem y (e α)) :
      Rd_entry_d x y (e L) ∨ Rd_entry_d y x (e L) := by
    obtain_dep ⟨a, ha, rfl⟩ := (full α x).mp hx
    obtain_dep ⟨b, hb, rfl⟩ := (full α y).mp hy
    exact (linear a b ha hb).imp (read a b).mp (read b a).mp
  obtain_dep ⟨R, ord, hR, _⟩ := it_linear_order_l l ((KP.kp_ord_image_l k l e ei full).mp h.ordinal)
  have rel : N.IsSetRelation (kp_pair_l l) (e L) := by
    intro p hp
    obtain_dep ⟨q, hq, rfl⟩ := (full L p).mp hp
    obtain_dep ⟨i, j, t⟩ := h.relation q hq
    exact ⟨e i, e j, image_kpair_l e full t⟩
  have compare i j : Rd_entry_d i j (e L) ↔ N.mem i (e α) ∧ N.mem j (e α) ∧ (i = j ∨ N.mem i j) := by
    constructor
    · intro ij
      obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full h.relation _ _).mp ij
      obtain_dep ⟨ha, hb, hab⟩ := (dj_linear_order_read_l k h linear).mp ab
      exact ⟨mem.mpr ha, mem.mpr hb, hab.imp (congrArg e) mem.mpr⟩
    · rintro ⟨hi, hj, ij⟩
      obtain_dep ⟨a, ha, rfl⟩ := (full α i).mp hi
      obtain_dep ⟨b, hb, rfl⟩ := (full α j).mp hj
      exact (read a b).mp ((dj_linear_order_read_l k h linear).mpr ⟨ha, hb, ij.imp (fun eq => ei eq) mem.mp⟩)
  have eq : e L = R := rel.eq_of_pairMember_iff l.1 ord.relation fun i j => (compare i j).trans (hR i j).symm
  exact ⟨eq.symm ▸ ord, lin'⟩

theorem it_rel_diagram_image_l {α L Q G : M.Domain} (h : It_rel_diagram_d (kp_pair_l k) α L Q G)
    (linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L) :
    It_rel_diagram_d (kp_pair_l l) (e α) (e L) (e Q) (e G) := by
  have read {a b P : M.Domain} : Rd_entry_d a b P ↔ Rd_entry_d (e a) (e b) (e P) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b P
  have model {i c X R : N.Domain} (ic : Rd_entry_d i c (e Q)) (m : Smdl_d (kp_pair_l l) c X R) :
      ∃ a b Y S, Rd_entry_d a b Q ∧ Smdl_d (kp_pair_l k) b Y S ∧ e a = i ∧ e b = c ∧ e Y = X ∧ e S = R := by
    obtain_dep ⟨a, b, ab, ha, rfl⟩ := (image_entries_l e full h.model_function.1 _ _).mp ic
    obtain_dep ⟨Y, S, m₀⟩ := h.models a b ab
    obtain ⟨eqY, eqS⟩ := smdl_unique_l (kp_pair_l l) (image_smdl_l e ei full k l m₀) m
    exact ⟨a, b, Y, S, ab, m₀, ha, rfl, eqY, eqS⟩
  refine ⟨(dj_linear_order_image_l k l e ei full h.order linear).1,
    KP.kp_function_image_l k l e ei full h.model_function, kp_domain_image_l k l e ei full h.model_domain, ?_,
    KP.kp_function_image_l k l e ei full h.map_function, kp_domain_image_l k l e ei full h.map_domain, ?_, ?_, ?_⟩
  · intro i c ic
    obtain_dep ⟨a, b, ab, _, rfl⟩ := (image_entries_l e full h.model_function.1 _ _).mp ic
    obtain_dep ⟨X, R, m⟩ := h.models a b ab
    exact ⟨e X, e R, image_smdl_l e ei full k l m⟩
  · intro i j f c X R d Y S ij ic jd sx sy
    obtain_dep ⟨i₀, j₀, f₀, ij₀, rfl, rfl, rfl⟩ := it_map_pull_l k l e ei full ij
    obtain_dep ⟨a, c₀, X₀, R₀, ac, sx₀, ea, rfl, rfl, rfl⟩ := model ic sx
    obtain_dep ⟨b, d₀, Y₀, S₀, bd, sy₀, eb, rfl, rfl, rfl⟩ := model jd sy
    obtain_dep ⟨fn, rep⟩ := h.relation i₀ j₀ f₀ c₀ X₀ R₀ d₀ Y₀ S₀ ij₀ (ei ea ▸ ac) (ei eb ▸ bd) sx₀ sy₀
    refine ⟨KP.kp_injection_image_l k l e ei full fn, fun x y z t xz yt => ?_⟩
    obtain_dep ⟨x₀, z₀, h₁, rfl, rfl⟩ := (image_entries_l e full fn.1.1.1 _ _).mp xz
    obtain_dep ⟨y₀, t₀, h₂, rfl, rfl⟩ := (image_entries_l e full fn.1.1.1 _ _).mp yt
    exact read.symm.trans ((rep x₀ y₀ z₀ t₀ h₁ h₂).trans read)
  · intro i f ii x y xy
    obtain_dep ⟨a, b, f₀, ab, ea, rfl, rfl⟩ := it_map_pull_l k l e ei full ii
    obtain_dep ⟨x₀, y₀, xy₀, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full xy
    have eq : a = b := ei ea
    exact congrArg e (h.identity b f₀ (eq ▸ ab) x₀ y₀ xy₀)
  · intro i j m f g p ij jm im x y z xy yz
    obtain_dep ⟨a, b, f₀, ab, rfl, rfl, rfl⟩ := it_map_pull_l k l e ei full ij
    obtain_dep ⟨_, c, g₀, _, _, rfl, rfl⟩ := it_map_pull_l k l e ei full jm
    obtain_dep ⟨_, _, p₀, _, _, _, rfl⟩ := it_map_pull_l k l e ei full im
    obtain_dep ⟨x₀, y₀, xy₀, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full xy
    obtain_dep ⟨_, z₀, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full yz
    exact read.mp (h.comp a b c f₀ g₀ p₀ ab ((it_map_image_l k l e ei full).mpr jm) ((it_map_image_l k l e ei full).mpr im)
      x₀ y₀ z₀ xy₀ (read.mpr yz))

end YesMetaZFC.SetTheory.InnerModel
