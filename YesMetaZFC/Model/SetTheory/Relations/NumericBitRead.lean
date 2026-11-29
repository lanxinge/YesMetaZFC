import YesMetaZFC.Model.SetTheory.Relations.NumericTraceColumns

/-! # 由整表读数比较原集合和原关系 -/
namespace YesMetaZFC.SetTheory.Internal
open InnerModel
universe u
variable {M : Structure.{u}}

theorem Nr_grid_d.square_l {ω : M.Domain} {X Y : Nat → M.Domain} (g : Nr_grid_d ω X Y) :
    ∀ p, M.mem p (X 1) ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y := by
  intro p
  simpa only [g.start] using g.step 0 p

theorem nr_bit_eq_l (ext : Extensional M)
    {ω A E S k f one X t T p v : M.Domain} (ref : Wc_iso_d E S A k) (ff : Fn0_d ω ω f)
    (bits : Nr_bits_read_d A k f one X t T) (hp : M.mem p X)
    (read : Nr_tag_value_d A k f t p v) : v = one ↔ M.mem p T := by
  exact ⟨fun h => (bits p hp).mp (h ▸ read),
    fun h => nr_tag_value_unique_l ext ref ff read ((bits p hp).mpr h)⟩

theorem nr_edge_eq_l (ext : Extensional M)
    {ω A E S k f one t R p v x y : M.Domain} {X Y : Nat → M.Domain}
    (ref : Wc_iso_d E S A k) (ff : Fn0_d ω ω f) (g : Nr_grid_d ω X Y)
    (bits : Nr_bits_read_d A k f one (X 1) t R) (xw : M.mem x ω) (yw : M.mem y ω)
    (c : KPair_d M p x y) (read : Nr_tag_value_d A k f t p v) : v = one ↔ Rd_entry_d x y R := by
  refine (nr_bit_eq_l ext ref ff bits ((g.square_l p).mpr ⟨x,xw,y,yw,c⟩) read).trans ?_
  exact ⟨fun h => ⟨p,c,h⟩,fun ⟨q,c',h⟩ => kpair_unique_l M ext c' c ▸ h⟩

end YesMetaZFC.SetTheory.Internal
