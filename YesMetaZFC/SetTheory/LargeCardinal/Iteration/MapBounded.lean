import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 实际箭头表的有界读取 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate It_map0_d / it_map0_m (G i j f) in M using hE :=
  ⟪∃ e ∈ G, ∃ p ∈ e, ∃ r ∈ p, kpair0_sat_l(r,i,j) ∧ kpair0_sat_l(e,r,f)⟫

theoremₛ it_map0_delta_l {n} (G i j f : Term n) : (it_map0_m G i j f).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

theoremₛ it_map0_iff_l {G i j f : M.Domain} : It_map0_d G i j f ↔ It_map_d G i j f := by
  constructor
  · rintro ⟨e, eG, p, pe, r, rp, kr, ke⟩
    exact ⟨r, kr, e, ke, eG⟩
  · rintro ⟨r, kr, e, ke, eG⟩
    obtain_dep ⟨p, pe, rp⟩ := (kpair_union_l M ke r).mpr (.inl rfl)
    exact ⟨e, eG, p, pe, r, rp, kr, ke⟩

end YesMetaZFC.SetTheory.LargeCardinal
