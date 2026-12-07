import YesMetaZFC.SetTheory.Stationary.CountableRankCollapse
import YesMetaZFC.SetTheory.Descriptive.Topology.Space
import YesMetaZFC.SetTheory.InnerModel.Relative.RealSeed

/-! # 实数基集的传递闭包在两侧精确对应 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u v
variable {M : Structure.{u}}

variable {E : Structure.{v}} (hZFC : M.Models ZFC)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 实数函数的有序对编码只需四次取前驱。相对层级的基因此在真实扩张中仍是实际 TC({A})。 -/
theorem cr_rank_real_tc_l {e : M.Domain → E.Domain} {q j f D A S : E.Domain}
    {b s r w : (N).Domain} (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (tb : (N).TransitiveSet b) (td : E.TransitiveSet D) (space : Baire_d I₁ w r)
    (tc : Tc_d (M := N) r s) (rA : Cr_rank_copy_d hZFC h e q j f r A)
    (sS : Cr_rank_copy_d hZFC h e q j f s S) : Tc_d (M := E) A S := by
  have tr : E.TransitiveSet S := by
    intro x hx y hy
    obtain_dep ⟨p,px⟩ := (rel.right _).mp (td S ((rel.right _).mpr ⟨s,sS⟩) x hx)
    obtain_dep ⟨q,qy⟩ := (rel.right _).mp (td x ((rel.right _).mpr ⟨p,px⟩) y hy)
    exact (rel.compare q s y S qy sS).2.mp (tc.1 p ((rel.compare p s x S px sS).2.mpr hx) q
      ((rel.compare q p y x qy px).2.mpr hy))
  have path : ∀ n {p r x y}, Cr_rank_copy_d hZFC h e q j f p x → Cr_rank_copy_d hZFC h e q j f r y →
      Relative.tc_real_reach_d N n p r → Relative.tc_real_reach_d E n x y := by
    intro n
    induction n with
    | zero => exact fun px ry h => (rel.compare _ _ _ _ px ry).1.mp h
    | succ n ih =>
      intro p r x y px ry h
      rcases h with h | ⟨v,vr,pv⟩
      · exact Or.inl ((rel.compare p r x y px ry).1.mp h)
      · obtain_dep ⟨z,vz⟩ := (rel.left v).mp (tb r ((rel.left _).mpr ⟨_,ry⟩) v vr)
        exact Or.inr ⟨z,(rel.compare _ _ _ _ vz ry).2.mp vr,ih px vz pv⟩
  refine ⟨tr,(rel.compare r s A S rA sS).2.mp tc.2.1,fun T ttr hT x hx => ?_⟩
  obtain_dep ⟨p,px⟩ := (rel.right _).mp (td S ((rel.right _).mpr ⟨s,sS⟩) x hx)
  have pS := (rel.compare p s x S px sS).2.mpr hx
  have near := (Relative.tc_real_reach_l NZ space.1 (fun z hz => fn0_of_function_l (ZF.modelsKP NZ) ((space.2 z).mp hz)) tc p).mp pS
  exact Relative.tc_real_reach_mem_l ttr hT 4 (path 4 px rA near)

end YesMetaZFC.SetTheory.Stationary
