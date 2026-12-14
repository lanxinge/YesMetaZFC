import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSmallTruth

/-! # 遗传片段之间的初等图可限制到任一成员

只在源端要求有限真值表。用有界公式搬运真值表，目标端不要求属于 K。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω E H X Y i M₀ j M₁ q c R d S : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (te : M.TransitiveSet E) (th : M.TransitiveSet H)
  (src : Smem_d I i E M₀) (dst : Smem_d I j H M₁) (map : Smap_d I ω i j E H q)
  (xy : Rd_entry_d X Y q) (a : Smem_d I c X R) (b : Smem_d I d Y S)
include hw te th src dst map xy a b

theoremₛ Dj_small_truth_d.restrict_l (truth : Dj_small_truth_d k ω X E) :
    ∃ f, M.IsRestrictionOf I f q X ∧ Smap_d I ω c d X Y f := by
  obtain_dep ⟨P,L,G,A,J,T,_,_,g,prod,ops,codes,tr,inj,wa,la,ga,m,chart,ae,je,et,re,ge⟩ := truth
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 a m
  obtain_dep ⟨_,fix,_⟩ := map.countable_fixed_l Z hw te th src dst (te A ae ω wa) ae tr ge inj
  obtain_dep ⟨K,_,jk⟩ := map.1.1.2.2 J je
  obtain_dep ⟨U,_,tu⟩ := map.1.1.2.2 T et
  obtain_dep ⟨D,_,rd'⟩ := map.1.1.2.2 R re
  have delta {n} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed) :=
    smap_delta_l I Z hw te th src dst map φ cp dp
  let ρ (x t : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => t),fun _ => x⟩
  let φ := rd_graph_m .mem (.newest : Term 2) .newest .newest (.bound 1)
  have read x t : Formula.satisfies (ρ x t) φ ↔ Rd_fun_d .mem x x x t := rd_graph_sat_l k ..
  have mv := delta (φ := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ X R) (ρ Y D) (Fin.cases xy (fun _ => rd'))
  have eq := rd_fun_unique_l Z.1 ((read Y D).mp (mv.mp ((read X R).mpr (dj_membership_l Z m))))
    (dj_membership_l Z b)
  subst D
  exact sft_restriction_l Z delta hw map.1 te tr wa fix m.1 b.1 prod ops codes la ga xy rd' jk tu chart

end YesMetaZFC.SetTheory.InnerModel
