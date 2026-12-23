import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerInduction

/-! # 高次商中第一投射的准确像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i y a b A n h H D F β m E B : M.Domain}
variable {J L Q T U G ρ σ τ ν θ K ρ₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 第零行的结论也给出原生第一投射的等式。若投射是对象，
它在两端都是极限序数，故缺表给出原生投射的上界。 -/
theoremₛ Eu_action_d.first_image_l (pr : Ra_pr1_d k ω c X ρ) (dst : Ra_pr1_d k ω b Y τ) :
    Eu_image_d ω X Y d L F J j ρ τ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨n,A,ρ₀,zero,lev,other,_,_⟩ := uq.base_l Z
  obtain rfl := other.unique_l k pr
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,cy⟩ := uq.level_l Z
  haveₛ⟨β,oh,ht⟩ := KP.ordinal_part_l k uq.collapse.transitive
  haveₛ⟨E,ν,right⟩ := rth_level_exists_l Z hw oh b Y n lev.unfold_l.1
  have nm : M.MemberSubset n m := fun i h => (zero _ h).elim
  have img := act.image_l Z ht lev nm right
  have base := right.zero_l zero
  have lower : M.MemberSubset ν τ := by
    intro a av
    refine dst.above_tables_l Z hw ob ly uq.target cy (img.ordinal.mem av) (img.sub _ av) fun y yy => ?_
    haveₛ⟨T,ty,hit⟩ := right.unfold_l.2.1.2 _ av _ yy
    exact ⟨T,ty,(base.read_l.mp hit).2.2.2⟩
  have upper : M.MemberSubset τ ν := by
    rcases img.value with rv | ⟨_,height⟩
    · have lim := (act.lower_limit_l Z lev nm).1
      have map := act.bounded_l Z
      have lv : M.IsLimitOrdinal ν := by
        transferₛ from lim via map.delta using [rv,k,KP.limit0_delta_l] reading KP.limit0_sat_l
      have vh := (ht _).mpr ⟨map.inject.1.output_mem_of_pairMember rv,lv.1⟩
      haveₛ⟨y,yy,T,tab,miss⟩ := right.missing_l Z hw oh vh
      rcases tab with ⟨_,code⟩ | ⟨i,h,_⟩
      · exact code.projectum_le_l Z hw ob ly uq.target cy lv yy miss dst
      exact (zero i h).elim
    haveₛ⟨_,target,sub⟩ := ra_pr1_exists_l Z hw uq.target uq.collapse.transitive
    exact fun i h => (height _).mpr ⟨sub _ (dst.unique_l k target ▸ h),dst.1.mem h⟩
  exact Z.1.eq_of_same_members ν τ (fun i => ⟨lower i,upper i⟩) ▸ img

end YesMetaZFC.SetTheory.LargeCardinal
