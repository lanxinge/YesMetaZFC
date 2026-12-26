import YesMetaZFC.SetTheory.Descriptive.Borel.IllFounded
import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Preimage
open scoped YesMetaZFC.Tactic.Slim

/-! # 小 Suslin 表示给出的两项加强决定性结论 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 对无穷 Borel 码只使用正侧，且不需要 AD。 -/
theoremₛ os_ib_l {ω S B X κ β T} (base : Baire_d I ω B) (strings : Fseq_space_d I ω ω S)
    (dc : Dc_d I ω) (sub : M.MemberSubset X B)
    (card : M.IsInfiniteCardinal I ω κ) (ob : M.IsOrdinal β)
    (size : M.CardinalLessOrEqual I β κ) (pos : Os_rep_d true ω B X β T) : Ib_d I ω S B X := by
  have hw := base.1
  obtain ⟨Y,letters⟩ := ZF.fseq_space_exists_l I Z hw β
  obtain ⟨R,_,order⟩ := ok_relation_l Z hw ob letters
  letₛ A := ⟪Y ∪ S⟫
  obtainₛ E,rel,read := ⟪t, s ∈ A | Os_pair_d(ω,β,T,s,t)⟫ using I
  apply ib_ill_l Z (R := R) (E := E) hw strings card (ZF.fseq_bound_l I Z hw card size letters) sub
  intro x hx
  letₛ P := ⟪t ∈ Y | In_live_d(S,E,x,t)⟫
  have fx := (base.2 x).mp hx
  have fiber : Os_section_d I ω β Y T x P := by
    refine ⟨fun t h => ((hP t).mp h).1,fun n hn t ft => (hP t).trans ⟨?_,?_⟩⟩
    · rintro ⟨_,s,_,ts,sx⟩
      exact ((read t s).mp ts).2.2.forward_l Z ft fx.1 sx
    · rintro ⟨y,v,yv,xy,tv⟩
      obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z hw fx hn
      have sx := (ds_restrict_iff_l I fs fx.1).mp cut
      have ht := (letters t).mpr ⟨n,hn,ft⟩
      have hs := (strings s).mpr ⟨n,hn,fs⟩
      exact ⟨ht,s,hs,(read t s).mpr ⟨(hA t).mpr (Or.inl ht),(hA s).mpr (Or.inr hs),n,hn,
        fn0_of_function_l k fs,fn0_of_function_l k ft,y,v,yv,xy.prefix_l Z fs sx,tv⟩,sx⟩
  exact ⟨P,hP,(pos.2 x hx).trans (fiber.ill_l Z hw letters order dc).symm⟩

theoremₛ os_plus_l {ω S B V X} (base : Adp_base_d I ω S B V)
    (ad : AD_d I) (dc : Dc_d I ω) (sub : M.MemberSubset X B)
    (pos : Os_small_d I true ω B X) (neg : Os_small_d I false ω B X) : Adp_set_d I ω S B V X := by
  have games := os_games_l Z (V := V) base.1 base.2.1 ad dc pos neg
  obtain ⟨_,_,_,cap,ob,sz,h⟩ := pos
  exact ⟨os_ib_l Z base.1 base.2.1 dc sub cap.card ob sz h,games⟩

end YesMetaZFC.SetTheory.Descriptive
