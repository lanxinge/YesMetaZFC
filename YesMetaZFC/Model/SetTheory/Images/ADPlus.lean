import YesMetaZFC.SetTheory.Descriptive.Game.ADPlusCriteria
import YesMetaZFC.Model.SetTheory.Images.WadgeBound
import YesMetaZFC.SetTheory.Descriptive.Borel.Compression
open scoped YesMetaZFC.Tactic.Slim

/-! # 同实数模型的 AD⁺ 下传

压缩所用的序数和满射先在下方模型构造，上方模型中只需给定收益
有任意一棵码树。两个模型无需等高，也不要求包含映射初等。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)

theoremₛ adp_base_l {ω B} (base : Baire_d I ω B) : ∃ S V, Adp_base_d I ω S B V := by
  obtain ⟨S,_,V,_,_,data⟩ := alt_base_l hM base
  exact ⟨S,V,base,data.space,data.turns⟩

include ei ef
variable {ω B S V X : M.Domain} (base : Adp_base_d I ω S B V) (space : Baire_d J (e ω) (e B))
include base space

theoremₛ Ib_d.pull_l (ad : AD_d J) (sub : M.MemberSubset X B)
    (code : Ib_d J (e ω) (e S) (e B) (e X)) : Ib_d I ω S B X := by
  obtain ⟨F,E,V',L,R,frame⟩ := alt_base_l hM base.1
  have es := hM.1.eq_of_same_members F S fun s => (frame.space s).trans (base.2.1 s).symm
  subst F
  obtain ⟨K,pair⟩ := npair_exists_l I hM base.1.1
  obtain ⟨ρ,small⟩ := wg_bound_l hM frame pair X
  obtain ⟨p,onto⟩ := small.surj
  obtain ⟨κ,bound,le⟩ := ao_bound_l hM base.1 small.ordinal onto
  obtain ⟨A,finite⟩ := ZF.fseq_space_exists_l I hM base.1.1 ρ
  have fa := image_fseq_l hM hN e ei ef base.1.1 space.1 finite
  have short := (small.short_l hM).image_l hM hN e ei ef space
  obtain ⟨d,valid,read⟩ := short.borel_l hN ad ((image_subset_iff_l e ei ef).mpr sub) fa code
  exact ib_bounded_pull_l hM hN e ei ef space ad bound base.2.1 small.ordinal le fa valid read

theoremₛ Adp_set_d.pull_l (ad : AD_d J) (sub : M.MemberSubset X B)
    (h : Adp_set_d J (e ω) (e S) (e B) (e V) (e X)) : Adp_set_d I ω S B V X :=
  ⟨h.1.pull_l hM hN e ei ef base space ad sub,h.2.pull_l hM hN e ei ef base space ad⟩

omit base in
theoremₛ ad_plus_pull_l (reals : Baire_d I ω B) (upper : N.SatisfiesSentence Axioms.ad_plus) :
    M.SatisfiesSentence Axioms.ad_plus := by
  obtain ⟨S,V,small⟩ := adp_base_l hM reals
  have target := small.image_l hM hN e ei ef space
  obtain ⟨dc,all⟩ := (adp_at_l hN target).mp upper
  have ad := (ad_axiom_sat_l (ZF.modelsKP hN)).mp (ad_plus_ad_l hN upper)
  exact (adp_at_l hM small).mpr ⟨dcr_pull_l hM hN e ei ef reals space dc,
    fun X sub => (all _ ((image_subset_iff_l e ei ef).mpr sub)).pull_l hM hN e ei ef small space ad sub⟩

end YesMetaZFC.SetTheory.Descriptive
