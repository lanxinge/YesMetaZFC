import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot

/-! # 旧遗传可数对象的实数码沿地面嵌入保持 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF)
variable (e : M.Domain → E.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include ei ef in
theorem Kc_index_d.image_l {ω f g : M.Domain} (hw : M.IsOmega ω) (h : Kc_index_d I ω f g) :
    Kc_index_d J (e ω) (e f) (e g) := by
  have ent := image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1
  have mem {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  refine ⟨(rq_fn_image_l Z ZE e ei ef ω ω f).mp h.fst,(rq_fn_image_l Z ZE e ei ef ω ω g).mp h.snd,?_⟩
  intro k i j
  constructor
  · rintro ⟨ki,kj⟩
    obtain_dep ⟨k₀,i₀,ki₀,rfl,rfl⟩ := image_entry_pull_l K ZE.1 e ei ef ki
    obtain_dep ⟨k₁,j₀,kj₀,hk,rfl⟩ := image_entry_pull_l K ZE.1 e ei ef kj
    have eq := ei hk
    subst k₁
    obtain_dep ⟨iw,jw,c⟩ := (h.read k₀ i₀ j₀).mp ⟨ki₀,kj₀⟩
    exact ⟨mem.mpr iw,mem.mpr jw,oc_pair_image_l Z ZE e ei ef c⟩
  · rintro ⟨iw,jw,c⟩
    obtain ⟨i₀,iw₀,rfl⟩ := (ef ω i).mp iw
    obtain ⟨j₀,jw₀,rfl⟩ := (ef ω j).mp jw
    have ow := hw.isOrdinal K
    obtain ⟨k₀,cd⟩ := oc_pair_exists_l I Z (ow.mem iw₀) (ow.mem jw₀)
    have eq := oc_pair_unique_l J ZE c (oc_pair_image_l Z ZE e ei ef cd)
    obtain_dep ⟨ki,kj⟩ := (h.read k₀ i₀ j₀).mpr ⟨iw₀,jw₀,cd⟩
    exact eq.symm ▸ ⟨(ent k₀ i₀ f).mp ki,(ent k₀ j₀ g).mp kj⟩

include Z ZE ei ef in
theorem Kc_iso_d.image_l {ω o f g b D T F x : M.Domain} (h : Kc_iso_d ω o f g b D T F x) :
    Kc_iso_d (e ω) (e o) (e f) (e g) (e b) (e D) (e T) (e F) (e x) := by
  let ρ : Env M 9 := ⟨fun j => [ω,o,f,g,b,D,T,F,x].get j,fun _ => ω⟩
  let t : Fin 9 → Term 9 := .bound
  exact (kc_iso_sat_l ZE.1 (image_env_l e ρ) ..).mp ((delta0_image_l e ei ef (kc_iso_delta_l ..) ρ).mp
    ((kc_iso_sat_l Z.1 ρ (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8)).mpr h))

end YesMetaZFC.SetTheory.Pmax
