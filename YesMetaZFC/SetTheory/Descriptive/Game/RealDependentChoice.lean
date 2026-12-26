import YesMetaZFC.Model.SetTheory.Images.RealSequencePull
import YesMetaZFC.SetTheory.InnerModel.Relative.LarSeed
open scoped YesMetaZFC.Tactic.Slim

/-! # 实数上的依赖选择

关系只在实数子集 X 上沿链读取，允许关系图在 X × X 以外也有条目。
指定链的第一项。背景的选择公理只用来产生一条外层链。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel InnerModel.Relative Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Dcr_d / dcr_m (ω B) in M using J :=
  ⟪∀ X R a, X ⊆ B → a ∈ X →
    (∀ x ∈ X, ∃ y ∈ X, Formula.satisfies_orderedPairMem_iff(x,y,R)) →
      ∃ g, dc_chain_sat_l(ω,X,R,a,g)⟫

variable (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include ei ef

theoremₛ dcr_pull_l {ω B} (base : Baire_d I ω B) (space : Baire_d J (e ω) (e B))
    (dc : Dcr_d J (e ω) (e B)) : Dcr_d I ω B := by
  intro X R a sub ha next
  have mem x y := image_member_l e ei ef (a := x) (b := y)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  have sx := (image_subset_iff_l e ei ef).mpr sub
  have step x (hx : N.mem x (e X)) : ∃ y, N.mem y (e X) ∧ Entry_d N x y (e R) := by
    obtain ⟨t,ht,rfl⟩ := (ef X x).mp hx
    obtain ⟨u,hu,tu⟩ := next t ht
    exact ⟨e u,(mem u X).mpr hu,(entry t u R).mp tu⟩
  obtain ⟨G,fg,start,follow⟩ := dc (e X) (e R) (e a) sx ((mem a X).mpr ha) step
  have rows : N.IsSetFunctionFromTo J G (e ω) (e B) := ⟨fg.1,fg.2.1,fun i hi => by
    obtain ⟨y,hy,iy⟩ := fg.2.2 i hi
    exact ⟨y,sx y hy,iy⟩⟩
  obtain ⟨g,_,rfl⟩ := real_rows_pull_l hM hN e ei ef base space (fun _ h => h) rows
  have graph : Fn0_d ω X g := by
    transferₛ from (fn0_of_function_l (ZF.modelsKP hN) fg) via [delta0_image_l e ei ef]
      using [hM.1,hN.1] reading fn0_sat_l
  refine ⟨g,fn0_function_l (ZF.modelsKP hM) graph,?_,?_⟩
  · intro z hz
    exact (entry z a g).mpr (start (e z) fun y hy => by
      obtain ⟨x,hx,_⟩ := (ef z y).mp hy
      exact hz x hx)
  · intro i j x y succ ix jy
    exact (entry x y R).mpr (follow (e i) (e j) (e x) (e y)
      (image_successor_l (hEN := hN.1) e ei ef hM.1 succ) ((entry i x g).mp ix) ((entry j y g).mp jy))

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Dcr_axiom_d / dcr_axiom_m () bound in M using I :=
  ⟪∃ ω B, Baire_d(ω,B) ∧ Dcr_d(ω,B)⟫

noncomputable def Axioms.dc_real : Sentence := Sentence.ofFormula dcr_axiom_m dcr_axiom_m_freeClosed

theoremₛ dc_real_axiom_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) :
    M.SatisfiesSentence Axioms.dc_real ↔ ∃ ω B, Baire_d I ω B ∧ Dcr_d I ω B := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨z⟩ := M.nonempty
  exact ⟨fun h => (dcr_axiom_sat_l I hE ⟨Fin.elim0,fun _ => z⟩).mp (h _),
    fun h f => (dcr_axiom_sat_l I hE ⟨Fin.elim0,f⟩).mpr h⟩

theoremₛ lar_dc_real_l (hZFC : M.Models ZFC) (A : M.Domain) :
    (lar_model_l (ZFC.models_zf_l hZFC) A).SatisfiesSentence Axioms.dc_real := by
  have Z := ZFC.models_zf_l hZFC
  obtain ⟨ω,B,S,seed⟩ := lar_seed_exists_l Z A
  rw [lar_model_eq_l Z seed]
  have hD := la_model_zf_l S Z seed.2.1
  obtain ⟨w,_,b,_,ew,_,eb,_,native,_⟩ := lar_native_l Z seed
  apply (dc_real_axiom_sat_l (kp_pair_l (ZF.modelsKP hD)) hD.1).mpr
  refine ⟨w,b,native.1,dcr_pull_l hD Z Subtype.val (fun _ _ h => Subtype.ext h)
    (la_full_l S (ZF.models_kpi_l Z) seed.2.1) native.1 (ew.symm ▸ eb.symm ▸ seed.1) ?_⟩
  exact fun X R a _ => ZFC.dc_l (kp_pair_l (ZF.modelsKP Z)) hZFC (ew.symm ▸ seed.1.1) X R a

end YesMetaZFC.SetTheory
