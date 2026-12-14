import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePartCode

/-! # 遗传片段每个成员的逐点像都具有 K 小包络

反射回来的传递容器和有界单射都属于 E，因而可用真实 j 逐项搬运。
上界只在背景模型中计算；既不需要 τ 是 K 中的后继，也不假设限制图在 K 中。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw in
theoremₛ dj_small_preimage_l {Y V T f} (cy : Dj_core_d k ω Y)
    (cf : Dj_core_d k ω f) (ct : Dj_core_d k ω T)
    (inj : M.IsSetInjectionFromTo I f Y V) (sm : M.CardinalLessOrEqual I T μ) :
    ∃ H, Dj_core_d k ω H ∧ M.CardinalLessOrEqual I H μ ∧
      ∀ x i, Rd_entry_d x i f → M.mem i T → M.mem x H := by
  let F : D.Domain := ⟨f,cf⟩
  let t : D.Domain := ⟨T,ct⟩
  let y : D.Domain := ⟨Y,cy⟩
  have modelZF : (D).Models ZF := W
  obtainₛ Q, test := ⟪x ∈ y | ∃ b ∈ t, rd_entry0_sat_l(x,b,F)⟫ via modelZF
  let e : D.Domain → M.Domain := Subtype.val
  have edge (a b : D.Domain) : Rd_entry_d a b F ↔ Rd_entry_d a.val b.val f :=
    image_entry_iff_l e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z)
      (KP.exists_pair l) Z.1 a b F
  have qy : M.MemberSubset Q.val Y := fun x hx => ((test ⟨x,Q.property.transitive_l Z hx⟩).mp hx).1
  obtainₛ p, part := ⟪f ↾ Q.val⟫ using I
  have fp := part.isSetFunctionFromTo inj.1 qy
  have qt : M.IsSetInjectionFromTo I p Q.val T := by
    refine ⟨⟨fp.1,fp.2.1,?_⟩,fun x y z xz yz =>
      inj.2 x y z ((part.2 x z).mp xz).2 ((part.2 y z).mp yz).2⟩
    intro x hx
    let a : D.Domain := ⟨x,Q.property.transitive_l Z hx⟩
    obtain_dep ⟨_,b,bt,ab⟩ := (test a).mp hx
    exact ⟨b.val,bt,(part.2 x b.val).mpr ⟨hx,(edge a b).mp ab⟩⟩
  obtain_dep ⟨_,tm⟩ := sm
  refine ⟨Q.val,Q.property,ZF.exists_compositionInjection Z I qt tm,?_⟩
  intro x i xi it
  have xy := inj.1.input_mem_of_pairMember xi
  let a : D.Domain := ⟨x,cy.transitive_l Z xy⟩
  let b : D.Domain := ⟨i,ct.transitive_l Z it⟩
  exact (test a).mpr ⟨xy,b,it,(edge a b).mpr xi⟩

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf hd bad g

theoremₛ Dj_reduction_d.part_hit_l {x} (xe : M.mem x E) : Dj_hit_d k ω μ j x := by
  have m := g.toLr_map_d
  obtain_dep ⟨H,f,b,he,fe,be,tr,xh,inj⟩ := g.part_inside_l C hw inf hd bad xe
  obtain_dep ⟨Y,hy⟩ := m.value_l (g.subLevel _ (g.subPart _ he))
  obtain_dep ⟨F',ff⟩ := m.value_l (g.subLevel _ (g.subPart _ fe))
  obtain_dep ⟨V,bv⟩ := m.value_l (m.trans η (m.src_l g.image) _ be)
  obtain_dep ⟨T₀,ct,sm,hit⟩ := g.small b be
  obtain_dep ⟨W₀,cw,sz,read⟩ := dj_small_preimage_l C hw (g.target _ _ (g.subPart _ he) hy)
    (g.target _ _ (g.subPart _ fe) ff) ct ((lr_injection_l Z hw m hy bv ff).mp inj) sm
  refine ⟨W₀,cw,sz,?_⟩
  intro u ux y uy
  obtain_dep ⟨i,ib,ui⟩ := inj.1.2.2 u (tr x xh u ux)
  obtain_dep ⟨z,iz⟩ := m.value_l (m.trans b (m.src_l bv) i ib)
  exact read y z ((m.entry_l Z hw uy iz ff).mp ui) (hit i ib z iz)

end YesMetaZFC.SetTheory.InnerModel
