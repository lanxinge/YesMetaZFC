import YesMetaZFC.SetTheory.InnerModel.DoddJensen.Covering
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations

/-! # 覆盖小集合族时的两个大小界

在背景中严格小于 μ 的 K 集，在 K 中也严格小于 μ。先在 K 中
限定成员的大小，再取覆盖与并集，避免把外部选出的整个序列当成 K 的元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ a X Y F U : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_core_d.small_family_l (ca : Dj_core_d k ω a) (om : M.IsOrdinal μ) :
    ∃ F, Dj_core_d k ω F ∧ ∀ y, M.mem y F ↔ M.MemberSubset y a ∧ Dj_small_d k ω μ y := by
  let t : D.Domain := ⟨a,ca⟩
  let m : D.Domain := ⟨μ,dj_core_ordinal_l Z _ om⟩
  obtainₛ P,pow := ⟪𝒫(t)⟫ via W
  have zf := W
  obtainₛ S,cut := ⟪y ∈ P | Formula.satisfies_cardinalLessOrEqual_iff(y,m)⟫ using J
  refine ⟨S.val,S.property,?_⟩
  intro y
  constructor
  · intro ys
    let u : D.Domain := ⟨y,S.property.transitive_l Z ys⟩
    obtain ⟨yp,sm⟩ := (cut u).mp ys
    exact ⟨fun x xy => ((pow u).mp yp) ⟨x,u.property.transitive_l Z xy⟩ xy,
      dj_core_small_l Z hw (a := u) (d := m) sm⟩
  · rintro ⟨sub,sm⟩
    let u : D.Domain := ⟨y,sm.1⟩
    exact (cut u).mpr ⟨(pow u).mpr (fun x xy => sub x.val xy),dj_small_core_l Z hw (a := u) (d := m) sm⟩

theoremₛ Dj_core_d.union_l (cf : Dj_core_d k ω F) (hu : M.IsUnionOf U F) : Dj_core_d k ω U := by
  let t : D.Domain := ⟨F,cf⟩
  obtainₛ V,un := ⟪⋃ t⟫ via W
  suffices V.val = U from this ▸ V.property
  apply Z.1.eq_of_same_members
  intro x
  refine Iff.trans ?_ (hu x).symm
  constructor
  · intro xv
    obtain_dep ⟨y,yf,xy⟩ := (un ⟨x,V.property.transitive_l Z xv⟩).mp xv
    exact ⟨y.val,yf,xy⟩
  · rintro ⟨y,yf,xy⟩
    have cy := cf.transitive_l Z yf
    exact (un ⟨x,cy.transitive_l Z xy⟩).mpr ⟨⟨y,cy⟩,yf,xy⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- 在 K 中选取基数代表，并由背景中的严格界排除过大的代表。 -/
theoremₛ Dj_core_d.small_card_l (cy : Dj_core_d k ω Y) (om : M.IsOrdinal μ)
    (big : ¬ M.CardinalLessOrEqual I μ Y) :
    ∃ r, M.mem r μ ∧ Dj_small_d k ω r Y := by
  let y : D.Domain := ⟨Y,cy⟩
  obtain_dep ⟨r,cr⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) y
  have inner := dj_core_inner_l Z ω
  have or' := (KP.kp_ord_image_l l k e inner.inj inner.full).mp cr.1.1
  have lt : M.mem r.val μ := by
    apply Classical.byContradiction
    intro bad
    have sub : M.MemberSubset μ r.val := by
      rcases KP.ordinal_trichotomy_l k om or' with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact or'.transitive μ lt
      · exact (bad gt).elim
    obtainₛ _,inc := ⟪μ ↪ r.val⟫ using I via sub
    obtain_dep ⟨_,f⟩ := cr.2
    exact big (ZF.exists_compositionInjection Z I inc (KP.kp_injection_image_l l k e inner.inj inner.full f.1))
  obtain_dep ⟨_,inv⟩ := cr.2.symm W J
  exact ⟨r.val,lt,dj_core_small_l Z hw (a := y) (d := r) ⟨_,inv.1⟩⟩

/-- 覆盖族的每个成员由 K 中的单射限制大小，族本身只需背景中的大小界。 -/
theoremₛ Dj_core_d.union_cover_l (inf : M.IsInfiniteCardinal I ω μ)
    (cf : Dj_core_d k ω F) (size : M.CardinalLessOrEqual I F μ)
    (small : ∀ y, M.mem y F → Dj_small_d k ω μ y)
    (hit : ∀ x, M.mem x X → ∃ y, M.mem y F ∧ M.mem x y) : Dj_cover_d k ω μ X := by
  obtainₛ U,un := ⟪⋃ F⟫
  refine ⟨U,cf.union_l Z hw un,fun x xx => (un x).mpr (hit x xx),
    ZFC.infinite_union_l I C hw inf size un ?_⟩
  intro y yf
  obtain_dep ⟨_,f,_,inj⟩ := small y yf
  exact ⟨f,inj⟩

end YesMetaZFC.SetTheory.InnerModel
