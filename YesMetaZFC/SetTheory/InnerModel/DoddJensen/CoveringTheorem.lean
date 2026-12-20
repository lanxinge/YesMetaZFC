import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringRegular
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringPieces

/-! # Dodd–Jensen 单份覆盖定理

奇异大小时，把 X 表示为共尾多个真初段的并，逐段用正则情形。
再对所选覆盖组成的小族用一次正则覆盖。只保留 K 内部大小合格的成员，
取它们的并，无须假设外部选择的序列属于 K。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ a X Y F U f : M.Domain} (C : M.Models ZFC)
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

/-- 外部选取的一小族 K 对象可由 K 中的序数编号统一处理。 -/
theoremₛ Dj_core_d.number_l (cy : Dj_core_d k ω Y) (om : M.IsOrdinal μ)
    (xy : M.MemberSubset X Y) (sm : M.CardinalLessOrEqual I X μ) :
    ∃ a B, M.IsOrdinal a ∧ M.MemberSubset B a ∧ M.CardinalLessOrEqual I B μ ∧
      (Dj_cover_d k ω μ B → Dj_cover_d k ω μ X) := by
  let y : D.Domain := ⟨Y,cy⟩
  obtain_dep ⟨a,ca⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) y
  obtain_dep ⟨f,bij⟩ := ca.2.symm W J
  have im := dj_core_inner_l Z ω
  have oa := (KP.kp_ord_image_l l k e im.inj im.full).mp ca.1.1
  have inj := KP.kp_injection_image_l l k e im.inj im.full bij.1
  obtain_dep ⟨B,sub,size,back⟩ := cy.cover_index_l Z hw om xy sm f.property inj
  exact ⟨a.val,B,oa,sub,size,back⟩

variable (ext : Extensional M) in
private set_predicate Dj_piece_d / dj_piece_m (H b f) bound in M using ext :=
  ⟪∀ x i, rd_entry0_sat_l(x,i,f) → i ∈ b → x ∈ H⟫

variable (no : ¬ Im_measurable_d Z)
include no

theoremₛ Dj_core_d.regular_cover_l (cy : Dj_core_d k ω Y) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (xy : M.MemberSubset X Y) (sm : M.CardinalLessOrEqual I X μ) :
    Dj_cover_d k ω μ X := by
  obtain_dep ⟨_,_,oa,sub,size,back⟩ := cy.number_l C hw reg.isCardinal.1 xy sm
  exact back (dj_regular_cover_l C hw wm reg no oa sub size)

variable (card : M.IsUncountableCardinal I ω μ)
include card

private theoremₛ Dj_core_d.piece_l (cy : Dj_core_d k ω Y) (xy : M.MemberSubset X Y)
    (inj : M.IsSetInjectionFromTo I f X μ) (sing : ¬ M.IsRegularCardinal I μ) (am : M.mem a μ) :
    ∃ B, M.MemberSubset B Y ∧ Dj_small_d k ω μ B ∧
      ∀ x i, Rd_entry_d x i f → M.mem i a → M.mem x B := by
  obtain_dep ⟨r,rm,wr,reg,ar⟩ := ZFC.regular_below_l I C hw card.1 card.2 sing am
  obtain_dep ⟨D,dx,⟨_,da⟩,all⟩ := dj_piece_l Z inj a
  obtainₛ _,inc := ⟪a ↪ r⟫ using I via (reg.isCardinal.1.transitive a ar)
  have dy : M.MemberSubset D Y := fun x xd => xy x (dx x xd)
  have cov := cy.regular_cover_l C hw no wr reg dy (ZF.exists_compositionInjection Z I da inc)
  obtain_dep ⟨B,cb,db,by',_,br⟩ := cov.shrink_l Z hw cy dy
  have big : ¬ M.CardinalLessOrEqual I μ B := by
    rintro ⟨_,mb⟩
    exact ZF.cardinal_not_le_member_l I Z card.1 rm (ZF.exists_compositionInjection Z I mb br)
  obtain_dep ⟨v,vm,small⟩ := cb.small_card_l C hw card.1.1 big
  exact ⟨B,by',small.enlarge_l (card.1.1.transitive v vm),fun x i xi ia => db _ (all x i xi ia)⟩

/-- 单个 K 集合内的任意外部子集都可覆盖，允许 μ 奇异。 -/
theoremₛ Dj_core_d.cover_l (cy : Dj_core_d k ω Y) (xy : M.MemberSubset X Y)
    (small : M.CardinalLessOrEqual I X μ) : Dj_cover_d k ω μ X := by
  by_cases reg : M.IsRegularCardinal I μ
  · exact cy.regular_cover_l C hw no card.2 reg xy small
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive ω card.2)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  obtain_dep ⟨a,D,am,cof,_,da⟩ := ZF.short_cofinal_l I Z card.1 lim reg
  obtain_dep ⟨r,rm,wr,rr,ar⟩ := ZFC.regular_below_l I C hw card.1 card.2 reg am
  obtain_dep ⟨P,cp,read⟩ := cy.small_family_l Z hw card.1.1
  obtain_dep ⟨f,inj⟩ := small
  let φ : BinarySchema 1 := ⟨closedₛ dj_piece_m⟩
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat b H : φ.denote ρ b H ↔ Dj_piece_d H b f := readₛ dj_piece_sat_l Z.1 _
  obtain_dep ⟨g,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := D) (Y := P) (by
    intro b bd
    obtain_dep ⟨H,hy,sm,hit⟩ := cy.piece_l C hw no card xy inj reg (cof.2.1 b bd)
    exact ⟨H,(read H).mpr ⟨hy,sm⟩,(sat b H).mpr hit⟩)
  obtainₛ R,ran := ⟪ranₛ(g)⟫ via Z, fn
  have rp : M.MemberSubset R P := fun x xr =>
    ((ran x).mp xr).elim fun _ h => fn.output_mem_of_pairMember h
  obtainₛ _,inc := ⟪a ↪ r⟫ using I via (rr.isCardinal.1.transitive a ar)
  have sz := ZF.range_size_l I Z rr.isCardinal.1 (ZF.exists_compositionInjection Z I da inc) fn ran
  have hit := cp.regular_cover_l C hw no wr rr rp sz
  obtain_dep ⟨G,cg,rg,gp,_,gr⟩ := hit.shrink_l Z hw cp rp
  obtainₛ _,up := ⟪r ↪ μ⟫ using I via (card.1.1.transitive r rm)
  apply cg.union_cover_l C hw inf (ZF.exists_compositionInjection Z I gr up)
    (fun H hg => ((read H).mp (gp H hg)).2)
  intro x xx
  obtain_dep ⟨i,im,xi⟩ := inj.1.2.2 x xx
  obtain_dep ⟨b,bd,ib⟩ := (cof.2.2 i).mp im
  obtain_dep ⟨H,_,bh⟩ := fn.2.2 b bd
  exact ⟨H,rg _ ((ran H).mpr ⟨b,bh⟩),(sat b H).mp (pick b H bh) x i xi ib⟩

/-- 序数集版本。大小界由背景模型计算。 -/
theoremₛ dj_cover_l (oa : M.IsOrdinal a) (sub : M.MemberSubset X a)
    (small : M.CardinalLessOrEqual I X μ) : Dj_cover_d k ω μ X :=
  (dj_core_ordinal_l Z _ oa).cover_l C hw no card sub small

end YesMetaZFC.SetTheory.InnerModel
