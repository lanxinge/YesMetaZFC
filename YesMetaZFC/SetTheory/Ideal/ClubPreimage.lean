import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.FunctionPreimage
import YesMetaZFC.SetTheory.Ord.NondecreasingRange

/-! # 正规共尾列与 club 的原像

在极限位置，值域初段仍是连续共尾列，因此保持共尾度。
原像的积点送到原集的积点，不要求原集闭。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {ω μ α β ξ γ ρ θ i y f C D : M.Domain}
local_alias "k" => ZF.modelsKP Z

namespace Structure.IsCofinalOrdinalSequence
variable (cf : M.IsCofinalOrdinalSequence I f ρ θ) (cont : M.IsContinuousOrdinalSequence I f ρ)
include cf Z

theoremₛ strict_l (a : M.PairMember I α ξ f) (b : M.PairMember I β γ f) :
    M.mem α β ↔ M.mem ξ γ := by
  have fn := cf.isSetFunctionFromTo
  have mono : M.IsNondecreasingOrdinalSequence I f ρ :=
    ⟨cf.isIncreasing.1,fun i ir j jr ij x y ix jy => .inr (cf.isIncreasing.2 i ir j jr ij x y ix jy)⟩
  exact ⟨fun ab => cf.isIncreasing.2 α (fn.input_mem_of_pairMember a) β
    (fn.input_mem_of_pairMember b) ab ξ γ a b,mono.reflect_l I k a b⟩

include cont

theoremₛ prefix_club_l (lim : M.IsLimitOrdinal γ) (gb : M.PairMember I γ β f) :
    ∃ D, Oc_club_d β D ∧ ∀ x, M.mem x D ↔ ∃ i, M.mem i γ ∧ M.PairMember I i x f := by
  obtain_dep ⟨g,D,res,ran,cof⟩ := ZF.cf_normal_prefix_l I cf cont lim gb
  have normal : M.IsContinuousOrdinalSequence I g γ := by
    refine ⟨cof.isIncreasing.1,?_⟩
    rintro i ig x ⟨li,ix⟩
    have edge := ((res.2 i x).mp ix).2
    obtain_dep ⟨a,B,r,b,un⟩ := cont.2 i (cf.isSetFunctionFromTo.input_mem_of_pairMember edge) x ⟨li,edge⟩
    refine ⟨a,B,⟨r.1,fun z v => ?_⟩,b,un⟩
    exact (r.2 z v).trans (and_congr_right fun zi =>
      ((res.2 z v).trans (and_iff_right (lim.1.transitive i ig z zi))).symm)
  exact ⟨D,oc_normal_range_club_l I Z cof normal ran,
    fun x => (ran x).trans (exists_congr fun i => res.2 i x)⟩

theoremₛ prefix_cf_l (cg : M.IsCofinality I μ γ) (gb : M.PairMember I γ β f) :
    M.IsCofinality I μ β := by
  obtain_dep ⟨_,seq⟩ := cg.hasCofinalSequence
  obtain_dep ⟨g,_,_,_,p⟩ := ZF.cf_normal_prefix_l I cf cont seq.isLimitOrdinal gb
  obtain_dep ⟨ν,cv⟩ := ZF.cofinality_exists_l I Z p.isLimitOrdinal
  have weak : M.IsCofinalNondecreasingOrdinalSequence I g γ β :=
    ⟨p.1,⟨p.isIncreasing.1,fun i hi j hj ij x y ix jy =>
      .inr (p.isIncreasing.2 i hi j hj ij x y ix jy)⟩,p.2.2⟩
  exact (weak.cofinality_eq_lengthCofinality Z I cg cv).symm ▸ cv

theoremₛ acc_image_l (pre : Ev_preimage_d I f D C)
    (gb : M.PairMember I γ β f) (acc : Oc_acc_d C γ) : Oc_acc_d D β := by
  have fn := cf.isSetFunctionFromTo
  have gr := fn.input_mem_of_pairMember gb
  have o := cf.isIncreasing.1.1.1
  obtain_dep ⟨R,club,read⟩ := cf.prefix_club_l I Z cont (acc.limit_l (o.mem gr)) gb
  have next x (xb : M.mem x β) : ∃ y, M.mem y β ∧ M.mem x y ∧ M.mem y D := by
    obtain_dep ⟨a,ar,xa⟩ := club.2 x xb
    obtain_dep ⟨i,ig,ia⟩ := (read a).mp ar
    obtain_dep ⟨j,jg,ij,jc⟩ := acc.2 i ig
    obtain_dep ⟨y,_,jy⟩ := fn.2.2 j (o.transitive γ gr j jg)
    have yb := (cf.strict_l I Z jy gb).mp jg
    have ay := (cf.strict_l I Z ia jy).mp ij
    exact ⟨y,yb,(cf.isLimitOrdinal.1.mem (fn.output_mem_of_pairMember jy)).transitive a ay x xa,
      (pre.mem_l I fn.1 jy).mp jc⟩
  obtain_dep ⟨i,ig,ic⟩ := acc.1
  obtain_dep ⟨z,_,iz⟩ := fn.2.2 i (o.transitive γ gr i ig)
  exact ⟨⟨z,(cf.strict_l I Z iz gb).mp ig,(pre.mem_l I fn.1 iz).mp ic⟩,next⟩

theoremₛ prefix_acc_l {R} (lim : M.IsLimitOrdinal γ) (gb : M.PairMember I γ β f)
    (cover : ∀ i y, M.PairMember I i y f → M.mem y R) : Oc_acc_d R β := by
  obtain_dep ⟨D,cd,r⟩ := cf.prefix_club_l I Z cont lim gb
  have sub : M.MemberSubset D R := fun x xd =>
    ((r x).mp xd).elim fun i h => cover i x h.2
  obtain_dep ⟨i,ig⟩ := lim.2.1
  obtain_dep ⟨y,_,iy⟩ := cf.isSetFunctionFromTo.2.2 i (cf.isIncreasing.1.1.1.transitive γ
    (cf.isSetFunctionFromTo.input_mem_of_pairMember gb) i ig)
  exact ⟨⟨y,(cf.strict_l I Z iy gb).mp ig,cover i y iy⟩,
    fun x xb => (cd.2 x xb).imp fun y h => ⟨cd.1.1 y h.1,h.2,sub y h.1⟩⟩

/-- 共尾度不可数时，目标 club 与值域初段有任意高的共同积点。 -/
theoremₛ preimage_club_l (hw : M.IsOmega ω) (wm : M.mem ω μ) (cg : M.IsCofinality I μ γ)
    (gb : M.PairMember I γ β f) (club : Oc_club_d β D) (pre : Ev_preimage_d I f D C) :
    Oc_club_d γ C := by
  have fn := cf.isSetFunctionFromTo
  obtain_dep ⟨_,seq⟩ := cg.hasCofinalSequence
  obtain_dep ⟨R,cr,r⟩ := cf.prefix_club_l I Z cont seq.isLimitOrdinal gb
  have cb := cf.prefix_cf_l I Z cont cg gb
  have ir i (ig : M.mem i γ) := cf.isIncreasing.1.1.1.transitive γ (fn.input_mem_of_pairMember gb) i ig
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i ic
    obtain_dep ⟨z,zd,iz⟩ := (pre i).mp ic
    exact (cf.strict_l I Z iz gb).mpr (club.1.1 z zd)
  · intro i ig acc
    obtain_dep ⟨x,_,ix⟩ := fn.2.2 i (ir i ig)
    exact (pre.mem_l I fn.1 ix).mpr (club.1.2 x ((cf.strict_l I Z ix gb).mp ig)
      (cf.acc_image_l I Z cont pre ix acc))
  · intro i ig
    obtain_dep ⟨x,_,ix⟩ := fn.2.2 i (ir i ig)
    obtain_dep ⟨y,yb,xy,ar,ad⟩ := oc_common_acc_l I Z hw wm cb cr.1.1 club.1.1 cr.2 club.2
      ((cf.strict_l I Z ix gb).mp ig)
    obtain_dep ⟨j,_,jy⟩ := (r y).mp (cr.1.2 y yb ar)
    exact ⟨j,(pre.mem_l I fn.1 jy).mpr (club.1.2 y yb ad),(cf.strict_l I Z ix jy).mpr xy⟩

omit cont in
theoremₛ preimage_cut_l {S T} (pre : Ev_preimage_d I f D C) (gb : M.PairMember I γ β f)
    (cut : ∀ x, M.mem x S ↔ M.mem x C ∧ M.mem x γ)
    (cut' : ∀ x, M.mem x T ↔ M.mem x D ∧ M.mem x β) : Ev_preimage_d I f T S := by
  intro i
  refine (cut i).trans ⟨?_,?_⟩
  · rintro ⟨ic,ig⟩
    obtain_dep ⟨y,yd,iy⟩ := (pre i).mp ic
    exact ⟨y,(cut' y).mpr ⟨yd,(cf.strict_l I Z iy gb).mp ig⟩,iy⟩
  · rintro ⟨y,yt,iy⟩
    obtain ⟨yd,yb⟩ := (cut' y).mp yt
    exact ⟨(pre i).mpr ⟨y,yd,iy⟩,(cf.strict_l I Z iy gb).mpr yb⟩

end Structure.IsCofinalOrdinalSequence
end YesMetaZFC.SetTheory
