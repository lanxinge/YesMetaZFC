import YesMetaZFC.SetTheory.Ord.TailReindex
import YesMetaZFC.SetTheory.Ideal.ClubPreimage

/-! # 尾段编号保持截止点及共尾度

在区间 [a,b) 中重新编号。对 a < γ ≤ b，把 γ 拉回为编号域的一个初段。
其共尾度与 γ 相同，γ 中任意无界集的原像在该初段中无界。
-/

namespace YesMetaZFC.SetTheory.Ot_reindex_d
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {a b γ δ κ ρ X Y f : M.Domain}
local_alias "k" => ZF.modelsKP Z
variable (t : Ot_reindex_d I b a κ f)
include t Z

theoremₛ prefix_l (lim : M.IsLimitOrdinal γ) (ag : M.mem a γ) (gb : M.MemberSubset γ b)
    (pre : Ev_preimage_d I f γ ρ) :
    M.MemberSubset ρ κ ∧ ∃ g, M.IsRestrictionOf I g f ρ ∧ M.IsCofinalOrdinalSequence I g ρ γ := by
  have fn := t.inject.1
  have sub : M.MemberSubset ρ κ := fun i ir =>
    ((pre i).mp ir).elim fun _ h => fn.input_mem_of_pairMember h.2
  have o := t.ordinal.of_transitive_subset sub (by
    intro i ir j ji
    obtain_dep ⟨x,xg,ix⟩ := (pre i).mp ir
    obtain_dep ⟨y,_,jy⟩ := fn.2.2 j (t.ordinal.transitive i (sub i ir) j ji)
    exact (pre j).mpr ⟨y,lim.1.transitive x xg y ((t.order j i y x jy ix).mp ji),jy⟩)
  obtainₛ g,r := ⟪f ↾ ρ⟫ using I
  have res := r.isSetFunctionFromTo fn sub
  have below i (_ : M.mem i ρ) y (iy : M.PairMember I i y g) :=
    (pre.mem_l I fn.1 ((r.2 i y).mp iy).2).mp ((r.2 i y).mp iy).1
  have seq : M.IsOrdinalValuedSequence I g ρ :=
    ⟨⟨o,res.1,res.2.1⟩,fun i ir y iy => lim.1.mem (below i ir y iy)⟩
  obtainₛ R,ran := ⟪ranₛ(g)⟫ via res
  refine ⟨sub,g,r,lim,⟨seq,fun i _ j _ ij x y ix jy =>
    (t.order i j x y ((r.2 i x).mp ix).2 ((r.2 j y).mp jy).2).mp ij⟩,
    ⟨lim.1,seq,R,ran,?_⟩,below⟩
  intro x
  constructor
  · intro xg
    have above : ∃ y, M.mem y γ ∧ M.mem x y ∧ (a = y ∨ M.mem a y) := by
      rcases lim.1.compare_eq_l Z.1 ag xg with eq | ax | xa
      · obtain_dep ⟨y,yg,xy⟩ := lim.2.2 x xg
        exact ⟨y,yg,xy,.inr (eq.symm ▸ xy)⟩
      · obtain_dep ⟨y,yg,xy⟩ := lim.2.2 x xg
        exact ⟨y,yg,xy,.inr ((lim.1.mem yg).transitive x xy a ax)⟩
      · exact ⟨a,ag,xa,.inl rfl⟩
    obtain_dep ⟨y,yg,xy,ay⟩ := above
    obtain_dep ⟨i,iy⟩ := (t.range y).mpr ⟨gb y yg,ay⟩
    exact ⟨y,(ran y).mpr ⟨i,(r.2 i y).mpr ⟨(pre i).mpr ⟨y,yg,iy⟩,iy⟩⟩,xy⟩
  · rintro ⟨y,yr,xy⟩
    obtain_dep ⟨i,iy⟩ := (ran y).mp yr
    exact lim.1.transitive y (below _ (res.input_mem_of_pairMember iy) _ iy) x xy

theoremₛ cofinality_l (cf : M.IsCofinality I δ γ) (ag : M.mem a γ) (gb : M.MemberSubset γ b)
    (pre : Ev_preimage_d I f γ ρ) : M.MemberSubset ρ κ ∧ M.IsCofinality I δ ρ := by
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨sub,g,_,p⟩ := t.prefix_l I Z seq.isLimitOrdinal ag gb pre
  have weak : M.IsCofinalNondecreasingOrdinalSequence I g ρ γ :=
    ⟨p.1,⟨p.isIncreasing.1,fun i hi j hj ij x y ix jy =>
      .inr (p.isIncreasing.2 i hi j hj ij x y ix jy)⟩,p.2.2⟩
  obtain_dep ⟨μ,cr⟩ := ZF.cofinality_exists_l I Z (p.length_isLimitOrdinal Z)
  exact ⟨sub,weak.cofinality_eq_lengthCofinality Z I cr cf ▸ cr⟩

omit Z in
theoremₛ unbounded_l (o : M.IsOrdinal γ) (gb : M.MemberSubset γ b)
    (pre : Ev_preimage_d I f γ ρ) (sub : M.MemberSubset X γ) (un : Oc_unbounded_d γ X)
    (yx : Ev_preimage_d I f X Y) : M.MemberSubset Y ρ ∧ Oc_unbounded_d ρ Y := by
  refine ⟨fun i iy => (pre i).mpr (((yx i).mp iy).imp fun z h => ⟨sub z h.1,h.2⟩),?_⟩
  intro i ir
  obtain_dep ⟨x,xg,ix⟩ := (pre i).mp ir
  obtain_dep ⟨z,zx,xz⟩ := un x xg
  have az := ((t.range x).mp ⟨i,ix⟩).2.elim (fun e => e.symm ▸ xz)
    ((o.mem (sub z zx)).transitive x xz a)
  obtain_dep ⟨j,jz⟩ := (t.range z).mpr ⟨gb z (sub z zx),.inr az⟩
  exact ⟨j,(yx j).mpr ⟨z,zx,jz⟩,(t.order i j x z ix jz).mpr xz⟩

end YesMetaZFC.SetTheory.Ot_reindex_d
