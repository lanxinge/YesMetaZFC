import YesMetaZFC.Model.SetTheory.EM.ClubComparison
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # 枚举在实际序数值域的坍塌中连续 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

/-- 在实际序数值域中先取成员良序的序型。小的极限切口界住序型，极限切口的不跳跃性
    给出坍塌枚举的连续性。这里正则性只用于在任意指标后找到非零极限指标。 -/
theorem ep_ordinal_height_l (z : M.Models ZF) {ω κ δ O e : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) δ)
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset O κ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e δ O)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e δ)
    (cofinal : ∀ x, M.mem x O → ∃ i y, Rd_entry_d i y e ∧ M.mem x y)
    (gap : ∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b e → ∀ x, M.mem x O → M.mem x b →
      ∃ i y, M.mem i β ∧ Rd_entry_d i y e ∧ M.mem x y)
    (small : ∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b e →
      ∃ P μ, M.mem μ δ ∧ (∀ x, M.mem x P ↔ M.mem x O ∧ M.mem x b) ∧
        M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) P μ) :
    ∃ R g f C, (∀ x y, Rd_entry_d x y R ↔ M.mem x O ∧ M.mem y O ∧ M.mem x y) ∧
      M.IsWellOrderType (kp_pair_l (ZF.modelsKP z)) R O δ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) g O δ ∧
      (∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b)) ∧
      (∀ i a, Rd_entry_d i a f ↔ ∃ x, Rd_entry_d i x e ∧ Rd_entry_d x a g) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) f δ C ∧
      M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP z)) f δ ∧ Oc_club_d δ C := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let lim := reg.isLimitOrdinal
  obtain ⟨R,γ,relation,well,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal z I ord sub
  have γo := type.isOrdinal z I well
  obtain ⟨g,coll,range⟩ := type
  have fg : M.IsSetFunctionFromTo I g O γ := ⟨coll.1,coll.2.1,fun x hx =>
    ((coll.2.1 x).mp hx).imp fun y xy => ⟨(range y).mpr ⟨x,xy⟩,xy⟩⟩
  have bg : M.IsSetBijectionFromTo I g O γ := ⟨⟨fg,coll.isSetInjective z I well⟩,fun y hy =>
    ((range y).mp hy).imp fun x xy => ⟨fg.input_mem_of_pairMember xy,xy⟩⟩
  have read {x y a b} (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) : M.mem x y ↔ M.mem a b :=
    ⟨fun xy => (coll.relation_iff_mem z I well xa yb).mp ((relation x y).mpr
      ⟨fg.input_mem_of_pairMember xa,fg.input_mem_of_pairMember yb,xy⟩),
      fun ab => ((relation x y).mp ((coll.relation_iff_mem z I well xa yb).mpr ab)).2.2⟩
  obtain ⟨f,ff,raw⟩ := ZF.exists_compositionFunction z I en fg
  have comp i a : Rd_entry_d i a f ↔ ∃ x, Rd_entry_d i x e ∧ Rd_entry_d x a g :=
    (raw i a).trans ⟨And.right,fun ⟨x,ix,xa⟩ => ⟨en.input_mem_of_pairMember ix,x,ix,xa⟩⟩
  have fi : M.IsIncreasingOrdinalSequence I f δ := ⟨⟨⟨lim.1,ff.1,ff.2.1⟩,
    fun _ _ _ h => γo.mem (ff.output_mem_of_pairMember h)⟩,by
    intro i hi j hj ij a b ia jb
    obtain ⟨x,ix,xa⟩ := (comp i a).mp ia
    obtain ⟨y,jy,yb⟩ := (comp j b).mp jb
    exact (read xa yb).mp (inc.2 i hi j hj ij x y ix jy)⟩
  have noDrop := nm_no_drop_l I z lim.1 ff (fun i j a b ij ia jb =>
    fi.2 i (ff.input_mem_of_pairMember ia) j (ff.input_mem_of_pairMember jb) ij a b ia jb)
  have cut {i b c} (il : M.IsLimitOrdinal i) (ib : Rd_entry_d i b e) (bc : Rd_entry_d b c g) : M.mem c δ := by
    obtain ⟨P,μ,hμ,ps,smallP⟩ := small i b il ib
    obtain ⟨v,vg⟩ := ZF.exists_restriction z I g P
    have vP := vg.isSetFunctionFromTo fg (fun x hx => ((ps x).mp hx).1)
    have vc : M.IsSetFunctionFromTo I v P c := ⟨vP.1,vP.2.1,fun x hx =>
      (vP.2.2 x hx).imp fun y hy => ⟨(read ((vg.2 x y).mp hy.2).2 bc).mp ((ps x).mp hx).2,hy.2⟩⟩
    have onto : M.IsSetSurjectiveOnto I v P c := by
      intro y hy
      obtain ⟨x,hx,xy⟩ := bg.2 y (γo.transitive c (fg.output_mem_of_pairMember bc) y hy)
      have xp := (ps x).mpr ⟨hx,(read xy bc).mpr hy⟩
      exact ⟨x,xp,(vg.2 x y).mpr ⟨xp,xy⟩⟩
    have sz := ZF.ordinal_image_bound_l I z (lim.1.mem hμ) smallP vc onto
    rcases Structure.IsOrdinal.trichotomy z.1 (γo.mem (fg.output_mem_of_pairMember bc)) lim.1
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp c δ) with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I z reg.1 hμ (z.1.eq_of_same_members c δ eq ▸ sz)).elim
    · exact lt
    · obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection z I (source := δ)
          ((γo.mem (fg.output_mem_of_pairMember bc)).transitive δ gt)
      obtain ⟨j,ji⟩ := sz
      exact (ZF.cardinal_not_le_member_l I z reg.1 hμ (ZF.exists_compositionInjection z I ii ji)).elim
  have eq : γ = δ := by
    rcases Structure.IsOrdinal.trichotomy z.1 γo lim.1 (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp γ δ) with eq | lt | gt
    · exact z.1.eq_of_same_members γ δ eq
    · obtain ⟨x,xx,edge⟩ := ff.2.2 γ lt
      exact (noDrop γ x edge xx).elim
    · obtain ⟨x,xO,xδ⟩ := bg.2 δ gt
      obtain ⟨i,y,iy,xy⟩ := cofinal x xO
      have iδ := en.input_mem_of_pairMember iy
      obtain ⟨j,_,jl,ij,jδ,_⟩ := ZF.oa_omega_bound_l z I hw lim reg above iδ
      obtain ⟨b,bO,jb⟩ := en.2.2 j jδ
      obtain ⟨c,_,bc⟩ := fg.2.2 b bO
      have yb := inc.2 i iδ j jδ ij y b iy jb
      have δc := (read xδ bc).mp ((ord.mem (sub b bO)).transitive y yb x xy)
      exact (KP.mem_irrefl_d kp δ (lim.1.transitive c (cut jl jb bc) δ δc)).elim
  subst γ
  obtain ⟨C,cs⟩ := ZF.exists_range_of_setFunction z I ff.1 ff.2.1
  have fC : M.IsSetFunctionFromTo I f δ C := ⟨ff.1,ff.2.1,fun i hi =>
    (ff.2.2 i hi).imp fun y hy => ⟨(cs y).mpr ⟨i,hy.2⟩,hy.2⟩⟩
  have subC : M.MemberSubset C δ := fun a ha =>
    ((cs a).mp ha).elim fun _ h => ff.output_mem_of_pairMember h
  have bij : M.IsSetBijectionFromTo I f δ C := ⟨⟨fC,by
    intro i j a ia ja
    have hi := ff.input_mem_of_pairMember ia
    have hj := ff.input_mem_of_pairMember ja
    rcases lim.1.wellOrder.linear.compare i hi j hj with eq | lt | gt
    · exact z.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d kp a (fi.2 i hi j hj lt a a ia ja)).elim
    · exact (KP.mem_irrefl_d kp a (fi.2 j hj i hi gt a a ja ia)).elim⟩,
    fun a ha => ((cs a).mp ha).imp fun i ia => ⟨ff.input_mem_of_pairMember ia,ia⟩⟩
  have normal : M.IsNormalOrdinalSequence I f δ := ⟨fi,fi.1,by
    intro β hβ c ⟨bl,βc⟩
    obtain ⟨b,βb,bc⟩ := (comp β c).mp βc
    obtain ⟨r,rf⟩ := ZF.exists_restriction z I f β
    have fr := rf.isSetFunctionFromTo ff (lim.1.transitive β hβ)
    obtain ⟨A,ar⟩ := ZF.exists_range_of_setFunction z I fr.1 fr.2.1
    refine ⟨r,A,rf,ar,fun a => ⟨?_,?_⟩⟩
    · intro ac
      obtain ⟨x,xO,xa⟩ := bg.2 a (lim.1.transitive c (ff.output_mem_of_pairMember βc) a ac)
      obtain ⟨i,y,hi,iy,xy⟩ := gap β b bl βb x xO ((read xa bc).mpr ac)
      have yO := en.output_mem_of_pairMember iy
      obtain ⟨d,_,yd⟩ := fg.2.2 y yO
      exact ⟨d,(ar d).mpr ⟨i,(rf.2 i d).mpr ⟨hi,(comp i d).mpr ⟨y,iy,yd⟩⟩⟩,(read xa yd).mp xy⟩
    · rintro ⟨d,hd,ad⟩
      obtain ⟨i,id⟩ := (ar d).mp hd
      obtain ⟨hi,fd⟩ := (rf.2 i d).mp id
      exact (lim.1.mem (ff.output_mem_of_pairMember βc)).transitive d
        (fi.2 i (ff.input_mem_of_pairMember fd) β hβ hi d c fd βc) a ad⟩
  exact ⟨R,g,f,C,relation,⟨g,coll,range⟩,bg,fun _ _ _ _ => read,comp,bij,normal,oc_enum_club_l z lim subC bij normal⟩

end YesMetaZFC.SetTheory.Internal
