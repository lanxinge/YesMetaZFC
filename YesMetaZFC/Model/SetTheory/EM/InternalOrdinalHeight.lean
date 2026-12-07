import YesMetaZFC.Model.SetTheory.EM.ClubComparison
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalPrefix

section _merged_0_OrdinalHeight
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
  obtain_dep ⟨R,γ,relation,well,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal z I ord sub
  have γo := type.isOrdinal z I well
  obtain_dep ⟨g,coll,range⟩ := type
  have fg : M.IsSetFunctionFromTo I g O γ := ⟨coll.1,coll.2.1,fun x hx =>
    ((coll.2.1 x).mp hx).imp fun y xy => ⟨(range y).mpr ⟨x,xy⟩,xy⟩⟩
  have bg : M.IsSetBijectionFromTo I g O γ := ⟨⟨fg,coll.isSetInjective z I well⟩,fun y hy =>
    ((range y).mp hy).imp fun x xy => ⟨fg.input_mem_of_pairMember xy,xy⟩⟩
  have read {x y a b} (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) : M.mem x y ↔ M.mem a b :=
    ⟨fun xy => (coll.relation_iff_mem z I well xa yb).mp ((relation x y).mpr
      ⟨fg.input_mem_of_pairMember xa,fg.input_mem_of_pairMember yb,xy⟩),
      fun ab => ((relation x y).mp ((coll.relation_iff_mem z I well xa yb).mpr ab)).2.2⟩
  obtain_dep ⟨f,ff,raw⟩ := ZF.exists_compositionFunction z I en fg
  have comp i a : Rd_entry_d i a f ↔ ∃ x, Rd_entry_d i x e ∧ Rd_entry_d x a g :=
    (raw i a).trans ⟨And.right,fun ⟨x,ix,xa⟩ => ⟨en.input_mem_of_pairMember ix,x,ix,xa⟩⟩
  have fi : M.IsIncreasingOrdinalSequence I f δ := ⟨⟨⟨lim.1,ff.1,ff.2.1⟩,
    fun _ _ _ h => γo.mem (ff.output_mem_of_pairMember h)⟩,by
    intro i hi j hj ij a b ia jb
    obtain_dep ⟨x,ix,xa⟩ := (comp i a).mp ia
    obtain_dep ⟨y,jy,yb⟩ := (comp j b).mp jb
    exact (read xa yb).mp (inc.2 i hi j hj ij x y ix jy)⟩
  have noDrop := nm_no_drop_l I z lim.1 ff (fun i j a b ij ia jb =>
    fi.2 i (ff.input_mem_of_pairMember ia) j (ff.input_mem_of_pairMember jb) ij a b ia jb)
  have cut {i b c} (il : M.IsLimitOrdinal i) (ib : Rd_entry_d i b e) (bc : Rd_entry_d b c g) : M.mem c δ := by
    obtain_dep ⟨P,μ,hμ,ps,smallP⟩ := small i b il ib
    obtain_dep ⟨v,vg⟩ := ZF.exists_restriction z I g P
    have vP := vg.isSetFunctionFromTo fg (fun x hx => ((ps x).mp hx).1)
    have vc : M.IsSetFunctionFromTo I v P c := ⟨vP.1,vP.2.1,fun x hx =>
      (vP.2.2 x hx).imp fun y hy => ⟨(read ((vg.2 x y).mp hy.2).2 bc).mp ((ps x).mp hx).2,hy.2⟩⟩
    have onto : M.IsSetSurjectiveOnto I v P c := by
      intro y hy
      obtain_dep ⟨x,hx,xy⟩ := bg.2 y (γo.transitive c (fg.output_mem_of_pairMember bc) y hy)
      have xp := (ps x).mpr ⟨hx,(read xy bc).mpr hy⟩
      exact ⟨x,xp,(vg.2 x y).mpr ⟨xp,xy⟩⟩
    have sz := ZF.ordinal_image_bound_l I z (lim.1.mem hμ) smallP vc onto
    rcases Structure.IsOrdinal.trichotomy z.1 (γo.mem (fg.output_mem_of_pairMember bc)) lim.1
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp c δ) with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I z reg.1 hμ (z.1.eq_of_same_members c δ eq ▸ sz)).elim
    · exact lt
    · obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection z I (source := δ)
          ((γo.mem (fg.output_mem_of_pairMember bc)).transitive δ gt)
      obtain_dep ⟨j,ji⟩ := sz
      exact (ZF.cardinal_not_le_member_l I z reg.1 hμ (ZF.exists_compositionInjection z I ii ji)).elim
  have eq : γ = δ := by
    rcases Structure.IsOrdinal.trichotomy z.1 γo lim.1 (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp γ δ) with eq | lt | gt
    · exact z.1.eq_of_same_members γ δ eq
    · obtain_dep ⟨x,xx,edge⟩ := ff.2.2 γ lt
      exact (noDrop γ x edge xx).elim
    · obtain_dep ⟨x,xO,xδ⟩ := bg.2 δ gt
      obtain_dep ⟨i,y,iy,xy⟩ := cofinal x xO
      have iδ := en.input_mem_of_pairMember iy
      obtain_dep ⟨j,_,jl,ij,jδ,_⟩ := ZF.oa_omega_bound_l z I hw lim reg above iδ
      obtain_dep ⟨b,bO,jb⟩ := en.2.2 j jδ
      obtain_dep ⟨c,_,bc⟩ := fg.2.2 b bO
      have yb := inc.2 i iδ j jδ ij y b iy jb
      have δc := (read xδ bc).mp ((ord.mem (sub b bO)).transitive y yb x xy)
      exact (KP.mem_irrefl_d kp δ (lim.1.transitive c (cut jl jb bc) δ δc)).elim
  subst γ
  obtain_dep ⟨C,cs⟩ := ZF.exists_range_of_setFunction z I ff.1 ff.2.1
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
    obtain_dep ⟨b,βb,bc⟩ := (comp β c).mp βc
    obtain_dep ⟨r,rf⟩ := ZF.exists_restriction z I f β
    have fr := rf.isSetFunctionFromTo ff (lim.1.transitive β hβ)
    obtain_dep ⟨A,ar⟩ := ZF.exists_range_of_setFunction z I fr.1 fr.2.1
    refine ⟨r,A,rf,ar,fun a => ⟨?_,?_⟩⟩
    · intro ac
      obtain_dep ⟨x,xO,xa⟩ := bg.2 a (lim.1.transitive c (ff.output_mem_of_pairMember βc) a ac)
      obtain_dep ⟨i,y,hi,iy,xy⟩ := gap β b bl βb x xO ((read xa bc).mpr ac)
      have yO := en.output_mem_of_pairMember iy
      obtain_dep ⟨d,_,yd⟩ := fg.2.2 y yO
      exact ⟨d,(ar d).mpr ⟨i,(rf.2 i d).mpr ⟨hi,(comp i d).mpr ⟨y,iy,yd⟩⟩⟩,(read xa yd).mp xy⟩
    · rintro ⟨d,hd,ad⟩
      obtain_dep ⟨i,id⟩ := (ar d).mp hd
      obtain_dep ⟨hi,fd⟩ := (rf.2 i d).mp id
      exact (lim.1.mem (ff.output_mem_of_pairMember βc)).transitive d
        (fi.2 i (ff.input_mem_of_pairMember fd) β hβ hi d c fd βc) a ad⟩
  exact_pack ⟨R,g,f,C,relation,⟨g,coll,range⟩,bg,fun _ _ _ _ => read,comp,bij,normal,oc_enum_club_l z lim subC bij normal⟩

end YesMetaZFC.SetTheory.Internal
end _merged_0_OrdinalHeight

section _merged_1_InternalOrdinalHeight
/-! # 同一正规测度所实现的任意小项模型的连续性与高度 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

/-- 序数值域的共同高度见证。域和图均是背景模型中的实际集合。 -/
noncomputable def Ep_height_d (I : kpair_convention_l.Interpretation M) (ω δ e c X B u R K : M.Domain) : Prop :=
  ∃ C T L V P D f O E F g j S q Q v P₀,
    Bp_initial_d I e δ L ∧ M.IsRestrictionOf I E e δ ∧
    (∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L) ∧ Et_flat_d I ω c X u V C T P D f ∧
    Et_quotient_d D f X R S q Q v P₀ ∧
    (∀ x, M.mem x O ↔ M.IsOrdinal x ∧ ∃ a, Rd_entry_d a x v) ∧
    (∀ x y, Rd_entry_d x y F ↔ M.mem x O ∧ M.mem y O ∧ M.mem x y) ∧
    M.IsWellOrderType I F O δ ∧ M.IsSetBijectionFromTo I g O δ ∧
    (∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b)) ∧
    (∀ i y, Rd_entry_d i y j ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y g) ∧
    M.IsSetBijectionFromTo I j δ K ∧ M.IsNormalOrdinalSequence I j δ ∧ Oc_club_d δ K ∧
    (∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b E → ∃ L' V' P' D' f' E',
      Bp_initial_d I e β L' ∧ M.IsSetBijectionFromTo I E' β L' ∧
      (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧
      Et_flat_d I ω c X u V' C T P' D' f' ∧
      ∀ x, (M.IsOrdinal x ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b) ∧
    ∀ β a ν, M.IsLimitOrdinal β → M.PairMember I β a j → M.IsInfiniteCardinal I ω ν →
      M.CardinalLessOrEqual I B ν → M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I a ν

/-- 对实际项域限制种子并取序数值域。所得良序的序型恰为指标 δ，且实际坍塌图把
    不可分辨元送成 δ 上的连续 club 枚举。整个证明消费同一测度与实际公式、参数图。 -/
theorem Et_flat_d.ordinal_height_l (z : M.Models ZF)
    {ω κ δ U H e c X R B V u C T P D f μ : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u V C T P D f)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) δ) (δκ : M.MemberSubset δ κ)
    (hμ : M.mem μ δ) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP z)) ω κ c X B u H)
    (seeds : ∀ y, M.mem y V ↔ M.mem y B ∨ M.mem y H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ L V₀ P₀ D₀ f₀ O E F g j K,
      Bp_initial_d I e δ L ∧ M.IsRestrictionOf I E e δ ∧
      (∀ x, M.mem x V₀ ↔ M.mem x B ∨ M.mem x L) ∧ Et_flat_d I ω c X u V₀ C T P₀ D₀ f₀ ∧
      (∀ x, M.mem x O ↔ M.mem x κ ∧ ∃ t, Rd_entry_d t x f₀) ∧
      (∀ x y, Rd_entry_d x y F ↔ M.mem x O ∧ M.mem y O ∧ M.mem x y) ∧
      M.IsWellOrderType I F O δ ∧ M.IsSetBijectionFromTo I g O δ ∧
      (∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b)) ∧
      (∀ i y, Rd_entry_d i y j ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y g) ∧
      M.IsSetBijectionFromTo I j δ K ∧ M.IsNormalOrdinalSequence I j δ ∧ Oc_club_d δ K ∧
      (∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b E → ∃ L' V' P' D' f' E',
        Bp_initial_d I e β L' ∧ M.IsSetBijectionFromTo I E' β L' ∧
        (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧
        Et_flat_d I ω c X u V' C T P' D' f' ∧
        ∀ x, (M.mem x κ ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b) ∧
      ∀ β a ν, M.IsLimitOrdinal β → Rd_entry_d β a j → M.IsInfiniteCardinal I ω ν →
        M.CardinalLessOrEqual I B ν → M.CardinalLessOrEqual I β ν → M.CardinalLessOrEqual I a ν := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have subH := measure.ultra.1.1 H large
  have lim : M.IsLimitOrdinal κ := ⟨ord,(measure.ultra.2.1 H large).imp fun y hy => subH y hy,
    fun i hi => (nm_large_unbounded_l z ord measure.ultra measure.nonprincipal measure.complete large i hi).imp
      fun y hy => ⟨subH y hy.1,hy.2⟩⟩
  obtain_dep ⟨C',T',A,o,p,W,codes,labels,alphabet,words,hom⟩ := ready
  have eC := scode_unique_l I z.1 codes terms.codes
  subst C'
  have eT := z.1.eq_of_same_members T' T (fun t => (labels t).trans (terms.labels t).symm)
  subst T'
  have stage {α} (αo : M.IsOrdinal α) (ακ : M.MemberSubset α κ) := terms.prefix_l z hw αo ακ seeds en.1.1 inc
  have certificate : Ep_ready_d I ω κ c X B u H :=
    ⟨C,T,A,o,p,W,terms.codes,terms.labels,alphabet,words,hom⟩
  obtain_dep ⟨L,V₀,P₀,D₀,f₀,E,initial,res,eb,ei,union,part,read⟩ := stage reg.1.1 δκ
  obtain_dep ⟨Y,range⟩ := ZF.exists_range_of_setFunction z I part.graph.1 part.graph.2.1
  obtain_dep ⟨O,os⟩ := KP.intersection_exists_d kp κ Y
  have ospec x : M.mem x O ↔ M.mem x κ ∧ ∃ t, Rd_entry_d t x f₀ := (os x).trans (and_congr_right fun _ => range x)
  have eO : M.IsSetFunctionFromTo I E δ O := ⟨eb.1.1.1,eb.1.1.2.1,fun i hi =>
    (eb.1.1.2.2 i hi).imp fun y iy => ⟨(ospec y).mpr ⟨subH y (en.1.1.output_mem_of_pairMember ((res.2 i y).mp iy.2).2),
      part.seed_l z hw source tr ((union y).mpr (Or.inr iy.1))⟩,iy.2⟩⟩
  have bound_stage {α L Vₐ Pₐ Dₐ fₐ Eₐ t x : M.Domain} (αl : M.IsLimitOrdinal α)
      (ea : M.IsSetBijectionFromTo I Eₐ α L) (res : M.IsRestrictionOf I Eₐ e α)
      (union : ∀ y, M.mem y Vₐ ↔ M.mem y B ∨ M.mem y L)
      (part : Et_flat_d I ω c X u Vₐ C T Pₐ Dₐ fₐ)
      (read : ∀ t x, Rd_entry_d t x fₐ → Rd_entry_d t x f)
      (hx : M.mem x κ) (tx : Rd_entry_d t x fₐ) :
      ∃ i y, M.mem i α ∧ Rd_entry_d i y Eₐ ∧ M.mem x y := by
    obtain_dep ⟨l,s,F,i,code,hi,_,Fs,supp⟩ := part.support_l z hw αl ea (part.graph.input_mem_of_pairMember tx)
    obtain_dep ⟨y,_,iy⟩ := ea.1.1.2.2 i hi
    have ie := ((res.2 i y).mp iy).2
    refine ⟨i,y,hi,iy,terms.ordinal_bound_l z hw lim measure large alphabet words hom seeds en inc ie hx (read t x tx) ?_⟩
    intro l' s' j b a code' jb ab nb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
    obtain_dep ⟨l',_,s',hs,q⟩ := (part.domain t).mp (part.graph.input_mem_of_pairMember tx)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code q
    obtain_dep ⟨n,_,fn⟩ := (part.params s).mp hs
    have bL := ((union b).mp (fn.output_mem_of_pairMember jb)).resolve_left nb
    obtain_dep ⟨k,_,kb⟩ := ea.2 b bL
    have eq := en.1.2 a k b ab ((res.2 k b).mp kb).2
    exact eq.symm ▸ Fs k ((supp k).mpr ⟨b,j,kb,jb⟩)
  have cofinal x (hx : M.mem x O) : ∃ i y, Rd_entry_d i y E ∧ M.mem x y := by
    obtain_dep ⟨hx,t,tx⟩ := (ospec x).mp hx
    obtain_dep ⟨i,y,_,iy,xy⟩ := bound_stage reg.isLimitOrdinal eb res union part (fun t x h => ((read t x).mp h).1) hx tx
    exact ⟨i,y,iy,xy⟩
  have short β b (bl : M.IsLimitOrdinal β) (βb : Rd_entry_d β b E) :
      ∃ L' V' P' D' f' E', Bp_initial_d I e β L' ∧ M.IsRestrictionOf I E' e β ∧
        M.IsSetBijectionFromTo I E' β L' ∧ (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧
        Et_flat_d I ω c X u V' C T P' D' f' ∧ (∀ t x, Rd_entry_d t x f' → Rd_entry_d t x f) ∧
        ∀ x, (M.mem x κ ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b := by
    have βδ := eb.1.1.input_mem_of_pairMember βb
    have βκ := δκ β βδ
    have βe := ((res.2 β b).mp βb).2
    obtain_dep ⟨L',V',P',D',f',E',cut,res',eb',_,union',part',read'⟩ := stage bl.1 (ord.transitive β βκ)
    have exactCut := terms.limit_ordinal_cut_l z hw lim bl βe measure large certificate seeds en inc cut union' part' read'
    refine_pack ⟨L',V',P',D',f',E',cut,res',eb',union',part',fun t x h => ((read' t x).mp h).1,fun x => ?_⟩
    refine ⟨?_,fun ⟨hx,xb⟩ => ?_⟩
    · intro hx
      have xb := ((exactCut x).mp hx).1
      obtain_dep ⟨xκ,t,tx⟩ := hx
      obtain_dep ⟨full,l,s,ls,params⟩ := (read' t x).mp tx
      have inSeed i y (iy : Rd_entry_d i y s) : M.mem y V₀ := by
        refine (union y).mpr (((union' y).mp (params i y iy)).imp_right ?_)
        intro hy
        obtain_dep ⟨j,hj,jy⟩ := (cut y).mp hy
        exact (initial y).mpr ⟨j,reg.1.1.transitive β βδ j hj,jy⟩
      exact ⟨(ospec x).mpr ⟨xκ,t,(read t x).mpr ⟨full,l,s,ls,inSeed⟩⟩,xb⟩
    · obtain_dep ⟨_,t,tx⟩ := (ospec x).mp hx
      exact (exactCut x).mpr ⟨xb,t,((read t x).mp tx).1⟩
  have before β b (bl : M.IsLimitOrdinal β) (βb : Rd_entry_d β b E) :
      (∀ x, M.mem x O → M.mem x b → ∃ i y, M.mem i β ∧ Rd_entry_d i y E ∧ M.mem x y) ∧
      ∀ ν, M.IsInfiniteCardinal I ω ν → M.CardinalLessOrEqual I B ν → M.CardinalLessOrEqual I β ν →
        ∃ P, (∀ x, M.mem x P ↔ M.mem x O ∧ M.mem x b) ∧ M.CardinalLessOrEqual I P ν := by
    have βδ := eb.1.1.input_mem_of_pairMember βb
    obtain_dep ⟨_,_,_,_,f',_,_,res',eb',union',part',read',exactCut⟩ := short β b bl βb
    have capture x (hx : M.mem x O) (xb : M.mem x b) : ∃ t, Rd_entry_d t x f' := by
      exact ((exactCut x).mpr ⟨hx,xb⟩).2
    refine ⟨?_,?_⟩
    · intro x hx xb
      obtain_dep ⟨t,tx⟩ := capture x hx xb
      obtain_dep ⟨i,y,hi,iy,xy⟩ := bound_stage bl eb' res' union' part' read'
        ((ospec x).mp hx).1 tx
      exact ⟨i,y,hi,(res.2 i y).mpr ⟨reg.1.1.transitive β βδ i hi,((res'.2 i y).mp iy).2⟩,xy⟩
    · intro ν inf bν aν
      obtain_dep ⟨i,ii⟩ := bν
      obtain_dep ⟨k,kk⟩ := aν
      obtain_dep ⟨v,iv,_⟩ := ZF.exists_inverseBijectionWithPairs z I eb'
      have szV := ZF.infinite_union_two_l I z hw inf ⟨i,ii⟩
        (ZF.exists_compositionInjection z I iv.1 kk) union'
      obtain_dep ⟨Y',yr⟩ := ZF.exists_range_of_setFunction z I part'.graph.1 part'.graph.2.1
      obtain_dep ⟨P,ps⟩ := KP.intersection_exists_d kp O b
      obtain_dep ⟨l,ll⟩ := ZF.exists_inclusionInjection z I (source := P) (target := Y') (fun x hx =>
        (yr x).mpr (capture x ((ps x).mp hx).1 ((ps x).mp hx).2))
      obtain_dep ⟨m,mm⟩ := part'.range_bound_l z hw inf szV yr
      exact ⟨P,ps,ZF.exists_compositionInjection z I ll mm⟩
  have small β b (bl : M.IsLimitOrdinal β) (βb : Rd_entry_d β b E) :
      ∃ P ν, M.mem ν δ ∧ (∀ x, M.mem x P ↔ M.mem x O ∧ M.mem x b) ∧ M.CardinalLessOrEqual I P ν := by
    obtain_dep ⟨ν,hν,inf,bν,aν⟩ := ZF.common_cardinal_l I z reg.1.1 above hμ (eb.1.1.input_mem_of_pairMember βb)
    obtain_dep ⟨i,ii⟩ := bound
    obtain_dep ⟨l,ll⟩ := bν
    obtain_dep ⟨P,ps,sz⟩ := (before β b bl βb).2 ν inf (ZF.exists_compositionInjection z I ii ll) aν
    exact ⟨P,ν,hν,ps,sz⟩
  obtain_dep ⟨F,g,j,K,Fread,type,bg,iso,comp,bj,normal,club⟩ := ep_ordinal_height_l z hw above reg ord
    (fun x hx => ((ospec x).mp hx).1) eO ei cofinal (fun β b bl βb => (before β b bl βb).1) small
  refine_pack ⟨L,V₀,P₀,D₀,f₀,O,E,F,g,j,K,initial,res,union,part,ospec,Fread,type,bg,iso,comp,bj,normal,club,?_,?_⟩
  · intro β b bl βb
    obtain_dep ⟨L',V',P',D',f',E',init',_,eb',union',part',_,cut⟩ := short β b bl βb
    exact_pack ⟨L',V',P',D',f',E',init',eb',union',part',cut⟩
  intro β a ν bl βa inf bν aν
  obtain_dep ⟨b,βb,ba⟩ := (comp β a).mp βa
  obtain_dep ⟨P,ps,sz⟩ := (before β b bl βb).2 ν inf bν aν
  obtain_dep ⟨v,vr⟩ := ZF.exists_restriction z I g P
  have vf := vr.isSetFunctionFromTo bg.1.1 (fun x hx => ((ps x).mp hx).1)
  have vfa : M.IsSetFunctionFromTo I v P a := ⟨vf.1,vf.2.1,fun x hx => (vf.2.2 x hx).imp fun y hy =>
    ⟨(iso x b y a ((vr.2 x y).mp hy.2).2 ba).mp ((ps x).mp hx).2,hy.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I v P a := by
    intro y hy
    obtain_dep ⟨x,hx,xy⟩ := bg.2 y (reg.1.1.transitive a (bg.1.1.output_mem_of_pairMember ba) y hy)
    have px := (ps x).mpr ⟨hx,(iso x b y a xy ba).mpr hy⟩
    exact ⟨x,px,(vr.2 x y).mpr ⟨px,xy⟩⟩
  exact ZF.ordinal_image_bound_l I z inf.1.1 sz vfa onto

/-- 在原相对层的序数截口上，连续性和高度适用于实际取值商的全部序数值。 -/
theorem ep_height_l (z : M.Models ZF)
    {ω κ δ U H e c X R B u μ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) δ) (δκ : M.MemberSubset δ κ)
    (hμ : M.mem μ δ) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (top : ¬ M.mem κ X) (base : M.MemberSubset B X) (hu : M.mem u X)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP z)) ω κ c X B u H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) :
    ∃ K, Ep_height_d (kp_pair_l (ZF.modelsKP z)) ω δ e c X B u R K := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain_dep ⟨V,seeds⟩ := KP.exists_unionOfTwo kp B H
  obtain_dep ⟨C,T,P,D,f,terms⟩ := et_flat_exists_l I z hw c hu
    (fun x hx => ((seeds x).mp hx).elim (base x) (fun hx => sub x (measure.ultra.1.1 H large x hx)))
  obtain_dep ⟨L,V₀,P₀,D₀,f₀,O,E,F,g,j,K,init,res,small,part,read,rel,type,bg,iso,comp,bj,normal,club,short,budget⟩ :=
    terms.ordinal_height_l z hw ord above reg δκ hμ bound source tr measure large ready seeds en inc
  have fn := fn0_of_function_l kp part.graph
  obtain_dep ⟨S,q,Q,v,P₁,quotient⟩ := et_quotient_exists_l z fn R
  obtain_dep ⟨Y,_,yr,onto⟩ := quotient.range_l z fn
  have exactOrd x (hx : M.mem x X) (ox : M.IsOrdinal x) : M.mem x κ := by
    rcases Structure.IsOrdinal.trichotomy z.1 ox ord (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp x κ) with eq | lt | gt
    · exact (top (z.1.eq_of_same_members x κ eq ▸ hx)).elim
    · exact lt
    · exact (top (tr x hx κ gt)).elim
  refine_pack ⟨K,C,T,L,V₀,P₀,D₀,f₀,O,E,F,g,j,S,q,Q,v,P₁,init,res,small,part,quotient,
    ?_,rel,type,bg,iso,comp,bj,normal,club,?_,budget⟩
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨hx,t,tx⟩ := (read x).mp hx
      obtain_dep ⟨a,_,ax⟩ := onto x ((yr x).mpr ⟨t,tx⟩)
      exact ⟨ord.mem hx,a,ax⟩
    · rintro ⟨ox,a,ax⟩
      obtain_dep ⟨t,ta⟩ := (quotient.classes.range a).mp (quotient.values.bound_l ax).1
      obtain_dep ⟨y,_,ty⟩ := part.graph.2.2 t (quotient.classes.function.bound_l ta).1
      have eq := (fn0_function_l kp quotient.values).1.2 a y x (quotient.commute t a y ta ty) ax
      exact (read x).mpr ⟨exactOrd x (quotient.values.bound_l ax).2 ox,t,eq ▸ ty⟩
  · intro β b bl βb
    obtain_dep ⟨L',V',P',D',f',E',init',eb',union',part',cut⟩ := short β b bl βb
    refine_pack ⟨L',V',P',D',f',E',init',eb',union',part',fun x => ?_⟩
    exact (and_congr_left fun ⟨t,tx⟩ => ⟨exactOrd x (part'.graph.output_mem_of_pairMember tx),ord.mem⟩).trans (cut x)

/-- 在任一实际可测源中，从原可测见证同时产生蓝图及指定长度项商的序数坍塌。
    基集不必是该源中的全体实数。 -/
theorem bp_measurable_height_l (hM : M.Models ZFDC) {𝒞 : OrderedPairConvention}
    (K : 𝒞.Interpretation M) {ω κ δ μ c X R B u : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d K κ)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) δ)
    (hδ : M.mem δ κ) (hμ : M.mem μ δ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (top : ¬ M.mem κ X) (base : M.MemberSubset B X) (hu : M.mem u X) :
    let I := kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))
    ∃ U H e J d K₀, Nm_measure_d κ U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I e κ H ∧ Bp_set_d I ω c X B u H J d ∧
      Ep_height_d I ω δ e c X B u R K₀ := by
  let z := ZFDC.models_zf_l hM
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨ν,hν,inf,μν,_⟩ := ZF.common_cardinal_l I z reg.1.1 above hμ hμ
  obtain_dep ⟨a,ia⟩ := small
  obtain_dep ⟨b,ib⟩ := μν
  have bound := ZF.exists_compositionInjection z I ia ib
  obtain_dep ⟨U,H,e,_,_,_,_,_,J,_,_,d,measure,large,en,inc,_,_,bp,ready⟩ :=
    bp_measurable_ready_l hM K hw meas (meas.1.1.transitive δ hδ ν hν)
      (c := c) (X := X) (u := u) inf bound
  obtain ⟨K₀,height⟩ := ep_height_l z hw meas.1.1 above reg (meas.1.1.transitive δ hδ)
    hν bound source tr sub top base hu measure large ready en inc
  exact_pack ⟨U,H,e,J,d,K₀,measure,large,en,bp,height⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_InternalOrdinalHeight
