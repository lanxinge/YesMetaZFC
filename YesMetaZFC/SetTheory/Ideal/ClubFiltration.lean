import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # 正则基数上的连续小集列及其初段一致性 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_filtration_d / oc_filtration_m (κ X F) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(F) ∧ Formula.satisfies_isDomain_iff(κ,F) ∧
    (∀ i A, Formula.satisfies_orderedPairMem_iff(i,A,F) →
      A ⊆ X ∧ ∃ a ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(A,a)) ∧
    (∀ i j A B, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,A,F) →
      Formula.satisfies_orderedPairMem_iff(j,B,F) → A ⊆ B) ∧
    (∀ i A, Formula.satisfies_isLimitOrdinal_iff(i) → Formula.satisfies_orderedPairMem_iff(i,A,F) →
      ∀ x, x ∈ A ↔ ∃ j ∈ i, ∃ B, Formula.satisfies_orderedPairMem_iff(j,B,F) ∧ x ∈ B) ∧
    ∀ x ∈ X, ∃ i, ∃ A, Formula.satisfies_orderedPairMem_iff(i,A,F) ∧ x ∈ A⟫

private set_predicate Oc_filtration_at_d / oc_filtration_at_m (F x i) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i,A,F) ∧ x ∈ A⟫

/-- 小子集在某个统一阶段已经出现。 -/
theorem oc_filtration_bound_l (Z : M.Models ZF) {κ X F Y μ}
    (reg : M.IsRegularCardinal I κ) (fil : Oc_filtration_d I κ X F)
    (yx : M.MemberSubset Y X) (mk : M.mem μ κ) (size : M.CardinalLessOrEqual I Y μ) :
    ∃ i A, M.mem i κ ∧ M.PairMember I i A F ∧ M.MemberSubset Y A := by
  let ko := reg.isCardinal.1
  obtain ⟨δ,f,dk,dc,fb⟩ := ZF.small_enumeration_l I Z reg.isCardinal mk size
  let φ : BinarySchema 1 := {code := closedₛ (oc_filtration_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat x i : φ.denote ρ x i ↔ Oc_filtration_at_d I F x i := readₛ oc_filtration_at_sat_l I ..
  obtain ⟨g,gf,gr⟩ := zf_least_in_ordinal_l Z φ ρ ko (fun x xy => by
    obtain ⟨i,A,ia,xa⟩ := fil.2.2.2.2.2 x (yx x xy)
    exact ⟨i,(fil.2.1 i).mpr ⟨A,ia⟩,(sat x i).mpr ⟨A,ia,xa⟩⟩)
  obtain ⟨g',g'f,g'r⟩ := fn0_to_interp_l I Z gf
  obtain ⟨q,qf,qr⟩ := ZF.exists_compositionFunction Z I fb.1.1 g'f
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I qf.1 qf.2.1
  obtain ⟨j,jk,bound⟩ := (reg.range_bounded_of_domain_mem Z I dk qf rr).exists_bound
  obtain ⟨i,ik,ji⟩ := reg.isLimitOrdinal.2.2 j jk
  obtain ⟨A,ia⟩ := (fil.2.1 i).mp ik
  refine ⟨i,A,ik,ia,fun x xy => ?_⟩
  obtain ⟨l,ld,lx⟩ := fb.2 x xy
  obtain ⟨m,_,xm⟩ := g'f.2.2 x xy
  have mr := (rr m).mpr ⟨l,(qr l m).mpr ⟨ld,x,lx,xm⟩⟩
  have mi := (bound m mr).elim (fun e => e.symm ▸ ji) ((ko.mem ik).transitive j ji m)
  obtain ⟨B,mb,xb⟩ := (sat x m).mp (gr x m ((g'r x m).mp xm)).2.2
  exact fil.2.2.2.1 m i B A mi mb ia x xb

private set_predicate Oc_filtration_step_d / oc_filtration_step_m (Y F G i j) in M using I :=
  ⟪∃ A B A' B',
    Formula.satisfies_orderedPairMem_iff(i,A,F) ∧ Formula.satisfies_orderedPairMem_iff(i,B,G) ∧
    Formula.satisfies_orderedPairMem_iff(j,A',F) ∧ Formula.satisfies_orderedPairMem_iff(j,B',G) ∧
    B ⊆ A' ∧ ∀ x ∈ A, x ∈ Y → x ∈ B'⟫

/-- Shelah 引理 4.3：一条连续列限制到子集后，在一个 club 上与该子集的连续列一致。 -/
theorem oc_filtration_agree_l (Z : M.Models ZF) {ω κ X Y F G}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (yx : M.MemberSubset Y X) (ff : Oc_filtration_d I κ X F) (gg : Oc_filtration_d I κ Y G) :
    ∃ C, Oc_club_d κ C ∧ ∀ i A B, M.mem i C → M.PairMember I i A F → M.PairMember I i B G →
      ∀ x, M.mem x B ↔ M.mem x A ∧ M.mem x Y := by
  let kp := ZF.modelsKP Z
  let ko := reg.isCardinal.1
  let φ : BinarySchema 3 := {code := closedₛ (oc_filtration_step_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => Y,fun _ => Y⟩ : Env M 1).push F |>.push G
  have sat i j : φ.denote ρ i j ↔ Oc_filtration_step_d I Y F G i j :=
    readₛ oc_filtration_step_sat_l I ..
  obtain ⟨J,jf,jr⟩ := zf_least_in_ordinal_l Z φ ρ ko (by
    intro i ik
    obtain ⟨A,ia⟩ := (ff.2.1 i).mp ik
    obtain ⟨B,ib⟩ := (gg.2.1 i).mp ik
    obtain ⟨_,a,ak,aa⟩ := ff.2.2.1 i A ia
    obtain ⟨by',b,bk,bb⟩ := gg.2.2.1 i B ib
    obtain ⟨T,t⟩ := KP.intersection_exists_d kp A Y
    obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((t x).mp hx).1)
    obtain ⟨g,gi⟩ := aa
    obtain ⟨j,A',jk,ja,bA'⟩ := oc_filtration_bound_l I Z reg ff (fun x hx => yx x (by' x hx)) bk bb
    obtain ⟨k,B',kk,kb,tB'⟩ := oc_filtration_bound_l I Z reg gg (fun x hx => ((t x).mp hx).2) ak
      (ZF.exists_compositionInjection Z I fi gi)
    have step {l U V} (lk : M.mem l κ) (lu : M.PairMember I l U F) (lv : M.PairMember I l V G)
        (bu : M.MemberSubset B U) (tv : M.MemberSubset T V) :
        ∃ l, M.mem l κ ∧ φ.denote ρ i l :=
      ⟨l,lk,(sat i l).mpr ⟨A,B,U,V,ia,ib,lu,lv,bu,fun x xa xy => tv x ((t x).mpr ⟨xa,xy⟩)⟩⟩
    rcases ko.compare_eq_l Z.1 jk kk with rfl | jk' | kj
    · balance [step]
    · obtain ⟨U,ku⟩ := (ff.2.1 k).mp kk
      exact step kk ku kb (fun x xb => ff.2.2.2.1 j k A' U jk' ja ku x (bA' x xb)) tB'
    · obtain ⟨V,jv⟩ := (gg.2.1 j).mp jk
      exact step jk ja jv bA' (fun x xt => gg.2.2.2.1 k j B' V kj kb jv x (tB' x xt)))
  obtain ⟨C,club,view⟩ := oc_fn_club_l I Z hw wk reg jf
  refine ⟨C,club,fun i A B ic ia ib x => ?_⟩
  obtain ⟨ik,lim,closed⟩ := (view i).mp ic
  have cross {j U V} (ji : M.mem j i) (ju : M.PairMember I j U F) (jv : M.PairMember I j V G) :
      M.MemberSubset V A ∧ ∀ x, M.mem x U → M.mem x Y → M.mem x B := by
    obtain ⟨k,_,jk⟩ := jf.2.1 j (ko.transitive i ik j ji)
    obtain ⟨U',V',A',B',ju',jv',ka,kb,vA,uB⟩ := (sat j k).mp (jr j k jk).2.2
    have eu := ff.1.2 j U U' ju ju'
    have ev := gg.1.2 j V V' jv jv'
    subst U' V'
    have ki := closed j k ji jk
    exact ⟨fun x xv => ff.2.2.2.1 k i A' A ki ka ia x (vA x xv),
      fun x xu xy => gg.2.2.2.1 k i B' B ki kb ib x (uB x xu xy)⟩
  constructor
  · intro xb
    obtain ⟨j,ji,V,jv,xv⟩ := (gg.2.2.2.2.1 i B lim ib x).mp xb
    obtain ⟨U,ju⟩ := (ff.2.1 j).mp (ko.transitive i ik j ji)
    exact ⟨(cross ji ju jv).1 x xv,(gg.2.2.1 i B ib).1 x xb⟩
  · rintro ⟨xa,xy⟩
    obtain ⟨j,ji,U,ju,xu⟩ := (ff.2.2.2.2.1 i A lim ia x).mp xa
    obtain ⟨V,jv⟩ := (gg.2.1 j).mp (ko.transitive i ik j ji)
    exact (cross ji ju jv).2 x xu xy

end YesMetaZFC.SetTheory.Ideal
