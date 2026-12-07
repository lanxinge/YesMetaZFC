import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpCollapse
import YesMetaZFC.SetTheory.Pmax.Closure.LimitHereditary
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # 第一不可数指标及其后一不可分辨元 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Ideal Stationary
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 较短的极限初段有统一计数界。连续性把第一个不可数指标送到它自身，
    而同一坍塌中下一点以下的序数由 Ω+ω 长的项初段编号。 -/
theorem cl_real_next_l {ω Ω x B S κ : M.Domain} (hw : M.IsOmega ω) (acc : Acc M.mem ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x)
    (tc : Tc_d B S) (meas : Measurable_d I κ) :
    ∃ Δ K j θ γ π ℓ η X,
      Cr_long_d CM ω B (fun a => M.mem a Δ) ∧ Cr_sharp_at_d Z ω B κ Δ K j ∧
      M.IsSetBijectionFromTo I j κ K ∧ M.IsNormalOrdinalSequence I j κ ∧ Oc_club_d κ K ∧
      Rd_entry_d Ω Ω j ∧ M.SuccessorOf θ Ω ∧ Rd_entry_d θ γ j ∧ M.mem Ω γ ∧
      M.IsSetBijectionFromTo I π Ω γ ∧
      M.IsOrdinalAddition I ℓ Ω ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem θ ℓ ∧ M.mem γ η ∧ Rd_entry_d ℓ η j ∧
      Cl_real_short_d CM ω B S ℓ η Δ j ∧ M.CardinalLessOrEqual I ℓ Ω ∧
      Cl_real_windows_d CM ω B κ κ Δ j X ∧
      (∀ i a, M.mem i Ω → Rd_entry_d i a j → M.mem a Ω) ∧
      (∀ a, M.mem a K → (M.mem a Ω ↔ ∃ i, M.mem i Ω ∧ Rd_entry_d i a j)) ∧
      (∃ C, Oc_club_d Ω C ∧ ∀ a, M.mem a C ↔ M.mem a K ∧ M.mem a Ω) ∧
      ∀ a, M.mem a K → ∃ Y, Ja_value_d S a Y ∧ (∀ y, M.mem y a ↔ M.mem y Y ∧ M.IsOrdinal y) ∧
        ∃ ny : Nonempty {y // M.mem y Y}, (rt_model_l Y ny).Models ZFC := by
  let kp := ZF.modelsKP Z
  let reg := meas.regular_l I Z
  let ok := reg.isCardinal.1
  obtain_dep ⟨w,_,hw₀,wκ,_⟩ := meas.2
  have wEq := Z.1.eq_of_same_members w ω (fun a => ⟨hw₀.2 ω hw.1 a,hw.2 w hw₀.1 a⟩)
  have ωκ : M.mem ω κ := wEq ▸ wκ
  obtain_dep ⟨id,hid⟩ := ZF.exists_identityBijection Z I ω
  have infω : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,⟨id,hid.1⟩⟩
  have regΩ := ZFC.hartogs_regular_l I CM hw infω hΩ
  have ωΩ := cl_omega_below_hartogs_l kp hw hΩ
  have Ωκ : M.mem Ω κ := by
    rcases hΩ.1.trichotomy Z.1 ok (KP.difference_exists_d kp) (KP.intersection_exists_d kp Ω κ) with eq | lt | gt
    · have e := Z.1.eq_of_same_members Ω κ eq
      obtain_dep ⟨A,pA⟩ := ZF.exists_powerSet Z ω
      have strong := meas.strong_limit_l I CM
      obtain_dep ⟨b,bκ,i,ib⟩ := ZF.ordinal_small_bound_l I Z ok (strong.2 ω ωκ A pA)
      obtain_dep ⟨f,fb⟩ := (hΩ.2 b (ok.mem bκ)).mp (e.symm ▸ bκ)
      have cant := ZF.cardinalLess_powerSet Z I pA
      exact (cant.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I cant.1 (ZF.exists_compositionInjection Z I ib fb))).elim
    · exact lt
    · exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal ωκ ((hΩ.2 κ ok).mp gt)).elim
  obtain_dep ⟨Δ,_,K,j,X,_,long,sharp,_,_,jb,normal,club,budget,short,windows,_,_,_,_,_,_,_,_,levels⟩ :=
    cl_real_collapse_l CM hw acc real single tc meas reg ωκ (fun _ h => h)
  have jf := jb.1.1
  have inc := normal.1
  have lower i a (ia : Rd_entry_d i a j) : ¬ M.mem a i :=
    nm_no_drop_l I Z ok jf (fun i b x y ib ix by₀ =>
      inc.2 i (jf.input_mem_of_pairMember ix) b (jf.input_mem_of_pairMember by₀) ib x y ix by₀) i a ia
  have small i a (iΩ : M.mem i Ω) (ia : Rd_entry_d i a j) : M.mem a Ω := by
    obtain_dep ⟨b,_,bl,ib,bΩ,_⟩ := ZF.oa_omega_bound_l Z I hw regΩ.isLimitOrdinal regΩ ωΩ iΩ
    have bκ := ok.transitive Ω Ωκ b bΩ
    obtain_dep ⟨c,cK,bc⟩ := jf.2.2 b bκ
    have oc := ok.mem (club.1.1 c cK)
    have cΩ := (hΩ.2 c oc).mpr (budget b c ω bl bc infω ((hΩ.2 b bl.1).mp bΩ))
    exact hΩ.1.transitive c cΩ a (inc.2 i (jf.input_mem_of_pairMember ia) b bκ ib a c ia bc)
  obtain_dep ⟨a,aK,Ωa⟩ := jf.2.2 Ω Ωκ
  obtain_dep ⟨r,A,hr,hA,un⟩ := normal.2.2 Ω Ωκ a ⟨regΩ.isLimitOrdinal,Ωa⟩
  have aΩ : M.MemberSubset a Ω := by
    intro y ya
    obtain_dep ⟨b,bA,yb⟩ := (un y).mp ya
    obtain_dep ⟨i,ib⟩ := (hA b).mp bA
    obtain ⟨iΩ,ij⟩ := (hr.2 i b).mp ib
    exact hΩ.1.transitive b (small i b iΩ ij) y yb
  have fix : a = Ω := by
    rcases (ok.mem (club.1.1 a aK)).trichotomy Z.1 hΩ.1 (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp a Ω) with eq | lt | gt
    · exact Z.1.eq_of_same_members a Ω eq
    · exact (lower Ω a Ωa lt).elim
    · exact (KP.mem_irrefl_d kp Ω (aΩ Ω gt)).elim
  have ΩΩ : Rd_entry_d Ω Ω j := fix ▸ Ωa
  obtain_dep ⟨θ,ot,succ⟩ := KP.ordinal_successor_l kp hΩ.1
  obtain_dep ⟨ℓ,sum,ll,Ωℓ,ℓκ,_⟩ := ZF.oa_omega_bound_l Z I hw reg.isLimitOrdinal reg ωκ Ωκ
  obtain_dep ⟨d,dℓ,Ωd⟩ := ll.2.2 Ω Ωℓ
  have θℓ := ordinal_down_l kp ot ll.1 (b := d) (fun a ha => ((succ a).mp ha).elim
    ((ll.1.mem dℓ).transitive Ω Ωd a) (fun e => (Z.1.eq_of_same_members a Ω e).symm ▸ Ωd)) dℓ
  have θκ := ok.transitive ℓ ℓκ θ θℓ
  obtain_dep ⟨γ,_,θγ⟩ := jf.2.2 θ θκ
  obtain_dep ⟨η,ηK,ℓη⟩ := jf.2.2 ℓ ℓκ
  have Ωγ := inc.2 Ω Ωκ θ θκ succ.predecessor_mem Ω γ ΩΩ θγ
  have γη := inc.2 θ θκ ℓ ℓκ θℓ γ η θγ ℓη
  have idΩ : M.CardinalLessOrEqual I Ω Ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have infΩ : M.IsInfiniteCardinal I ω Ω := ⟨regΩ.isCardinal,
    ZF.exists_inclusionInjection Z I (hΩ.1.transitive ω ωΩ)⟩
  have ℓΩ := ZF.oa_omega_size_l Z I hw infΩ idΩ sum
  have short₀ := short ℓ η ll (ll.1.transitive ω (ll.1.transitive Ω Ωℓ ω ωΩ)) ℓη
  have big := budget ℓ η Ω ll ℓη infΩ ℓΩ
  obtain_dep ⟨f,ff⟩ := big
  obtain_dep ⟨g,gg⟩ := ZF.exists_inclusionInjection Z I ((ok.mem (club.1.1 η ηK)).transitive γ γη)
  have sz : M.CardinalLessOrEqual I γ Ω := ZF.exists_compositionInjection Z I gg ff
  obtain ⟨π,bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z I (ZF.exists_inclusionInjection Z I
    ((inc.1.2 θ θκ γ θγ).transitive Ω Ωγ)) sz
  refine_pack ⟨Δ,K,j,θ,γ,π,ℓ,η,X,long,sharp,jb,normal,club,ΩΩ,succ,θγ,Ωγ,bij,sum,ll,θℓ,γη,ℓη,short₀,ℓΩ,windows,small,?_,?_,levels⟩
  · intro a aK
    refine ⟨?_,fun ⟨i,iΩ,ia⟩ => small i a iΩ ia⟩
    intro aΩ
    obtain_dep ⟨i,iκ,ia⟩ := jb.2 a aK
    rcases ok.wellOrder.linear.compare i iκ Ω Ωκ with eq | lt | gt
    · exact (KP.mem_irrefl_d kp Ω ((jf.1.2 Ω a Ω ((Z.1.eq_of_same_members i Ω eq) ▸ ia) ΩΩ) ▸ aΩ)).elim
    · exact ⟨i,lt,ia⟩
    · exact (KP.mem_irrefl_d kp Ω (hΩ.1.transitive a aΩ Ω (inc.2 Ω Ωκ i iκ gt Ω a ΩΩ ia))).elim
  · obtain_dep ⟨C,c⟩ := KP.intersection_exists_d kp K Ω
    refine ⟨C,⟨⟨fun x hx => ((c x).mp hx).2,?_⟩,?_⟩,c⟩
    · intro x xΩ h
      have acc : Oc_acc_d K x := ⟨h.1.imp (fun t ht => ⟨ht.1,((c t).mp ht.2).1⟩),
        fun t ht => (h.2 t ht).imp fun y hy => ⟨hy.1,hy.2.1,((c y).mp hy.2.2).1⟩⟩
      exact (c x).mpr ⟨club.1.2 x (ok.transitive Ω Ωκ x xΩ) acc,xΩ⟩
    · intro y hy
      obtain_dep ⟨b,bA,yb⟩ := (un y).mp (fix.symm ▸ hy)
      obtain_dep ⟨i,ib⟩ := (hA b).mp bA
      obtain ⟨iΩ,ij⟩ := (hr.2 i b).mp ib
      exact ⟨b,(c b).mpr ⟨jf.output_mem_of_pairMember ij,small i b iΩ ij⟩,yb⟩

end YesMetaZFC.SetTheory.Pmax
