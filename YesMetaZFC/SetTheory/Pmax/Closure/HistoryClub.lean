import YesMetaZFC.SetTheory.Pmax.Closure.CriticalAlignment
import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalInside

/-! # 原历史的共同 club 与规范序型 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 初段像等于原末腿的序数像时，规范序型恰为原阶段的序数高度。
    实际坍塌图由原末腿反向限制而成。 -/
private theorem cl_aligned_slice_type_l {ω i β p d Y S b W V f : M.Domain}
    (hw : M.IsOmega ω) (trY : M.TransitiveSet Y) (trW : M.TransitiveSet W)
    (row : Smem_d I d Y S) (last : Smem_d I b W V) (map : Smap_d I ω d b Y W f)
    (oβ : M.IsOrdinal β) (βW : ∀ y, M.mem y β ↔ M.mem y W ∧ M.IsOrdinal y)
    (align : ∀ y, M.mem y β →
      ((∃ x, M.mem x i ∧ Rd_entry_d x y p) ↔ ∃ x, Rd_entry_d x y f)) :
    ∃ θ, (∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧ Cl_otp_d i β p θ := by
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest,delta0 := deltaₛ KP.ord0_delta_l _}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => Y⟩
  obtain ⟨θ,cut⟩ := KP.separation_exists_d K φ ρ Y
  have height x : M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x :=
    (cut x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l K ..)
  have trans : M.TransitiveSet θ := fun x xθ y yx =>
    (height y).mpr ⟨trY x ((height x).mp xθ).1 y yx,((height x).mp xθ).2.mem yx⟩
  obtain_dep ⟨A,R,γ,g,slice⟩ := cl_slice_exists_l K (ZF.separates_l Z) (i := i) (p := p) oβ
  have ord {x y} (xy : Rd_entry_d x y f) : M.IsOrdinal x ↔ M.IsOrdinal y := by
    have q := smap_delta_l I Z hw trY trW row last map (n := 1) (KP.ord0_m (.bound 0))
      (by simp -implicitDefEqProofs) (KP.ord0_delta_l ..)
      ⟨fun _ => x,fun _ => x⟩ ⟨fun _ => y,fun _ => y⟩ (fun _ => xy)
    exact (KP.ord0_sat_l K ..).symm.trans (q.trans (KP.ord0_sat_l K ..))
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let η : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat y x : ψ.toBinarySchema.denote η y x ↔ Rd_entry_d x y f := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨r,rf,read⟩ := co_bounded_graph_l K ψ η (A := A) (B := θ) (fun y yA => by
    obtain ⟨yβ,v⟩ := slice.carrier_l.mp yA
    obtain_dep ⟨x,xy⟩ := (align y yβ).mp v
    exact ⟨x,(height x).mpr ⟨map.1.1.input_mem_of_pairMember xy,(ord xy).mpr ((βW y).mp yβ).2⟩,(sat y x).mpr xy⟩)
    (fun y _ x t xy ty => map.1.2 x t y ((sat y x).mp xy) ((sat y t).mp ty))
  have rev {x y} (yx : Rd_entry_d y x r) : Rd_entry_d x y f := (sat y x).mp ((read y x).mp yx).2
  have iso : Wc_iso_d A R θ r := by
    refine ⟨trans,rf,?_,?_,?_⟩
    · intro x xθ
      obtain_dep ⟨y,yW,xy⟩ := map.1.1.2.2 x ((height x).mp xθ).1
      have yβ := (βW y).mpr ⟨yW,(ord xy).mp ((height x).mp xθ).2⟩
      have yA := slice.carrier_l.mpr ⟨yβ,(align y yβ).mpr ⟨x,xy⟩⟩
      exact ⟨y,yA,(read y x).mpr ⟨yA,(sat y x).mpr xy⟩⟩
    · intro y _ v _ x _ yx vx
      exact map.1.1.1.2 x y v (rev yx) (rev vx)
    · intro y yA v vA x _ u _ yx vu
      exact (cl_mem_graph_l K slice.2.2.1).trans ((and_iff_right yA).trans
        ((and_iff_right vA).trans (Smap_d.member_l I Z hw row last map (rev yx) (rev vu)).symm))
  exact_pack ⟨θ,height,A,R,r,slice.1,slice.2.1,slice.2.2.1,iso⟩

/-- 原迭代与满射的共同 club 上，同时得到临界索引固定及规范序型的精确值。 -/
theorem cl_history_common_club_inside_l
    {ω z c X R κ J P α T Q G H l b W V j e E L β p : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (a : Co_trans_history_d Z ω z c κ J α T Q G H) (hα : M.SuccessorOf α l)
    (lim : M.IsLimitOrdinal l) (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κl : Rd_entry_d κ l j) (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (wE : M.mem W E) (jE : M.mem j E) (ωE : M.mem ω E) (lE : M.mem l E) (pE : M.mem p E)
    (zE : M.mem z E) (κE : M.mem κ E) (gE : M.mem G E)
    (own : ∀ i d Y S f, Rd_entry_d i d Q → M.TransitiveSet Y → Smem_d I d Y S →
      It_map_d G i l f → M.mem Y E ∧ M.mem f E)
    (count : ∀ i d Y S, M.mem i l → Rd_entry_d i d Q → Smdl_d I d Y S →
      ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ω)
    (βW : ∀ y, M.mem y β ↔ M.mem y W ∧ M.IsOrdinal y) (pf : Fn0_d l β p)
    (onto : ∀ y, M.mem y β → ∃ i, Rd_entry_d i y p) :
    let N := smdl_structure_l I (R := L) srcE.1.2.1
    Sep_schema_d N →
    (∀ A, ∃ ν f, N.IsOrdinal ν ∧ N.IsSetBijectionFromTo (kp_pair_l kE) f ν A) →
    N.IsOmega ⟨ω,ωE⟩ → N.mem ⟨ω,ωE⟩ ⟨l,lE⟩ →
    N.IsHartogsNumber (kp_pair_l kE) ⟨l,lE⟩ ⟨ω,ωE⟩ →
    ∃ C, M.mem C E ∧ Oc_club_d l C ∧ ∀ i, M.mem i C →
      (∃ f, It_map_d G z i f ∧ Rd_entry_d κ i f) ∧
      (∀ y, M.mem y β →
        ((∃ x, M.mem x i ∧ Rd_entry_d x y p) ↔ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f)) ∧
      ∀ d Y S, Rd_entry_d i d Q → M.TransitiveSet Y → Smem_d I d Y S →
        ∃ θ, (∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧ Cl_otp_d i β p θ := by
  dsimp only
  intro sep choice hw' wκ height
  obtain_dep ⟨D,df,read,_,fix⟩ := cl_history_critical_inside_l Z hw zero root a hα zj κl trE srcE kE zE κE gE lE
  obtain_dep ⟨C,cE,club,agree⟩ := cl_history_filtration_club_inside_l Z hw zero root a hα lim lb trW last zj κl
    trE srcE kE wE jE ωE lE pE own count βW pf onto sep choice hw' wκ height D df
  have oβ : M.IsOrdinal β := KP.ordinal_of_transitive_l K
    (fun y yβ x xy => (βW x).mpr ⟨trW y ((βW y).mp yβ).1 x xy,((βW y).mp yβ).2.mem xy⟩)
    (fun y yβ => ((βW y).mp yβ).2)
  refine ⟨C,cE,club,fun i hi => ?_⟩
  have il := club.1.1 i hi
  obtain_dep ⟨li,closed,align⟩ := agree i hi
  refine ⟨((read i i).mp (fix i il li closed)).2,align,fun d Y S id trY row => ?_⟩
  obtain_dep ⟨f,it⟩ := a.leg_l Z hα.predecessor_mem (.inr il)
  refine cl_aligned_slice_type_l Z hw trY trW row last
    (a.diagram.elementary i l f d Y S b W V it id lb row.1 last.1) oβ βW (fun y yβ => ?_)
  exact (align y yβ).trans ⟨fun ⟨g,x,ig,xy⟩ => ⟨x,a.diagram.map_unique_l Z ig it ▸ xy⟩,
    fun ⟨x,xy⟩ => ⟨f,x,it,xy⟩⟩

end YesMetaZFC.SetTheory.Pmax
