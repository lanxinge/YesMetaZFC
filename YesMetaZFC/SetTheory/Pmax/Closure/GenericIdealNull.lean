import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare
import YesMetaZFC.SetTheory.Pmax.Closure.HistoryTerminalNull
import YesMetaZFC.SetTheory.Pmax.Closure.NameRunClub
import YesMetaZFC.SetTheory.Pmax.Closure.ClubMeasure
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.Model.SetTheory.Reflection.SourceTransfer

/-! # 实际泛型末理想中的零集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u v

section Image
variable {N : Structure.{u}} {E : Structure.{v}} (W : N.Models ZF) (Z : E.Models ZF)
variable (j : N.Domain → E.Domain) (ji : Function.Injective j)
  (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
local_alias "K" => ZF.modelsKP W
local_alias "L" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "I'" => kp_pair_l L

include ji jf in
/-- 原根随规范像进入实际扩张。分离和统一化由原行运输。 -/
theorem cl_root_row_image_l {ω c X R κ J B : N.Domain}
    (hw : N.IsOmega ω) (ow : E.IsOmega (j ω)) (row : Co_row_d W ω c X R κ J B) :
    Co_row_d Z (j ω) (j c) (j X) (j R) (j κ) (j J) (j B) := by
  have mem {a b : N.Domain} := image_member_l j ji jf (a := a) (b := b)
  have src := image_smem_l j ji jf K L row.model
  have sub {a b : N.Domain} := image_subset_iff_l j ji jf (a := a) (b := b)
  have lim : E.IsLimitOrdinal (j κ) := by
    let ρ : Env N 1 := ⟨fun _ => κ,fun _ => κ⟩
    exact (KP.limit0_sat_l L (image_env_l j ρ) .newest).mp
      ((delta0_image_l j ji jf (KP.limit0_delta_l .newest) ρ).mp
        ((KP.limit0_sat_l K ρ .newest).mpr row.limit))
  let X₀ := smdl_structure_l I (R := R) row.model.1.2.1
  let Y₀ := smdl_structure_l I' (R := j R) src.1.2.1
  let a : X₀.Domain := ⟨κ,row.kappa_mem⟩
  let b : X₀.Domain := ⟨J,row.ideal_mem⟩
  let a' : Y₀.Domain := ⟨j κ,mem.mpr row.kappa_mem⟩
  let b' : Y₀.Domain := ⟨j J,mem.mpr row.ideal_mem⟩
  obtain_dep ⟨f,_,onto,values,rel⟩ := image_smdl_iso_l j ji jf K L row.model.1
  have fa : f a = a' := Subtype.ext (values a)
  have fb : f b = b' := Subtype.ext (values b)
  let ρ : Env X₀ 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have kp := image_smdl_models_l j ji jf K L row.model.1 row.kp
  have ideal : Id_ideal_d a' b' := by
    have h := (id_ideal_sat_l (image_env_l f ρ) (.bound 0) (.bound 1)).mp
      ((formula_image_l f onto rel (id_ideal_m (.bound 0) (.bound 1)) ρ).mp
        ((id_ideal_sat_l ρ (.bound 0) (.bound 1)).mpr row.ideal))
    change Id_ideal_d (f a) (f b) at h
    rwa [fa,fb] at h
  have normal : Id_normal_d a' b' := by
    have h := (id_normal_sat_l kp.1 (image_env_l f ρ) (.bound 0) (.bound 1)).mp
      ((formula_image_l f onto rel (id_normal_m (.bound 0) (.bound 1)) ρ).mp
        ((id_normal_sat_l row.kp.1 ρ (.bound 0) (.bound 1)).mpr row.normal))
    change Id_normal_d (f a) (f b) at h
    rwa [fa,fb] at h
  refine_pack ⟨image_transitive_l j jf row.transitive,src,a'.property,b'.property,mem.mpr row.power_mem,kp,lim,?_,
    image_sc_theory_l j ji jf W Z hw ow row.model.1 row.theory,
    image_sc_uniform_l j ji jf W Z hw ow row.model row.transitive row.kappa_mem row.uniform,?_,ideal,normal⟩
  · intro x xκ
    obtain ⟨t,tκ,rfl⟩ := (jf κ x).mp xκ
    exact mem.mpr (row.bounded t tκ)
  · intro x
    refine ⟨fun xB => ?_,fun ⟨xX,xκ⟩ => ?_⟩
    · obtain ⟨t,tB,rfl⟩ := (jf B x).mp xB
      obtain ⟨tX,tκ⟩ := (row.power t).mp tB
      exact ⟨mem.mpr tX,sub.mpr tκ⟩
    · obtain ⟨t,tX,rfl⟩ := (jf X x).mp xX
      exact mem.mpr ((row.power t).mpr ⟨tX,sub.mp xκ⟩)

end Image

section Terminal
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 末临界像为 Ω 时，临界点列的极限闭点给出实际的固定点俱乐部。 -/
private theorem cl_terminal_critical_club_l {ω z c X R κ J B α T Q G H Ω u : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J B)
    (h : Co_trans_history_d Z ω z c κ J α T Q G H) (Ωα : M.mem Ω α)
    (zu : It_map_d G z Ω u) (ku : Rd_entry_d κ Ω u) :
    ∃ C, Oc_club_d Ω C ∧ ∀ i, M.mem i C → ∃ p, It_map_d G z i p ∧ Rd_entry_d κ i p := by
  obtain_dep ⟨F,inc,read,_,cont⟩ := co_history_geometry_l Z hw h.diagram h.linear zero h.first root h.rows h.steps h.limits
  have last := (read Ω Ω).mpr ⟨Ωα,u,zu,ku⟩
  have inside := h.diagram.order.ordinal.transitive Ω Ωα
  have below {i a} (iΩ : M.mem i Ω) (ia : Rd_entry_d i a F) : M.mem a Ω :=
    inc.2 i (inside i iΩ) Ω Ωα iΩ a Ω ia last
  obtain_dep ⟨U,cut⟩ := ZF.exists_restriction Z I F Ω
  have fn : Fn0_d Ω Ω U := by
    refine ⟨?_,?_,fun i _ a _ b _ ia ib => inc.1.1.2.1.2 i a b ((cut.2 i a).mp ia).2 ((cut.2 i b).mp ib).2⟩
    · intro t ht
      obtain_dep ⟨a,b,ab⟩ := cut.1 t ht
      obtain ⟨aΩ,abF⟩ := (cut.2 a b).mp ⟨t,ab,ht⟩
      exact ⟨a,aΩ,b,below aΩ abF,ab⟩
    · intro i iΩ
      obtain_dep ⟨a,ia⟩ := (inc.1.1.2.2 i).mp (inside i iΩ)
      exact ⟨a,below iΩ ia,(cut.2 i a).mpr ⟨iΩ,ia⟩⟩
  obtain_dep ⟨C,club,spec⟩ := oc_fn_club_l I Z hw wΩ reg fn
  refine ⟨C,club,fun i iC => ?_⟩
  obtain_dep ⟨iΩ,lim,closed⟩ := (spec i).mp iC
  have hit := co_critical_fixed_of_closed_l Z inc cont (inside i iΩ) lim (fun k b ki kbF => by
    have kΩ := reg.isLimitOrdinal.1.transitive i iΩ k ki
    exact closed k b ki ((cut.2 k b).mpr ⟨kΩ,kbF⟩))
  exact ((read i i).mp hit).2

/-- 末理想里的任意集合都有早期代表，并避开同一临界点俱乐部的一个尾段。 -/
theorem cl_terminal_ideal_null_l {ω z c X R κ J B α T Q G H Ω u d Y S J' : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J B)
    (h : Co_trans_history_d Z ω z c κ J α T Q G H) (Ωα : M.mem Ω α)
    (zu : It_map_d G z Ω u) (ku : Rd_entry_d κ Ω u) (ju : Rd_entry_d J J' u)
    (tip : Rd_entry_d Ω d Q) (tr : M.TransitiveSet Y) (sm : Smem_d I d Y S) :
    ∀ V, M.mem V J' → M.MemberSubset V Ω ∧ ∃ C, Oc_club_d Ω C ∧ ∀ i, M.mem i V → ¬ M.mem i C := by
  obtain_dep ⟨C,club,critical⟩ := cl_terminal_critical_club_l Z hw wΩ reg zero root h Ωα zu ku
  have lim := reg.isLimitOrdinal
  have inside := h.diagram.order.ordinal.transitive Ω Ωα
  have em := h.diagram.elementary _ _ _ _ _ _ _ _ _ zu h.first tip root.model.1 sm.1
  have jY := em.1.1.output_mem_of_pairMember ju
  have kY := em.1.1.output_mem_of_pairMember ku
  have ideal := il_native_ideal_image_l Z hw root.model.1 sm.1 em ku ju root.ideal
  intro V vJ
  have vY := tr J' jY V vJ
  have mem := smem_member_l I sm.1 sm.2
  have sub : M.MemberSubset V Ω := fun i iv =>
    (mem ⟨i,tr V vY i iv⟩ ⟨Ω,kY⟩).mp
      (ideal.1.1 ⟨V,vY⟩ ((mem ⟨V,vY⟩ ⟨J',jY⟩).mpr vJ) ⟨i,tr V vY i iv⟩ ((mem ⟨i,tr V vY i iv⟩ ⟨V,vY⟩).mpr iv))
  obtain_dep ⟨γ,γΩ,g,U,γg,UV⟩ := h.limits Ω d Y S Ωα lim tip sm.1 V vY
  obtain_dep ⟨b,X₀,R₀,γb,_,src⟩ := h.rows γ (inside γ γΩ)
  have gm := h.diagram.elementary _ _ _ _ _ _ _ _ _ γg γb tip src.1 sm.1
  have uX := gm.1.1.input_mem_of_pairMember UV
  obtain_dep ⟨D,tail,read⟩ := cl_name_tail_club_l K lim club γΩ
  refine ⟨sub,D,tail,fun β βV βD => ?_⟩
  obtain ⟨βC,γβ⟩ := (read β).mp βD
  have βΩ := club.1.1 β βC
  obtain_dep ⟨p,zp,kp⟩ := critical β βC
  obtain_dep ⟨c₁,X₁,R₁,βc,_,dst⟩ := h.rows β (inside β βΩ)
  obtain ⟨v,γv⟩ := h.leg_l Z (inside β βΩ) (.inr γβ)
  obtain ⟨w,βw⟩ := h.leg_l Z Ωα (.inr βΩ)
  have vm := h.diagram.elementary _ _ _ _ _ _ _ _ _ γv γb βc src.1 dst.1
  have wm := h.diagram.elementary _ _ _ _ _ _ _ _ _ βw βc tip dst.1 sm.1
  have pm := h.diagram.elementary _ _ _ _ _ _ _ _ _ zp h.first βc root.model.1 dst.1
  obtain_dep ⟨A,aX,ua⟩ := vm.1.1.2.2 U uX
  obtain_dep ⟨V₀,_,aV⟩ := wm.1.1.2.2 A aX
  have ev := gm.1.1.1.2 U V₀ V (h.diagram.comp _ _ _ _ _ _ γv βw γg _ _ _ ua aV) UV
  obtain_dep ⟨Jβ,jX,pJ⟩ := pm.1.1.2.2 J root.ideal_mem
  obtain_dep ⟨J₀,_,jw⟩ := wm.1.1.2.2 Jβ jX
  have ej := em.1.1.1.2 J J₀ J' (h.diagram.comp _ _ _ _ _ _ zp βw zu _ _ _ pJ jw) ju
  have av : Rd_entry_d A V w := ev ▸ aV
  have aJ := (Smap_d.member_l I Z hw dst sm wm av (ej ▸ jw)).mpr vJ
  exact cl_history_terminal_null_l Z hw zero root h Ωα lim βΩ zp kp pJ βw av aJ βV

end Terminal

/-- 末理想成员有实际俱乐部见证。若集合及其俱乐部见证都进入同一末行，则集合属于该末理想。 -/
theorem Co_generic_root_d.ideal_club_l {N : Structure.{u}} {E : Structure.{v}}
    (W : N.Models ZF) (Z : E.Models ZF) (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω Ω z p : N.Domain} (wf : WellFounded N.mem) (hw : N.IsOmega ω) (ow : E.IsOmega (j ω))
    (wΩ : N.mem ω Ω) (zero : ∀ a, ¬ N.mem a z)
    (reg : E.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) (j Ω))
    {G : N.Domain → Prop} {A T Q F H u Y : E.Domain} (P : Co_pmax_condition_d W ω Ω z p)
    (root : Co_generic_root_d W Z j G A P T Q F H u Y) :
    ∃ J, Rd_entry_d (j P.J.val) J u ∧
      (∀ V, E.mem V J → E.MemberSubset V (j Ω) ∧ ∃ C, Oc_club_d (j Ω) C ∧ ∀ i, E.mem i V → ¬ E.mem i C) ∧
      ∀ V C, E.mem V Y → E.mem C Y → E.MemberSubset V (j Ω) → Oc_club_d (j Ω) C →
        (∀ i, E.mem i V → ¬ E.mem i C) → E.mem V J := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have empty a (az : E.mem a (j z)) : False := by
    obtain_dep ⟨x,xz,_⟩ := (jf z a).mp az
    exact zero x xz
  have wΩ' := (image_member_l j ji jf).mpr wΩ
  obtain ⟨_,row₀⟩ := P.row_l W wf hw
  have row := cl_root_row_image_l W Z j ji jf hw ow row₀
  obtain_dep ⟨_,_,_,_,d,S,_,last,h,tip,tr,sm,_,zu,_,ku,_,_,_⟩ := root.terminal
  have em := h.diagram.elementary _ _ _ _ _ _ _ _ _ zu h.first tip row.model.1 sm.1
  obtain_dep ⟨κ,J,_,κu,ju,_,endRow⟩ := row.image_l Z ow tr sm em
  have eq := em.1.1.1.2 (j P.k.val) κ (j Ω) κu ku
  subst κ
  refine ⟨J,ju,cl_terminal_ideal_null_l Z ow wΩ' reg empty row h last.predecessor_mem zu ku ju tip tr sm,?_⟩
  intro V C vY cY sub club disjoint
  let D := smdl_structure_l I (R := S) sm.1.2.1
  let k : D.Domain := ⟨j Ω,endRow.kappa_mem⟩
  let J₀ : D.Domain := ⟨J,endRow.ideal_mem⟩
  let C₀ : D.Domain := ⟨C,cY⟩
  let V₀ : D.Domain := ⟨V,vY⟩
  have mem := smem_member_l I sm.1 sm.2
  have cn := (oc_club_transfer_l (fun a : D.Domain => a.val) (fun _ _ h => Subtype.ext h)
    (smem_full_l I sm tr) k C₀).mp club
  have lim : D.IsLimitOrdinal k := by
    let ρ : Env D 1 := ⟨fun _ => k,fun _ => k⟩
    exact (KP.limit0_sat_l endRow.kp ρ .newest).mp
      ((smem_delta_image_l I sm tr (KP.limit0_delta_l .newest) ρ).mpr
        ((KP.limit0_sat_l K (image_env_l (M := D) (N := E) Subtype.val ρ) .newest).mpr endRow.limit))
  have bounded : Id_bounded_d k J₀ := fun i ik => (mem i J₀).mpr (endRow.bounded i.val ((mem i k).mp ik))
  obtain_dep ⟨B,comp⟩ := KP.difference_exists_d endRow.kp C₀ k
  have bJ := cl_club_complement_ideal_l endRow.kp lim endRow.ideal.1 bounded endRow.normal cn comp
  have vB : D.MemberSubset V₀ B := fun i iv => (comp i).mpr
    ⟨(mem i k).mpr (sub _ ((mem i V₀).mp iv)),fun ic => disjoint _ ((mem i V₀).mp iv) ((mem i C₀).mp ic)⟩
  exact (mem V₀ J₀).mp (endRow.ideal.1.2.2.1 B V₀ bJ vB)

end YesMetaZFC.SetTheory.Pmax
