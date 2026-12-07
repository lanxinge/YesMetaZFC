import YesMetaZFC.SetTheory.Pmax.Closure.FiltrationClub
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive
import YesMetaZFC.SetTheory.Pmax.Condition.OrderRangeRecursion
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 原迭代历史的末端序数像滤过 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

/-- 在包含原末行和根末腿的同一 KP 模型内收集全部早期末端序数像。
    滤过的单调、连续和满覆盖来自原合成图及原极限腿。 -/
theorem cl_history_filtration_inside_l
    {ω z c X R κ J P α T Q G H l b W V j Θ e E L : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (a : Co_trans_history_d Z ω z c κ J α T Q G H) (hα : M.SuccessorOf α l)
    (lim : M.IsLimitOrdinal l) (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j) (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (K : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP) (wE : M.mem W E) (jE : M.mem j E) :
    ∃ θ U F, M.mem θ E ∧ M.mem U E ∧ M.mem F E ∧ M.IsOrdinal θ ∧
      (∀ y, M.mem y θ ↔ M.mem y W ∧ M.IsOrdinal y) ∧ Fn0_d l U F ∧
      (∀ i A, Rd_entry_d i A F ↔ M.mem i l ∧
        ∀ y, M.mem y A ↔ M.mem y θ ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f) ∧
      (∀ i k A B, M.mem i k → Rd_entry_d i A F → Rd_entry_d k B F → M.MemberSubset A B) ∧
      (∀ i A, M.IsLimitOrdinal i → Rd_entry_d i A F →
        ∀ y, M.mem y A ↔ ∃ k B, M.mem k i ∧ Rd_entry_d k B F ∧ M.mem y B) ∧
      ∀ y, M.mem y θ ↔ ∃ i A, Rd_entry_d i A F ∧ M.mem y A := by
  obtain_dep ⟨αE,S,sE,range⟩ := co_strength_range_history_l Z hw a.diagram hα a.linear zero a.first root
    a.rows a.steps a.limits lb trW last zj κΘ trE srcE K wE jE
  have lE := trE α αE l hα.predecessor_mem
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest,delta0 := deltaₛ KP.ord0_delta_l _}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => W⟩
  obtain_dep ⟨θ,tE,cut⟩ := il_delta_separate_l Z srcE trE K φ ρ (fun i => Fin.elim0 i) wE
  have height y : M.mem y θ ↔ M.mem y W ∧ M.IsOrdinal y :=
    (cut y).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l K₀ ..)
  have ot : M.IsOrdinal θ := KP.ordinal_of_transitive_l K₀
    (fun y yt x xy => (height x).mpr ⟨trW y ((height y).mp yt).1 x xy,((height y).mp yt).2.mem xy⟩)
    (fun y yt => ((height y).mp yt).2)
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let l₀ : N.Domain := ⟨l,lE⟩
  let θ₀ : N.Domain := ⟨θ,tE⟩
  let S₀ : N.Domain := ⟨S,sE⟩
  let incl : N.Domain → M.Domain := Subtype.val
  have full := smem_full_l I srcE trE
  have entry := image_entry_iff_l incl (fun _ _ h => Subtype.ext h) full (KP.exists_pair K) Z.1
  have mem (x y : N.Domain) := smem_member_l I srcE.1 srcE.2 x y
  obtain_dep ⟨U,F,fn,rows⟩ := cl_filtration_restrict_l K l₀ θ₀ S₀
  let η : Env N 3 := ⟨fun i => [l₀,U,F].get i,fun _ => l₀⟩
  have fn₀ : Fn0_d l U.val F.val :=
    (fn0_sat_l Z.1 (image_env_l incl η) (.bound 0) (.bound 1) (.bound 2)).mp
      ((smem_delta_image_l I srcE trE (fn0_delta_l ..) η).mp ((fn0_sat_l K.1 η ..).mpr fn))
  have read i A : Rd_entry_d i A F.val ↔ M.mem i l ∧
      ∀ y, M.mem y A ↔ M.mem y θ ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
    have transfer (A : M.Domain) (it : M.mem i l) (aE : M.mem A E) :
        Rd_entry_d i A F.val ↔
          ∀ y, M.mem y A ↔ M.mem y θ ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
      let i₀ : N.Domain := ⟨i,trE l lE i it⟩
      let A₀ : N.Domain := ⟨A,aE⟩
      have iα := (hα i).mpr (.inl it)
      refine (entry i₀ A₀ F).symm.trans ((rows i₀ A₀).trans ?_)
      refine (and_iff_right ((mem i₀ l₀).mpr it)).trans ⟨fun h y => ⟨?_,?_⟩,fun h y => ?_⟩
      · intro yA
        let y₀ : N.Domain := ⟨y,trE A aE y yA⟩
        obtain_dep ⟨yt,iy⟩ := (h y₀).mp ((mem y₀ A₀).mpr yA)
        exact ⟨(mem y₀ θ₀).mp yt,((range i y).mp ((entry i₀ y₀ S₀).mp iy)).2⟩
      · rintro ⟨yt,iy⟩
        let y₀ : N.Domain := ⟨y,trE θ tE y yt⟩
        exact (mem y₀ A₀).mp ((h y₀).mpr ⟨(mem y₀ θ₀).mpr yt,(entry i₀ y₀ S₀).mpr ((range i y).mpr ⟨iα,iy⟩)⟩)
      · have iy := (entry i₀ y S₀).trans ((range i y.val).trans (and_iff_right iα))
        exact (mem y A₀).trans ((h y.val).trans (and_congr (mem y θ₀).symm iy.symm))
    refine ⟨fun h => ⟨(fn₀.bound_l h).1,(transfer A (fn₀.bound_l h).1 (rd_entry_transitive_l trE F.property h).2).mp h⟩,?_⟩
    rintro ⟨il,h⟩
    obtain_dep ⟨B,bU,ib⟩ := fn₀.2.1 i il
    have eq := Z.1.eq_of_same_members B A fun y =>
      (((transfer B il (trE U.val U.property B bU)).mp ib) y).trans (h y).symm
    exact eq ▸ ib
  have stage {i} (il : M.mem i l) : M.mem i α := (hα i).mpr (.inl il)
  have pull {i f A y} (iA : Rd_entry_d i A F.val) (iF : It_map_d G i l f) :
      M.mem y A ↔ M.mem y θ ∧ ∃ x, Rd_entry_d x y f := by
    exact (((read i A).mp iA).2 y).trans (and_congr_right fun _ =>
      ⟨fun ⟨g,x,ig,xy⟩ => ⟨x,a.diagram.map_unique_l Z ig iF ▸ xy⟩,fun ⟨x,xy⟩ => ⟨f,x,iF,xy⟩⟩)
  refine_pack ⟨θ,U.val,F.val,tE,U.property,F.property,ot,height,fn₀,read,?_,?_,?_⟩
  · intro i k A B ik iA kB y yA
    have kα := stage (fn₀.bound_l kB).1
    have iα := a.diagram.order.ordinal.transitive k kα i ik
    obtain_dep ⟨_,xF,x,ifx,xy⟩ := ((read i A).mp iA).2 y |>.mp yA
    obtain_dep ⟨g,kg⟩ := a.leg_l Z hα.predecessor_mem (.inr (fn₀.bound_l kB).1)
    obtain_dep ⟨f,ifk⟩ := a.leg_l Z kα (.inr ik)
    obtain_dep ⟨d,D,U,id,_,src⟩ := a.rows i iα
    obtain_dep ⟨m,Y,S,km,_,mid⟩ := a.rows k kα
    have toK := a.diagram.elementary i k f d D U m Y S ifk id km src.1 mid.1
    have toL := a.diagram.elementary k l g m Y S b W V kg km lb mid.1 last.1
    have old := a.diagram.elementary i l xF d D U b W V ifx id lb src.1 last.1
    obtain_dep ⟨u,uY,xu⟩ := toK.1.1.2.2 x (old.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨v,_,uv⟩ := toL.1.1.2.2 u uY
    have xv := a.diagram.comp i k l f g xF ifk kg ifx x u v xu uv
    exact (pull kB kg).mpr ⟨(((read i A).mp iA).2 y |>.mp yA).1,u,old.1.1.1.2 x v y xv xy ▸ uv⟩
  · intro i A li iA y
    have il := (fn₀.bound_l iA).1
    have iα := stage il
    obtain_dep ⟨d,Y,S,id,_,row⟩ := a.rows i iα
    obtain_dep ⟨f,it⟩ := a.leg_l Z hα.predecessor_mem (.inr il)
    have atLimit := co_strength_limit_image_l Z a.diagram a.linear a.limits iα li id row.1 lb last.1 it y
    refine (pull iA it).trans ((and_congr_right fun _ => atLimit).trans ⟨?_,?_⟩)
    · rintro ⟨yt,k,ki,g,x,kg,xy⟩
      obtain_dep ⟨B,_,kB⟩ := fn₀.2.1 k (lim.1.transitive i il k ki)
      exact ⟨k,B,ki,kB,(pull kB kg).mpr ⟨yt,x,xy⟩⟩
    · rintro ⟨k,B,ki,kB,yB⟩
      obtain_dep ⟨yt,g,x,kg,xy⟩ := (((read k B).mp kB).2 y).mp yB
      exact_pack ⟨yt,k,ki,g,x,kg,xy⟩
  · intro y
    refine ⟨fun yt => ?_,fun ⟨i,A,ia,ya⟩ => ((((read i A).mp ia).2 y).mp ya).1⟩
    obtain_dep ⟨i,il,f,x,it,xy⟩ := a.limits l b W V hα.predecessor_mem lim lb last.1 y ((height y).mp yt).1
    obtain_dep ⟨A,_,ia⟩ := fn₀.2.1 i il
    exact ⟨i,A,ia,(pull ia it).mpr ⟨yt,x,xy⟩⟩

/-- 原行的内部计数图传给每个末端序数像，得到可直接用于共同 club 的源内滤过。 -/
theorem cl_history_filtration_counted_inside_l
    {ω z c X R κ J P α T Q G H l b W V j Θ e E L : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (a : Co_trans_history_d Z ω z c κ J α T Q G H) (hα : M.SuccessorOf α l)
    (lim : M.IsLimitOrdinal l) (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j) (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (K : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (wE : M.mem W E) (jE : M.mem j E) (ωE : M.mem ω E) (lE : M.mem l E)
    (own : ∀ i d Y S f, Rd_entry_d i d Q → M.TransitiveSet Y → Smem_d I d Y S →
      It_map_d G i l f → M.mem Y E ∧ M.mem f E)
    (count : ∀ i d Y S, M.mem i l → Rd_entry_d i d Q → Smdl_d I d Y S →
      ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ω) :
    let N := smdl_structure_l I (R := L) srcE.1.2.1
    ∃ θ U F : N.Domain, Cl_filtration_d K ⟨ω,ωE⟩ ⟨l,lE⟩ θ U F ∧
      (∀ y, M.mem y θ.val ↔ M.mem y W ∧ M.IsOrdinal y) ∧
      ∀ i A, Rd_entry_d i A F.val ↔ M.mem i l ∧
        ∀ y, M.mem y A ↔ M.mem y θ.val ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
  obtain_dep ⟨θ,U,F,tE,uE,fE,_,height,fn,read,inc,cont,cover⟩ :=
    cl_history_filtration_inside_l Z hw zero root a hα lim lb trW last zj κΘ trE srcE K wE jE
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let l₀ : N.Domain := ⟨l,lE⟩
  let θ₀ : N.Domain := ⟨θ,tE⟩
  let U₀ : N.Domain := ⟨U,uE⟩
  let F₀ : N.Domain := ⟨F,fE⟩
  let incl : N.Domain → M.Domain := Subtype.val
  have entry := image_entry_iff_l incl (fun _ _ h => Subtype.ext h) (smem_full_l I srcE trE) (KP.exists_pair K) Z.1
  have mem (x y : N.Domain) := smem_member_l I srcE.1 srcE.2 x y
  let η : Env N 3 := ⟨fun i => [l₀,U₀,F₀].get i,fun _ => l₀⟩
  have fn' : Fn0_d l₀ U₀ F₀ := (fn0_sat_l K.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    ((smem_delta_image_l I srcE trE (fn0_delta_l ..) η).mpr
      ((fn0_sat_l Z.1 (image_env_l incl η) (.bound 0) (.bound 1) (.bound 2)).mpr fn))
  refine_pack ⟨θ₀,U₀,F₀,⟨fn',?_,?_,?_,?_⟩,height,read⟩
  · intro i A iA
    have iA' := (entry i A F₀).mp iA
    have il := (fn.bound_l iA').1
    obtain_dep ⟨d,Y,S,id,trY,stage⟩ := a.rows i.val ((hα i.val).mpr (.inl il))
    obtain_dep ⟨f,jf⟩ := a.leg_l Z hα.predecessor_mem (.inr il)
    obtain_dep ⟨yE,fE⟩ := own i.val d Y S f id trY stage jf
    obtain_dep ⟨p,pE,pinj⟩ := count i.val d Y S il id stage.1
    have fm := a.diagram.elementary i.val l f d Y S b W V jf id lb stage.1 last.1
    obtain_dep ⟨g,gE,inj⟩ := co_relation_image_inside_l Z srcE trE K ωE yE A.property fE pE (hw.isOrdinal K₀) pinj
      (fun y ya => by
        obtain_dep ⟨_,u,x,iu,xy⟩ := (((read i.val A.val).mp iA').2 y).mp ya
        have xf : Rd_entry_d x y f := a.diagram.map_unique_l Z iu jf ▸ xy
        exact ⟨x,fm.1.1.input_mem_of_pairMember xf,xf⟩)
      (fun x y z _ _ _ xy xz => fm.1.1.1.2 x y z xy xz)
    exact ⟨⟨g,gE⟩,(co_injection_inside_l Z srcE trE K A.property ωE gE).mpr inj⟩
  · intro i k A B ik iA kB y yA
    exact (mem y B).mpr (inc i.val k.val A.val B.val ((mem i k).mp ik)
      ((entry i A F₀).mp iA) ((entry k B F₀).mp kB) y.val ((mem y A).mp yA))
  · intro i A li iA y
    let ρ : Env N 1 := ⟨fun _ => i,fun _ => i⟩
    have li' : M.IsLimitOrdinal i.val := (KP.limit0_sat_l K₀ (image_env_l incl ρ) .newest).mp
      ((smem_delta_image_l I srcE trE (KP.limit0_delta_l _) ρ).mp ((KP.limit0_sat_l K ρ .newest).mpr li))
    refine ⟨fun ya => ?_,fun ⟨k,B,ki,kB,yb⟩ => ?_⟩
    · obtain_dep ⟨k,B,ki,kB,yb⟩ := (cont i.val A.val li' ((entry i A F₀).mp iA) y.val).mp ((mem y A).mp ya)
      have h := rd_entry_transitive_l trE fE kB
      let k₀ : N.Domain := ⟨k,h.1⟩
      let B₀ : N.Domain := ⟨B,h.2⟩
      exact ⟨k₀,B₀,(mem k₀ i).mpr ki,(entry k₀ B₀ F₀).mpr kB,(mem y B₀).mpr yb⟩
    · exact (mem y A).mpr ((cont i.val A.val li' ((entry i A F₀).mp iA) y.val).mpr
        ⟨k.val,B.val,(mem k i).mp ki,(entry k B F₀).mp kB,(mem y B).mp yb⟩)
  · intro y
    refine ⟨fun yt => ?_,fun ⟨i,A,iA,ya⟩ => ?_⟩
    · obtain_dep ⟨i,A,iA,ya⟩ := (cover y.val).mp ((mem y θ₀).mp yt)
      have h := rd_entry_transitive_l trE fE iA
      let i₀ : N.Domain := ⟨i,h.1⟩
      let A₀ : N.Domain := ⟨A,h.2⟩
      exact ⟨i₀,A₀,(entry i₀ A₀ F₀).mpr iA,(mem y A₀).mpr ya⟩
    · exact (mem y θ₀).mpr ((cover y.val).mpr ⟨i.val,A.val,(entry i A F₀).mp iA,(mem y A).mp ya⟩)

/-- 将原末腿像与指定满射的初段像放在同一个弱工作模型中比较。
    同一 club 还封闭于任意给定的实际序数值表。 -/
theorem cl_history_filtration_club_inside_l
    {ω z c X R κ J P α T Q G H l b W V j Θ e E L β p : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (a : Co_trans_history_d Z ω z c κ J α T Q G H) (hα : M.SuccessorOf α l)
    (lim : M.IsLimitOrdinal l) (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j) (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (K : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (wE : M.mem W E) (jE : M.mem j E) (ωE : M.mem ω E) (lE : M.mem l E) (pE : M.mem p E)
    (own : ∀ i d Y S f, Rd_entry_d i d Q → M.TransitiveSet Y → Smem_d I d Y S →
      It_map_d G i l f → M.mem Y E ∧ M.mem f E)
    (count : ∀ i d Y S, M.mem i l → Rd_entry_d i d Q → Smdl_d I d Y S →
      ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ω)
    (βW : ∀ y, M.mem y β ↔ M.mem y W ∧ M.IsOrdinal y) (pf : Fn0_d l β p)
    (onto : ∀ y, M.mem y β → ∃ i, Rd_entry_d i y p) :
    let N := smdl_structure_l I (R := L) srcE.1.2.1
    Sep_schema_d N →
    (∀ A, ∃ ν f, N.IsOrdinal ν ∧ N.IsSetBijectionFromTo (kp_pair_l K) f ν A) →
    N.IsOmega ⟨ω,ωE⟩ → N.mem ⟨ω,ωE⟩ ⟨l,lE⟩ →
    N.IsHartogsNumber (kp_pair_l K) ⟨l,lE⟩ ⟨ω,ωE⟩ →
    ∀ D : N.Domain, Fn0_d (M := N) ⟨l,lE⟩ ⟨l,lE⟩ D →
    ∃ C, M.mem C E ∧ Oc_club_d l C ∧ ∀ i, M.mem i C →
      M.IsLimitOrdinal i ∧ (∀ k δ, M.mem k i → Rd_entry_d k δ D.val → M.mem δ i) ∧
      ∀ y, M.mem y β →
        ((∃ x, M.mem x i ∧ Rd_entry_d x y p) ↔ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f) := by
  dsimp only
  intro sep choice hw' wκ height D df
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let l₀ : N.Domain := ⟨l,lE⟩
  let p₀ : N.Domain := ⟨p,pE⟩
  let incl : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective incl := fun _ _ h => Subtype.ext h
  have full := smem_full_l I srcE trE
  have entry := image_entry_iff_l incl inj full (KP.exists_pair K) Z.1
  have mem (x y : N.Domain) := smem_member_l I srcE.1 srcE.2 x y
  obtain_dep ⟨θ,U,F,first,ht,readF⟩ :=
    cl_history_filtration_counted_inside_l Z hw zero root a hα lim lb trW last zj κΘ
      trE srcE K wE jE ωE lE own count
  have eq := Z.1.eq_of_same_members β θ.val (fun y => (βW y).trans (ht y).symm)
  have pf' : Fn0_d l₀ θ p₀ := by
    let ρ : Env N 3 := ⟨fun i => [l₀,θ,p₀].get i,fun _ => l₀⟩
    have pf₀ : Fn0_d l θ.val p := eq ▸ pf
    exact (fn0_sat_l K.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((smem_delta_image_l I srcE trE (fn0_delta_l ..) ρ).mpr
        ((fn0_sat_l Z.1 (image_env_l incl ρ) (.bound 0) (.bound 1) (.bound 2)).mpr pf₀))
  have lim' := co_hartogs_omega_limit_l K hw' height
  obtain_dep ⟨V,B,second,readB⟩ := cl_prefix_filtration_l K (hw'.isOrdinal K) lim' height pf' (fun y hy => by
    obtain_dep ⟨x,xy⟩ := onto y.val (eq.symm ▸ (mem y θ).mp hy)
    let x₀ : N.Domain := ⟨x,(rd_entry_transitive_l trE pE xy).1⟩
    exact ⟨x₀,(entry x₀ y p₀).mpr xy⟩)
  obtain_dep ⟨C,club,agree⟩ := cl_filtration_club_l K sep hw' wκ lim'
    (fun h f => cl_countable_bound_inside_l Z K sep choice incl inj full hw' hw height h f) first second df
  have out := (oc_club_transfer_l incl inj full l₀ C).mpr club
  refine ⟨C.val,C.property,out,fun i hi => ?_⟩
  let i₀ : N.Domain := ⟨i,trE C.val C.property i hi⟩
  have il := out.1.1 i hi
  obtain_dep ⟨li,closed,same⟩ := agree i₀ ((mem i₀ C).mpr hi)
  let ξ : Env N 1 := ⟨fun _ => i₀,fun _ => i₀⟩
  have li' := (KP.limit0_sat_l K₀ (image_env_l incl ξ) .newest).mp
    ((smem_delta_image_l I srcE trE (KP.limit0_delta_l _) ξ).mp ((KP.limit0_sat_l K ξ .newest).mpr li))
  refine ⟨li',fun k δ ki kd => ?_,fun y yβ => ?_⟩
  · have cap := rd_entry_transitive_l trE D.property kd
    let k₀ : N.Domain := ⟨k,cap.1⟩
    let δ₀ : N.Domain := ⟨δ,cap.2⟩
    exact (mem δ₀ i₀).mp (closed k₀ δ₀ ((mem k₀ i₀).mpr ki) ((entry k₀ δ₀ D).mpr kd))
  obtain_dep ⟨A,_,iA⟩ := first.fn.2.1 i₀ ((mem i₀ l₀).mpr il)
  obtain_dep ⟨B',_,iB⟩ := second.fn.2.1 i₀ ((mem i₀ l₀).mpr il)
  let y₀ : N.Domain := ⟨y,trE θ.val θ.property y (eq ▸ yβ)⟩
  have hr := (((readF i A.val).mp ((entry i₀ A F).mp iA)).2 y).trans
    (and_iff_right (eq ▸ yβ))
  have hs := (((readB i₀ B').mp iB).2.mem_l y₀).trans (and_iff_right ((mem y₀ θ).mpr (eq ▸ yβ)))
  have fromPrefix : (∃ x, M.mem x i ∧ Rd_entry_d x y p) ↔
      ∃ x, N.mem x i₀ ∧ Rd_entry_d x y₀ p₀ := by
    constructor
    · rintro ⟨x,xi,xy⟩
      let x₀ : N.Domain := ⟨x,trE i i₀.property x xi⟩
      exact ⟨x₀,(mem x₀ i₀).mpr xi,(entry x₀ y₀ p₀).mpr xy⟩
    · rintro ⟨x,xi,xy⟩
      exact ⟨x.val,(mem x i₀).mp xi,(entry x y₀ p₀).mp xy⟩
  have hEq : N.mem y₀ B' ↔ M.mem y A.val := (same A B' iA iB).symm ▸ mem y₀ A
  exact fromPrefix.trans (hs.symm.trans (hEq.trans hr))

end YesMetaZFC.SetTheory.Pmax
