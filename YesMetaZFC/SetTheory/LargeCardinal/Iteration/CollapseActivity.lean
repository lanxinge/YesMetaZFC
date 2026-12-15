import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CollapseAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawSetCopy
import YesMetaZFC.Tactic.Witness.Let

/-! # 原关系活动边在同时坍塌下的实际施加证书 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private theoremₛ it_iso_inverse_l {B N s t}
    (hsb : M.IsSetBijectionFromTo I s N B) (ht : M.IsSetFunctionFromTo I t B N)
    (inv_raw : ∀ x y, Rd_entry_d x y t ↔ M.mem x B ∧ Rd_entry_d y x s) :
    M.IsSetBijectionFromTo I t B N ∧ ∀ x y, Rd_entry_d x y t ↔ Rd_entry_d y x s := by
  have inv x y : Rd_entry_d x y t ↔ Rd_entry_d y x s :=
    (inv_raw x y).trans ⟨And.right, fun h => ⟨hsb.1.1.output_mem_of_pairMember h, h⟩⟩
  refine ⟨⟨⟨ht, fun x₁ x₂ y h₁ h₂ =>
    hsb.1.1.1.2 y x₁ x₂ ((inv x₁ y).mp h₁) ((inv x₂ y).mp h₂)⟩,
    fun y hy => ?_⟩, inv⟩
  obtain_dep ⟨x, hx, hyx⟩ := hsb.1.1.2.2 y hy
  exact ⟨x, hx, (inv x y).mpr hyx⟩

/-- 三个节点各换成其指定坍塌。扩展器载荷沿所属图搬运，商按同一
有限支撑及源内代表复制，给出的常值图与原边及两端坍塌逐点交换。 -/
theoremₛ It_active_d.collapse_l
    {ω c d b j p X R Y S N T c' X' R' d' Y' S' b' N' T' σ π ν}
    (sx : It_source_d Z ω c) (sy : It_source_d Z ω d)
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) (mn : Smdl_d I b N T)
    (mx' : Smem_d I c' X' R') (my' : Smem_d I d' Y' S') (mn' : Smem_d I b' N' T')
    (cx : Wc_iso_d X R X' σ) (cy : Wc_iso_d Y S Y' π) (cn : Wc_iso_d N T N' ν)
    (fx : Smap_d I ω c c' X X' σ) (fy : Smap_d I ω d d' Y Y' π) (fn : Smap_d I ω b b' N N' ν)
    (hx : (smdl_structure_l I (R := R) mx.2.1).Models KP)
    (power : Sc_power_d X') (active : It_active_d Z ω c d b j p) :
    ∃ κ L F κ' L' F' i p' K,
      It_payload_d p κ L F ∧ Rd_entry_d κ κ' σ ∧ Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧
      It_payload_d p' κ' L' F' ∧ It_active_d Z ω c' d' b' i p' ∧
      It_local_d I ω X' R' κ' L' F' ∧ Ea_agree_d ω κ' X' Y' ∧
      Ep_source_d I ω κ' K Y' S' ∧ Em_source_d ω κ' L' Y' F' ∧ Ec_source_d I ω κ' L' Y' F' ∧
      It_ultra_d I ω κ' L' F' d' b' i ∧
      ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j → Rd_entry_d y y' ν → Rd_entry_d x' y' i := by
  obtain_dep ⟨κ,ℓ,F,X₀,R₀,Y₀,S₀,payload,m₀,m₁,w,z,Γ,k,L,J,O,Z₀,A,q,V,W,r,N₀,T₀,
    loc,numbers,agreement,length,raw,diagram,limit,m₂,embed,constants⟩ := active
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I m₀ mx
  subst X₀ R₀
  obtain_dep ⟨ey,es⟩ := smdl_unique_l I m₁ my
  subst Y₀ S₀
  obtain_dep ⟨en,et⟩ := smdl_unique_l I m₂ mn
  subst N₀ T₀
  have hw := sx.omega
  obtain_dep ⟨Kx,owner⟩ := sx.image_mem_l Z mx mx' cx.transitive fx
  obtain_dep ⟨_,parent⟩ := sy.image_mem_l Z my my' cy.transitive fy
  obtain_dep ⟨Y₁,S₁,_,_,_,my₁,core,_⟩ := sy.objects
  obtain_dep ⟨ey,es⟩ := smdl_unique_l I my₁ my
  subst Y₁ S₁
  have localData := loc
  obtain_dep ⟨hwX,hκ,hℓ,hF,_⟩ := localData
  obtain_dep ⟨κ',hκ',kκ⟩ := fx.1.1.2.2 κ hκ
  obtain_dep ⟨ℓ',hℓ',lℓ⟩ := fx.1.1.2.2 ℓ hℓ
  obtain_dep ⟨F',hF',fF⟩ := fx.1.1.2.2 F hF
  have ext : Rf_ext_d I X R := fun x hx₀ y hy same => congrArg Subtype.val
    (hx.1.eq_of_same_members ⟨x,hx₀⟩ ⟨y,hy⟩ (fun t => same t.val t.property))
  obtain ⟨wω,digits⟩ := numbers.omega_image_mem_l I Z hw ext mx mx' cx.transitive fx
  obtain_dep ⟨z',numbers',zs⟩ := rr_layer_mem_l I Z mx' cx.transitive owner.omega_mem (hw.transitive kp)
  have bx := cx.bijection_l kp
  have by₀ := cy.bijection_l kp
  have digit n m' : Rd_entry_d n m' z' ↔ ∃ m, Rd_entry_d n m z ∧ Rd_entry_d m m' σ := by
    constructor
    · intro h
      obtain ⟨hn,rfl⟩ := (zs n m').mp h
      obtain_dep ⟨m,_,nm⟩ := numbers.injection.1.2.2 n hn
      exact ⟨m,nm,digits n m nm⟩
    · rintro ⟨m,nm,mm'⟩
      exact (zs n m').mpr ⟨numbers.injection.1.input_mem_of_pairMember nm,
        fx.1.1.1.2 m n m' (digits n m nm) mm'⟩
  obtain_dep ⟨Γ',k',agreement',chart⟩ := agreement.conjugate_l Z hw mx my mx'.1 my'.1
    fx fy bx by₀ kκ digit
  have maps : Er_maps_d I ω X R κ z k k' π σ :=
    fun _ _ _ a a' B B' _ _ _ _ _ ak aa BB => (chart a' B').mpr ⟨a,B,ak,aa,BB⟩
  have identity := agreement'.identity_l Z mx' my' cx.transitive cy.transitive
  have fs := owner.read_source_l Z
  have agree := agreement'.mem_l Z fs mx' my' cy.transitive zs
  have locality := loc.map_l Z hw mx mx'.1 fx wω kκ lℓ fF
  obtain_dep ⟨u,_,ku⟩ := agreement.injection.1.2.2 κ agreement.critical
  obtain_dep ⟨u',hu',uu⟩ := fy.1.1.2.2 u (agreement.injection.1.output_mem_of_pairMember ku)
  have hκY : M.mem κ' Y' := (identity κ' u' ((chart κ' u').mpr ⟨κ,u,ku,kκ,uu⟩)).symm ▸ hu'
  have ord := (locality.ordinals_l kp cx.transitive ⟨c',mx'⟩).1
  have hN' := fx.native_models_l Z hw mx mx'.1 hx
  have hωκ' : M.mem ω κ' := ((mx'.2 ω κ').mp
    (locality.read_l I mx'.1.2.1 (kp_pair_l hN') hN'.1
      ⟨ω, locality.1⟩ ⟨κ', locality.2.1⟩ ⟨ℓ', locality.2.2.1⟩ ⟨F', locality.2.2.2.1⟩).uncountable).2.2
  obtain_dep ⟨K,source⟩ := parent.rebase_l hκY (ord.transitive ω hωκ')
    (sc_ordinal_small_l Z hw cy.transitive my' parent.theory hκY ord)
  have family := (locality.measures_l Z hw fs ⟨c',mx'⟩ owner.theory (fun _ D _ hD _ => power D hD)).transfer_l agree
  have coherent := (locality.coherent_l Z fs ⟨c',mx'⟩).transfer_l Z agree
  obtain_dep ⟨J',O',Z',A',q',V',W',r',a,B,U,system,lim,mb,_⟩ := ep_ultrapower_l Z source family coherent
  have raw' := system.toEp_graph_d.raw_l Z fs mx' owner.theory source my' hκ' hℓ' hF' numbers' zs
    agreement' identity family coherent
  have length' x : M.mem x ℓ' ↔ M.mem x X' ∧ Rd_entry_d x ℓ' R' :=
    ⟨fun h => ⟨cx.transitive ℓ' hℓ' x h,(mx'.2 x ℓ').mpr ⟨cx.transitive ℓ' hℓ' x h,hℓ',h⟩⟩,
      fun h => ((mx'.2 x ℓ').mp h.2).2.2⟩
  have smallK := source.sequences.small_l Z hw cy.transitive my' source.theory source.omega_mem
    source.cardinal_mem source.finite.mem_l (source.finite_l kp) (source.cardinal_small_l kp)
  have small n m D y (hn : M.mem n ω) (nm : Rd_entry_d n m z)
      (ds : Er_space_d I X R κ m D) (Dy : Rd_entry_d D y k) : Rf_small_d I Y S y := by
    obtain_dep ⟨D',_,DD⟩ := fx.1.1.2.2 D (ds.elim fun h _ => h 0)
    obtain_dep ⟨y',hy',yy⟩ := fy.1.1.2.2 y (agreement.injection.1.output_mem_of_pairMember Dy)
    have ds' : Er_space_d I X' R' κ' n D' := Rr_truth_d.map_l I Z hw mx mx'.1 fx
      (ep_space_m_freeClosed _ _ _ rfl rfl rfl) ds (Fin.cases DD (Fin.cases (digits n m nm) (fun _ => kκ)))
    have sp := ((er_space_mem_l I Z.1 fs mx' hκ' hn).mp ds').2
    have eq := identity D' y' ((chart D' y').mpr ⟨D,y,Dy,DD,yy⟩)
    subst y'
    exact (fy.small_l I Z hw my my'.1 yy).mpr ((rf_small_mem_l I kp cy.transitive my' hy').mpr
      (smallK.mono_l (fun s hs => ((source.finite_l kp) s).mpr ⟨n,hn,fn0_function_l kp ((sp s).mp hs)⟩)))
  let C := smdl_structure_l I (R := R) mx.2.1
  let n' : Nonempty {x // M.mem x X'} := ⟨⟨ω,owner.omega_mem⟩⟩
  let ρ : Env C 0 := ⟨Fin.elim0,fun _ => ⟨w,hwX⟩⟩
  let η : Env (rt_model_l X' n') 0 := ⟨Fin.elim0,fun _ => ⟨ω,owner.omega_mem⟩⟩
  have hasPower : Formula.satisfies ρ sc_power_m :=
    by transferₛ from power via [(sc_power_sat_l cx.transitive n' η),
      (smem_formula_l I mx' n' sc_power_m η), fx]
  have hp : ∀ D : C.Domain, ∃ P, C.IsPowerSetOf P D := (sc_power_read_l ρ).mp hasPower
  obtain_dep ⟨s,_,u,es,_,eu,_,cu,_,_,square,_,_,_,onto⟩ :=
    raw.copy_limit_l Z hw mx mx'.1 fx hx hN'
      ⟨w,hwX⟩ ⟨κ,hκ⟩ ⟨ℓ,hℓ⟩ ⟨F,hF⟩ ⟨ω,owner.omega_mem⟩ ⟨κ',hκ'⟩ ⟨ℓ',hℓ'⟩ ⟨F',hF'⟩
      kκ lℓ fF numbers numbers' length length' loc (fun _ D _ _ => hp D) my my'.1 fy
      core.ext core.theory core.collection agreement agreement' maps small raw' diagram system.diagram limit mn lim mb
  have hsb := onto bx by₀
  letₛ t := ⟪x ∈ B ↦ y ∈ N | rd_entry0_sat_l(y, x, s)⟫ using I with ht, inv_raw
  · intro x hx
    obtain_dep ⟨y, _, hyx⟩ := hsb.2 x hx
    exact ⟨y, hyx⟩
  · intro x _ y₁ y₂ h₁ h₂
    exact hsb.1.2 y₁ y₂ x h₁ h₂
  · intro x _ y hxy
    exact hsb.1.1.input_mem_of_pairMember hxy
  obtain ⟨bt, inv⟩ := it_iso_inverse_l Z hsb ht inv_raw
  have et := smap_of_iso_l I Z hw mb mn bt (fun x y x₀ y₀ h₁ h₂ =>
    (es.relation_l I Z hw mn mb ((inv x x₀).mp h₁) ((inv y y₀).mp h₂)).symm)
  obtain_dep ⟨e,ee,ec⟩ := smap_comp_l I Z et fn
  have be : M.IsSetBijectionFromTo I e B N' := ⟨ee.1,fun y hy => by
    obtain_dep ⟨x,hx₀,xy⟩ := cn.onto y hy
    obtain_dep ⟨v,hv,vx⟩ := bt.2 x hx₀
    exact ⟨v,hv,(ec v y).mpr ⟨hv,x,vx,xy⟩⟩⟩
  have iso : Wc_iso_d B U N' e :=
    ⟨cn.transitive,fn0_of_function_l kp ee.1.1,be.2,fun x _ y _ z _ => be.1.2 x y z,
      fun x _ y _ v _ w _ hx₀ hy =>
        (ee.relation_l I Z hw mb mn'.1 hx₀ hy).trans
          ⟨fun h => ((mn'.2 v w).mp h).2.2,fun h => (mn'.2 v w).mpr
            ⟨ee.1.1.output_mem_of_pairMember hx₀,ee.1.1.output_mem_of_pairMember hy,h⟩⟩⟩
  obtain_dep ⟨i,ei,ic⟩ := smap_comp_l I Z eu ee
  have comp : It_comp_d u e i := ⟨ei.1.1.1.1,fun x y =>
    (ic x y).trans ⟨And.right,fun h => ⟨h.elim fun v hv => eu.1.1.input_mem_of_pairMember hv.1,h⟩⟩⟩
  have ultra : It_ultra_d I ω κ' ℓ' F' d' b' i :=
    ⟨Y',S',N',T',J',O',Z',A',q',V',W',r',a,B,U,u,e,my',mn',system,lim,mb,
      iso.graph_l,be,ee,eu,(fillₛ Er_constants_d.mem_l via [Z, cu]),ei,comp⟩
  obtain_dep ⟨p',pay',active'⟩ := ultra.active_l Z fs mx' owner.theory source my' locality agree family coherent
  refine_pack ⟨κ,ℓ,F,κ',ℓ',F',i,p',K,payload,kκ,lℓ,fF,pay',active',locality,agree,source,family,coherent,ultra,?_⟩
  intro x x' y y' xx xy yy
  obtain_dep ⟨v,hv,yv⟩ := es.1.1.2.2 y (embed.1.1.output_mem_of_pairMember xy)
  have xv := (square j u (fn0_of_function_l kp embed.1.1) (fn0_of_function_l kp eu.1.1)
    constants cu x x' y v xx xy).mp yv
  exact (comp.2 x' y').mpr ⟨v,xv,(ec v y').mpr ⟨hv,y,(inv v y).mpr yv,yy⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
