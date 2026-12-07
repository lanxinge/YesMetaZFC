import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRawEdge

/-! # 原关系返回枝的活动后继同步搬运高层正规测度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 用坍塌表的三个节点执行一次活动复制。低层返回腿由原枝腿和
指定后继坍塌决定，高层返回腿在该低层上取相同的值。 -/
theorem It_active_d.measured_collapse_l
    {ω c d b j p X R Y S N T c' X' R' d' Y' S' b' N' T' σ π ν
      v V W η₀ η₁ r e U W₀ α l P S₀ τ κ₀ μ₀ : M.Domain}
    (sx : It_source_d Z ω c) (sy : It_source_d Z ω d)
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) (mn : Smdl_d I b N T)
    (mx' : Smem_d I c' X' R') (my' : Smem_d I d' Y' S') (mn' : Smem_d I b' N' T')
    (cx : Wc_iso_d X R X' σ) (cy : Wc_iso_d Y S Y' π) (cn : Wc_iso_d N T N' ν)
    (fx : Smap_d I ω c c' X X' σ) (fy : Smap_d I ω d d' Y Y' π) (fn : Smap_d I ω b b' N N' ν)
    (hx : (smdl_structure_l I (R := R) mx.2.1).Models KP)
    (power : Sc_power_d X') (active : It_active_d Z ω c d b j p)
    (mv : Smem_d I v V W) (vt : M.TransitiveSet V)
    (raw : Smap_d I ω b v N V η₁) (prev : Smap_d I ω d' v Y' V r)
    (commute : It_comp_d j η₁ η₀) (prevCut : It_comp_d π r η₀)
    (mp : Smem_d I l P S₀) (pt : M.TransitiveSet P)
    (k u : (smdl_structure_l I (R := S₀) mp.1.2.1).Domain) (measure : Nm_measure_d k u)
    (owned : M.mem Y' P) (rank : Vr_d P k.val Y')
    (mt : Smem_d I e U W₀) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (map : Smap_d I ω l e P U τ) (kk : Rd_entry_d k.val κ₀ τ) (uu : Rd_entry_d u.val μ₀ τ)
    (reg : M.IsRegularCardinal I κ₀) (cut : M.IsRestrictionOf I r τ Y') (parentImage : Rd_entry_d Y' V τ) :
    ∃ κ L F κ' L' F' i p' h, It_payload_d p κ L F ∧
      Rd_entry_d κ κ' σ ∧ Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧
      It_payload_d p' κ' L' F' ∧ It_active_d Z ω c' d' b' i p' ∧ M.mem κ' Y' ∧
      (∃ K, Ep_source_d I ω κ' K P S₀) ∧
      Smap_d I ω b' v N' V h ∧ It_comp_d ν h η₁ ∧ It_comp_d i h r ∧
    ∃ l' P' S₁ I₁ τ₁, ∃ m₁ : Smem_d I l' P' S₁, M.TransitiveSet P' ∧
      Smap_d I ω l l' P P' I₁ ∧ Smap_d I ω l' e P' U τ₁ ∧ It_comp_d I₁ τ₁ τ ∧
      M.mem N' P' ∧ M.IsRestrictionOf I i I₁ Y' ∧ M.IsRestrictionOf I h τ₁ N' ∧
      Rd_entry_d N' V τ₁ ∧ It_comp_d ν τ₁ η₁ ∧
      (∀ y, (∃ x, Rd_entry_d x y τ₁) ↔ Nm_seed_image_d ω κ' L' P τ h y) ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := S₁) m₁.1.2.1).Domain,
      Rd_entry_d k.val k₁.val I₁ ∧ Rd_entry_d u.val u₁.val I₁ ∧
      Rd_entry_d k₁.val κ₀ τ₁ ∧ Rd_entry_d u₁.val μ₀ τ₁ ∧ Vr_d P' k₁.val N' ∧ Nm_measure_d k₁ u₁ := by
  obtain_dep ⟨κ,L,F,κ',L',F',i,p',K,pay,κκ,LL,FF,pay',edge,loc,agree,source,family,coherent,ultra,low⟩ :=
    active.collapse_l Z sx sy mx my mn mx' my' mn' cx cy cn fx fy fn hx power
  have hw := sx.omega
  have ei := ultra.elementary_l Z my'.1 mn'.1
  obtain_dep ⟨t,bt,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I (cn.bijection_l kp)
  have et := smap_of_iso_l I Z hw mn'.1 mn bt (fun x y x₀ y₀ xx yy =>
    (fn.relation_l I Z hw mn mn'.1 ((inv x x₀).mp xx) ((inv y y₀).mp yy)).symm)
  obtain_dep ⟨h,eh,comp⟩ := it_comp_elementary_l Z et raw
  have back : It_comp_d ν h η₁ := by
    refine ⟨raw.1.1.1.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨v,_,xv⟩ := fn.1.1.2.2 x (raw.1.1.input_mem_of_pairMember xy)
      exact ⟨v,xv,(comp.2 v y).mpr ⟨x,(inv v x).mpr xv,xy⟩⟩
    · rintro ⟨v,xv,vy⟩
      obtain_dep ⟨a,va,ay⟩ := (comp.2 v y).mp vy
      exact cn.injective x (fn.1.1.input_mem_of_pairMember xv) a (et.1.1.output_mem_of_pairMember va)
        v (fn.1.1.output_mem_of_pairMember xv) xv ((inv v a).mp va) ▸ ay
  have forward x' z (xz : Rd_entry_d x' z r) : ∃ y', Rd_entry_d x' y' i ∧ Rd_entry_d y' z h := by
    obtain_dep ⟨x,_,xx⟩ := cy.onto x' (prev.1.1.input_mem_of_pairMember xz)
    obtain_dep ⟨y,xy,yz⟩ := (commute.2 x z).mp ((prevCut.2 x z).mpr ⟨x',xx,xz⟩)
    obtain_dep ⟨y',yy,yz'⟩ := (back.2 y z).mp yz
    exact ⟨y',low x x' y y' xx xy yy,yz'⟩
  have square : It_comp_d i h r := by
    refine ⟨prev.1.1.1.1,fun x' z => ⟨forward x' z,?_⟩⟩
    rintro ⟨y',xy,yz⟩
    obtain_dep ⟨z',_,xz⟩ := prev.1.1.2.2 x' (ei.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨v,xv,vz⟩ := forward x' z' xz
    have eq := ei.1.1.1.2 x' v y' xv xy
    subst v
    exact eh.1.1.1.2 y' z' z vz yz ▸ xz
  obtain_dep ⟨_,owner⟩ := sx.image_mem_l Z mx mx' cx.transitive fx
  have fs := owner.read_source_l Z
  have ord := loc.ordinals_l kp cx.transitive ⟨c',mx'⟩
  have atoms := loc.atoms_l Z fs ⟨c',mx'⟩
  obtain_dep ⟨_,ow⟩ := owner.rebase_l loc.2.1 source.below
    (sc_ordinal_small_l Z hw cx.transitive mx' owner.theory loc.2.1 ord.1)
  have normal := (loc.normal_l Z fs ⟨c',mx'⟩).transfer_l Z ow source
    (fun n D A hn hD sub hA => (agree n D A hn hD sub).mpr hA)
  have ut := v_transitive_l I rankU
  have wP := pt Y' owned ω source.omega_mem
  have wU := map.1.1.output_mem_of_pairMember (map.omega_l I Z hw pt ut mp mt wP)
  have wα := ZF.v_ordinal_height_l Z rankU (hw.isOrdinal kp) wU
  obtain_dep ⟨_,R₁,full⟩ := ic_regular_model_l hZFC hw wα regU rankU
  obtain ⟨_,mt₁⟩ := full.source.code
  obtain_dep ⟨_,er⟩ := smem_unique_l I Z.1 mt₁ mt
  subst R₁
  obtain_dep ⟨_,high⟩ := full.source.pull_l Z pt wP mp mt map
    (pt Y' owned κ' source.cardinal_mem) ord.1 source.below
  obtain_dep ⟨l',P',S₁,I₁,τ₁,m₁,tr,up,rt,cm,own,ic,hc,image,k₁,u₁,ki,ui,krt,urt,vr,_,nm⟩ :=
    ultra.measured_return_l hZFC source my' mn' family coherent atoms normal ord.1 ord.2 high mp k u
      measure owned rank mt ut map kk uu reg mv vt eh square cut
  have ei₁ := up.elementary_l Z mp.1 m₁.1
  obtain_dep ⟨Q,YQ,QV⟩ := (cm.2 Y' V).mp parentImage
  have qr := (ei₁.hierarchy_l Z hw pt tr mp m₁ ki YQ).mp rank
  have nq := qr.unique_l Z tr (ei₁.1.1.output_mem_of_pairMember YQ) own vr
  have actual : It_comp_d ν τ₁ η₁ := ⟨back.1,fun x y =>
    (back.2 x y).trans (exists_congr fun z => and_congr_right fun xz =>
      (hc.2 z y).trans (and_iff_right (fn.1.1.output_mem_of_pairMember xz)))⟩
  exact_pack ⟨κ,L,F,κ',L',F',i,p',h,pay,κκ,LL,FF,pay',edge,source.cardinal_mem,⟨_,high⟩,
    eh,back,square,l',P',S₁,I₁,τ₁,m₁,tr,
    ei₁,rt,cm,own,ic,hc,nq ▸ QV,actual,image,k₁,u₁,ki,ui,krt,urt,vr,nm⟩

end YesMetaZFC.SetTheory.LargeCardinal
