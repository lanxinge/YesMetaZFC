import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeFormula
import YesMetaZFC.SetTheory.Pmax.Closure.AbsorptionArchive
import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrder
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

section _merged_0_GenericHCOwner
/-! # 末行的内部 HC 对象回到原普通迭代行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 若初等图的值在目标内部有可数传递覆盖，则源端已有这样的覆盖，而且图固定这个对象。 -/
theorem co_hc_preimage_fixed_l {ω c X R d Y S f a b : M.Domain}
    (hw : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (map : Smap_d I ω c d X Y f) (wX : M.mem ω X) (ab : Rd_entry_d a b f)
    (hc : Kh_counted_in_d Y ω b) :
    a = b ∧ Kh_counted_in_d X ω a := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  have ww := map.omega_l I Z hw tX tY src dst wX
  let ρ : Env L 2 := ⟨Fin.cases ⟨a,map.1.1.input_mem_of_pairMember ab⟩ (fun _ => ⟨ω,wX⟩),
    fun _ => ⟨ω,wX⟩⟩
  let η : Env N 2 := ⟨Fin.cases ⟨b,map.1.1.output_mem_of_pairMember ab⟩
    (fun _ => ⟨ω,map.1.1.output_mem_of_pairMember ww⟩),fun _ => ⟨ω,map.1.1.output_mem_of_pairMember ww⟩⟩
  let φ : Formula 1 2 := kh_counted_m (.bound 1) .newest
  have closed : φ.FreeClosed := kh_counted_closed_l _ _ rfl rfl
  have back : Kh_counted_in_d X ω a := (kh_counted_native_sat_l Z src tX ρ (.bound 1) .newest).mp
    ((smap_source_l I Z hw src.1 dst.1 map φ closed ρ η (Fin.cases ab (fun _ => ww))).mpr
      ((kh_counted_native_sat_l Z dst tY η (.bound 1) .newest).mpr hc))
  exact ⟨map.1.1.1.2 _ _ _ (back.fixed_l Z hw tX tY src dst map wX) ab,back⟩

/-- 末参数集合内的 HC 对象在原普通早期行已有同一值，并在那里属于同一根参数的像。 -/
theorem co_generic_hc_owner_l {ω Ω z c κ J T Q G H u Y X R P P' x B : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ a, ¬ M.mem a z)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (wX : M.mem ω X)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H)
    (terminal : Co_generic_terminal_d Z ω Ω z c κ J Q G H u Y)
    (sub : M.MemberSubset B Ω) (cof : ∀ i, M.mem i Ω → ∃ k, M.mem k B ∧ M.mem i k)
    (pP : Rd_entry_d P P' u) (xP : M.mem x P') (hc : Kh_counted_in_d Y ω x) :
    ∃ i d D S f g P₀ dY V, M.mem i B ∧ Rd_entry_d i d Q ∧ M.TransitiveSet D ∧ Smem_d I d D S ∧
      It_map_d G z i f ∧ Smap_d I ω c d X D f ∧ Smap_d I ω d dY D Y g ∧
      Rd_entry_d P P₀ f ∧ Rd_entry_d P₀ P' g ∧ Rd_entry_d x x g ∧
      Kh_counted_in_d D ω x ∧ M.mem x P₀ ∧ M.TransitiveSet Y ∧ Smem_d I dY Y V ∧ It_comp_d f g u := by
  obtain_dep ⟨_,_,_,_,b,V,C,_,_,_,ty,sy,cone,_,zu,_,_,_,_⟩ := terminal
  obtain_dep ⟨j,h,a₀,jh,ax₀⟩ := cone.cover x (hc.mem_l ty)
  obtain_dep ⟨i,iB,ji⟩ := cof j ((cone.domain j).mpr ⟨h,jh⟩)
  have iΩ := sub i iB
  obtain_dep ⟨p,jp⟩ := hist.leg_l Z iΩ (.inr ji)
  obtain_dep ⟨g,ig⟩ := (cone.domain i).mp iΩ
  obtain_dep ⟨a,_,ax⟩ := ((cone.toIt_embedding_d.comp_l Z hist.diagram (fun _ h => h) jp jh ig).2 _ _).mp ax₀
  obtain_dep ⟨d,D,S,id,td,sd⟩ := hist.rows i iΩ
  obtain_dep ⟨f,zf⟩ := hist.root_leg_l Z zero iΩ
  have fm := hist.diagram.elementary z i f c X R d D S zf hist.first id src.1 sd.1
  have gm := cone.elementary i g d D S ig id sd.1
  have um := cone.elementary z u c X R zu hist.first src.1
  have wd := fm.1.1.output_mem_of_pairMember (fm.omega_l I Z hw tr td src sd wX)
  obtain_dep ⟨r,rc⟩ := co_hc_preimage_fixed_l Z hw td ty sd sy gm wd ax hc
  obtain_dep ⟨P₀,hP,p₀⟩ := fm.1.1.2.2 P (um.1.1.input_mem_of_pairMember pP)
  obtain_dep ⟨P₁,_,p₁⟩ := gm.1.1.2.2 P₀ hP
  have eq := um.1.1.1.2 P P₁ P' (cone.commute z i f u g zf zu ig P P₀ P₁ p₀ p₁) pP
  have own := (Smap_d.member_l I Z hw sd sy gm ax (eq ▸ p₁)).mpr xP
  exact_pack ⟨i,d,D,S,f,g,P₀,b,V,iB,id,td,sd,zf,fm,gm,p₀,eq ▸ p₁,r ▸ ax,r ▸ rc,r ▸ own,ty,sy,
    cone.toIt_embedding_d.comp_l Z hist.diagram (fun _ h => h) zf zu ig⟩

/-- 真泛型任一末参数集合中的内部 HC 对象，在某个实际加强的规范档案末行已有同值和计数图。 -/
theorem Co_generic_root_d.capture_hc_l {N : Structure.{v}} (W : N.Models ZF)
    (j : N.Domain → M.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, M.mem y (j a) ↔ ∃ b, N.mem b a ∧ j b = y)
    {ω Ω z p X : N.Domain} (wf : WellFounded N.mem) (hw : N.IsOmega ω) (ow : M.IsOmega (j ω))
    (zero : ∀ t, ¬ N.mem t z)
    {G : N.Domain → Prop} {A T Q F H u Y X' a : M.Domain} (P : Co_pmax_condition_d W ω Ω z p)
    (root : Co_generic_root_d W Z j G A P T Q F H u Y)
    (edge : Rd_entry_d (j X) X' u) (ax : M.mem a X') (hc : Kh_counted_in_d Y (j ω) a) :
    ∃ q, G q ∧ ∃ U : Co_pmax_condition_d W ω Ω z q, Co_pmax_lt_d W P U ∧
      ∃ v, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧
        ∃ a₀ X₀, j a₀ = a ∧ N.mem a₀ X₀ ∧ Rd_entry_d X X₀ (v 14) ∧
          Kh_counted_in_d (v 12) ω a₀ ∧
          ∃ dY S g, M.TransitiveSet Y ∧ Smem_d I dY Y S ∧ Smap_d I (j ω) (j (v 11)) dY (j (v 12)) Y g ∧
            It_comp_d (j (v 14)) g u ∧ Rd_entry_d a a g := by
  have emp x (hx : M.mem x (j z)) : False := by
    obtain_dep ⟨t,ht,_⟩ := (jf z x).mp hx
    exact zero t ht
  let KP₀ := ZF.modelsKP W
  let src := image_smem_l j ji jf KP₀ K P.src
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  obtain_dep ⟨B,sub,cof,mark⟩ := root.markers
  obtain_dep ⟨i,d,D,S,f,g,X₁,dY,V,iB,id,_,sm,zf,_,gm,xx,_,ag,hc₁,am,ty,sy,comp⟩ :=
    co_generic_hc_owner_l Z ow emp src (image_transitive_l j jf P.transitive)
      ((image_member_l j ji jf).mpr wD) root.history root.terminal sub cof edge ax hc
  obtain_dep ⟨q,gq,U,lt,rfl⟩ := (mark i).mp iB
  obtain_dep ⟨v,av⟩ := root.archives q U lt
  obtain_dep ⟨_,prow⟩ := P.row_l W wf hw
  obtain_dep ⟨_,_,_,_,old,last,tip,_,sm₀,zv,_,_⟩ := cl_chain_archive_read_l W hw P U prow av
  have keep := root.prefixes q gq U lt v av _ ((image_member_l j ji jf).mpr last.predecessor_mem)
  have entry := image_entry_iff_l j ji jf (KP.exists_pair KP₀) Z.1
  have row := (keep.model _).mp ((entry ..).mp tip)
  have eq := root.history.diagram.model_function.2 _ _ _ id row
  obtain_dep ⟨carrier,_⟩ := smdl_unique_l I (eq ▸ sm.1) (image_smem_l j ji jf KP₀ K sm₀).1
  have order := old.diagram.order.forward _ _ (old.diagram.map_bound_l W zv)
  have arr := (keep.arrows _ (order.imp (congrArg j) (image_member_l j ji jf).mpr) _).mp
    ((co_history_leg_iff_l W Z j ji jf).mp zv)
  have ff := root.history.diagram.map_unique_l Z zf arr
  have xx' : Rd_entry_d (j X) X₁ (j (v 14)) := ff ▸ xx
  obtain_dep ⟨t,tag,ft⟩ := xx'
  obtain ⟨s,_,rfl⟩ := (jf (v 14) t).mp ft
  obtain ⟨_,⟨X₀,rfl⟩⟩ := cl_pair_coordinates_l j jf tag
  obtain ⟨a₀,aa,rfl⟩ := (jf X₀ a).mp am
  exact_pack ⟨q,gq,U,lt,v,av,a₀,X₀,rfl,aa,(entry ..).mpr (ff ▸ xx),
    (kh_counted_image_l W.1 Z.1 j ji jf).mpr (carrier ▸ hc₁),dY,V,g,ty,sy,eq ▸ carrier ▸ gm,ff ▸ comp,ag⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_GenericHCOwner

section _merged_1_GenericAbsorption
/-! # 保存末档案的真实条件由原泛型吸收 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (W : N.Models ZF) (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "L" => ZF.modelsKP W

/-- 用实际泛型标记的档案及尾腿，把末行的保存档案还原为真实加强。 -/
private theorem co_absorb_archive_l
    (j : N.Domain → M.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, M.mem y (j a) ↔ ∃ b, N.mem b a ∧ j b = y)
    {ω Ω z p r s B R : N.Domain} (wf : WellFounded N.mem) (hw : N.IsOmega ω) (ow : M.IsOmega (j ω))
    (zero : ∀ t, ¬ N.mem t z)
    {G : N.Domain → Prop} (ord : Co_pmax_poset_d W ω Ω z B R) (gen : Generic_d N B R B G)
    {A T Q F H u Y J' dY V g : M.Domain}
    (P : Co_pmax_condition_d W ω Ω z p) (R₀ : Co_pmax_condition_d W ω Ω z r)
    (root : Co_generic_root_d W Z j G A P T Q F H u Y)
    (gs : G s) (U : Co_pmax_condition_d W ω Ω z s) {v : Fin 19 → N.Domain}
    (av : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val s v)
    (cnt : Kh_counted_in_d (v 12) ω r)
    (ty : M.TransitiveSet Y) (sy : Smem_d I dY Y V)
    (gm : Smap_d I (j ω) (j (v 11)) dY (j (v 12)) Y g)
    (comp : It_comp_d (j (v 14)) g u) (rg : Rd_entry_d (j r) (j r) g)
    (jJ : Rd_entry_d (j P.J.val) J' u)
    (saved : Cl_saved_archive_d Y (j ω) (j z) (j Ω) A J' (j r)) :
    G r := by
  obtain_dep ⟨_,row⟩ := P.row_l W wf hw
  obtain_dep ⟨own,_,_,vj,old,last,tip,tr,sm,zv,kf,af⟩ := cl_chain_archive_read_l W hw P U row av
  have src := image_smem_l j ji jf L K P.src
  have sm' := image_smem_l j ji jf L K sm
  have tr' := image_transitive_l j jf tr
  have old' := co_trans_history_image_l W Z j ji jf hw ow P.src P.kpD.1 old
  have entry := image_entry_iff_l j ji jf (KP.exists_pair L) Z.1
  have em := old'.diagram.elementary _ _ _ _ _ _ _ _ _ ((co_history_leg_iff_l W Z j ji jf).mp zv)
    old'.first ((entry ..).mp tip) src.1 sm'.1
  have factor {a b c} (ab : Rd_entry_d a b (j (v 14))) (ac : Rd_entry_d a c u) : Rd_entry_d b c g := by
    obtain_dep ⟨b',ab',bc⟩ := (comp.2 a c).mp ac
    exact em.1.1.1.2 a b' b ab' ab ▸ bc
  have Jv : Rd_entry_d P.J.val (v 15) (v 14) := by
    obtain_dep ⟨_,_,_,cert,shape⟩ := av
    exact shape.2.2.1 ▸ (show Rd_entry_d (v 8) (v 15) (v 14) from cert.2.2.2.2.2.2.1)
  have Jg := factor ((entry ..).mp Jv) jJ
  have ag := factor ((entry ..).mp af) root.parameter
  have kΩ : Rd_entry_d (j P.k.val) (j Ω) u := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,κu,_⟩ := root.terminal
    exact κu
  have kg := factor ((entry ..).mp kf) kΩ
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have wv := em.1.1.output_mem_of_pairMember
    (em.omega_l I Z ow (image_transitive_l j jf P.transitive) tr' src sm' ((image_member_l j ji jf).mpr wD))
  obtain_dep ⟨z₀,empty,zω⟩ := hw.1.1
  have ez := W.1.eq_of_same_members z₀ z fun x => iff_of_false (empty x) (zero x)
  have zg := gm.natural_l Z ow tr' ty sm' sy wv (j z) ((image_member_l j ji jf).mpr (ez ▸ zω))
  have kp := image_smdl_models_l j ji jf L K P.src.1 P.kpD
  have stageKP := em.native_models_l Z ow src.1 sm'.1 kp
  obtain_dep ⟨a,aD,aRead,aJ⟩ := (cl_saved_archive_move_l Z ow tr' ty sm' sy stageKP gm
    wv zg kg ag Jg rg).mpr saved
  obtain_dep ⟨b,hb⟩ := Classical.axiomOfChoice fun i => (jf (v 12) (a i)).mp (aD i)
  have mv : (fun i => j (b i)) = a := funext fun i => (hb i).2
  have oldCert := (cl_limit_record_image_l K L j ji jf).mpr (mv.symm ▸ aRead)
  have oldIdeal : b 18 = v 15 := ji ((congrFun mv 18).trans aJ)
  have trace : Co_ns_trace0_d (v 15) (v 12) U.J.val := by
    obtain_dep ⟨_,_,_,cert,_⟩ := av
    exact vj ▸ (show Co_ns_trace0_d (v 15) (v 12) (v 18) from cert.2.2.2.2.2.2.2.2)
  have rs := cl_saved_strength_l W wf hw R₀ U (own 12) tr trace cnt
    ⟨b,fun i => (hb i).1,oldCert,oldIdeal⟩
  exact gen.upward s r gs ((ord.carrier r).mpr ⟨R₀⟩) ((ord.edges r s R₀ U).mpr (.inr rs))

/-- 整族末档案随根腿运输。若真实标记行读回条件资格，同一标记也给出吸收。 -/
theorem Co_generic_root_d.absorb_family_l
    (j : N.Domain → M.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, M.mem y (j a) ↔ ∃ b, N.mem b a ∧ j b = y)
    {ω Ω z p X B R : N.Domain} (wf : WellFounded N.mem) (hw : N.IsOmega ω) (ow : M.IsOmega (j ω))
    (zero : ∀ t, ¬ N.mem t z)
    {G : N.Domain → Prop} (ord : Co_pmax_poset_d W ω Ω z B R) (gen : Generic_d N B R B G)
    {A T Q F H u Y X' : M.Domain}
    (P : Co_pmax_condition_d W ω Ω z p) (root : Co_generic_root_d W Z j G A P T Q F H u Y)
    (edge : Rd_entry_d (j X) X' u)
    (family : ∀ r, N.mem r X → Kh_counted_in_d P.D ω r ∧ Cl_saved_archive_d P.D ω z P.k.val P.a.val P.J.val r)
    (qualify : ∀ s (_U : Co_pmax_condition_d W ω Ω z s) (v : Fin 19 → N.Domain),
      Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val s v →
      ∀ r X₀, Rd_entry_d X X₀ (v 14) → N.mem r X₀ → Kh_counted_in_d (v 12) ω r →
        Nonempty (Co_pmax_condition_d W ω Ω z r)) :
    ∀ x, M.mem x X' → ∃ r, j r = x ∧ G r := by
  obtain_dep ⟨_,_,_,_,d,V,C,_,_,_,ty,sy,cone,_,zu,ku,_,_,_⟩ := root.terminal
  let src := image_smem_l j ji jf L K P.src
  have tr := image_transitive_l j jf P.transitive
  have kp := image_smdl_models_l j ji jf L K P.src.1 P.kpD
  have fm := cone.elementary _ _ _ _ _ zu root.history.first src.1
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have ww := (image_member_l j ji jf).mpr wD
  obtain_dep ⟨z₀,empty,zω⟩ := hw.1.1
  have ez := W.1.eq_of_same_members z₀ z fun x => iff_of_false (empty x) (zero x)
  have zz := fm.natural_l Z ow tr ty src sy ww (j z) ((image_member_l j ji jf).mpr (ez ▸ zω))
  obtain_dep ⟨J',_,jJ⟩ := fm.1.1.2.2 (j P.J.val) ((image_member_l j ji jf).mpr P.J.property)
  have srcFamily : ∀ r, M.mem r (j X) → Kh_counted_in_d (j P.D) (j ω) r ∧
      Cl_saved_archive_d (j P.D) (j ω) (j z) (j P.k.val) (j P.a.val) (j P.J.val) r := by
    intro r hr
    obtain ⟨s,sX,rfl⟩ := (jf X r).mp hr
    obtain_dep ⟨cnt,v,own,record,last⟩ := family s sX
    exact ⟨(kh_counted_image_l W.1 Z.1 j ji jf).mp cnt,
      fun i => j (v i),fun i => (image_member_l j ji jf).mpr (own i),
      (cl_limit_record_image_l K L j ji jf).mp record,congrArg j last⟩
  have new := (cl_saved_family_move_l Z ow tr ty src sy kp fm ww zz ku root.parameter jJ edge).mp srcFamily
  intro x xX
  obtain_dep ⟨cnt,record⟩ := new x xX
  obtain_dep ⟨s,gs,U,lt,v,av,r,X₀,eq,hr,hX,cnt₀,b,S,g,trY,smY,gm,comp,rg⟩ :=
    Co_generic_root_d.capture_hc_l Z W j ji jf wf hw ow zero P root edge xX cnt
  obtain ⟨R₀⟩ := qualify s U v av r X₀ hX hr cnt₀
  subst x
  exact ⟨r,rfl,co_absorb_archive_l W Z j ji jf wf hw ow zero ord gen P R₀ root gs U av cnt₀ trY smY gm comp rg jJ record⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_GenericAbsorption
