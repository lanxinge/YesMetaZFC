import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeFormula

/-! # 末行的内部 HC 对象回到原普通迭代行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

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
  obtain ⟨_,_,_,_,b,V,C,_,_,_,ty,sy,cone,_,zu,_,_,_,_⟩ := terminal
  obtain ⟨j,h,a₀,jh,ax₀⟩ := cone.cover x (hc.mem_l ty)
  obtain ⟨i,iB,ji⟩ := cof j ((cone.domain j).mpr ⟨h,jh⟩)
  have iΩ := sub i iB
  obtain ⟨p,jp⟩ := hist.leg_l Z iΩ (.inr ji)
  obtain ⟨g,ig⟩ := (cone.domain i).mp iΩ
  obtain ⟨a,_,ax⟩ := ((cone.toIt_embedding_d.comp_l Z hist.diagram (fun _ h => h) jp jh ig).2 _ _).mp ax₀
  obtain ⟨d,D,S,id,td,sd⟩ := hist.rows i iΩ
  obtain ⟨f,zf⟩ := hist.root_leg_l Z zero iΩ
  have fm := hist.diagram.elementary z i f c X R d D S zf hist.first id src.1 sd.1
  have gm := cone.elementary i g d D S ig id sd.1
  have um := cone.elementary z u c X R zu hist.first src.1
  have wd := fm.1.1.output_mem_of_pairMember (fm.omega_l I Z hw tr td src sd wX)
  obtain ⟨r,rc⟩ := co_hc_preimage_fixed_l Z hw td ty sd sy gm wd ax hc
  obtain ⟨P₀,hP,p₀⟩ := fm.1.1.2.2 P (um.1.1.input_mem_of_pairMember pP)
  obtain ⟨P₁,_,p₁⟩ := gm.1.1.2.2 P₀ hP
  have eq := um.1.1.1.2 P P₁ P' (cone.commute z i f u g zf zu ig P P₀ P₁ p₀ p₁) pP
  have own := (Smap_d.member_l I Z hw sd sy gm ax (eq ▸ p₁)).mpr xP
  exact ⟨i,d,D,S,f,g,P₀,b,V,iB,id,td,sd,zf,fm,gm,p₀,eq ▸ p₁,r ▸ ax,r ▸ rc,r ▸ own,ty,sy,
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
    obtain ⟨t,ht,_⟩ := (jf z x).mp hx
    exact zero t ht
  let KP₀ := ZF.modelsKP W
  let src := image_smem_l j ji jf KP₀ K P.src
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  obtain ⟨B,sub,cof,mark⟩ := root.markers
  obtain ⟨i,d,D,S,f,g,X₁,dY,V,iB,id,_,sm,zf,_,gm,xx,_,ag,hc₁,am,ty,sy,comp⟩ :=
    co_generic_hc_owner_l Z ow emp src (image_transitive_l j jf P.transitive)
      ((image_member_l j ji jf).mpr wD) root.history root.terminal sub cof edge ax hc
  obtain ⟨q,gq,U,lt,rfl⟩ := (mark i).mp iB
  obtain ⟨v,av⟩ := root.archives q U lt
  obtain ⟨_,prow⟩ := P.row_l W wf hw
  obtain ⟨_,_,_,_,old,last,tip,_,sm₀,zv,_,_⟩ := cl_chain_archive_read_l W hw P U prow av
  have keep := root.prefixes q gq U lt v av _ ((image_member_l j ji jf).mpr last.predecessor_mem)
  have entry := image_entry_iff_l j ji jf (KP.exists_pair KP₀) Z.1
  have row := (keep.model _).mp ((entry ..).mp tip)
  have eq := root.history.diagram.model_function.2 _ _ _ id row
  obtain ⟨carrier,_⟩ := smdl_unique_l I (eq ▸ sm.1) (image_smem_l j ji jf KP₀ K sm₀).1
  have order := old.diagram.order.forward _ _ (old.diagram.map_bound_l W zv)
  have arr := (keep.arrows _ (order.imp (congrArg j) (image_member_l j ji jf).mpr) _).mp
    ((co_history_leg_iff_l W Z j ji jf).mp zv)
  have ff := root.history.diagram.map_unique_l Z zf arr
  have xx' : Rd_entry_d (j X) X₁ (j (v 14)) := ff ▸ xx
  obtain ⟨t,tag,ft⟩ := xx'
  obtain ⟨s,_,rfl⟩ := (jf (v 14) t).mp ft
  obtain ⟨_,⟨X₀,rfl⟩⟩ := cl_pair_coordinates_l j jf tag
  obtain ⟨a₀,aa,rfl⟩ := (jf X₀ a).mp am
  exact ⟨q,gq,U,lt,v,av,a₀,X₀,rfl,aa,(entry ..).mpr (ff ▸ xx),
    (kh_counted_image_l W.1 Z.1 j ji jf).mpr (carrier ▸ hc₁),dY,V,g,ty,sy,eq ▸ carrier ▸ gm,ff ▸ comp,ag⟩

end YesMetaZFC.SetTheory.Pmax
