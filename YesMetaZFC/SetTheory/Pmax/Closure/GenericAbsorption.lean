import YesMetaZFC.SetTheory.Pmax.Closure.GenericHCOwner
import YesMetaZFC.SetTheory.Pmax.Closure.AbsorptionArchive
import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrder
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 保存末档案的真实条件由原泛型吸收 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (W : N.Models ZF) (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "L" => ZF.modelsKP W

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
  obtain ⟨_,row⟩ := P.row_l W wf hw
  obtain ⟨own,_,_,vj,old,last,tip,tr,sm,zv,kf,af⟩ := cl_chain_archive_read_l W hw P U row av
  have src := image_smem_l j ji jf L K P.src
  have sm' := image_smem_l j ji jf L K sm
  have tr' := image_transitive_l j jf tr
  have old' := co_trans_history_image_l W Z j ji jf hw ow P.src P.kpD.1 old
  have entry := image_entry_iff_l j ji jf (KP.exists_pair L) Z.1
  have em := old'.diagram.elementary _ _ _ _ _ _ _ _ _ ((co_history_leg_iff_l W Z j ji jf).mp zv)
    old'.first ((entry ..).mp tip) src.1 sm'.1
  have factor {a b c} (ab : Rd_entry_d a b (j (v 14))) (ac : Rd_entry_d a c u) : Rd_entry_d b c g := by
    obtain ⟨b',ab',bc⟩ := (comp.2 a c).mp ac
    exact em.1.1.1.2 a b' b ab' ab ▸ bc
  have Jv : Rd_entry_d P.J.val (v 15) (v 14) := by
    obtain ⟨_,_,_,cert,shape⟩ := av
    exact shape.2.2.1 ▸ (show Rd_entry_d (v 8) (v 15) (v 14) from cert.2.2.2.2.2.2.1)
  have Jg := factor ((entry ..).mp Jv) jJ
  have ag := factor ((entry ..).mp af) root.parameter
  have kΩ : Rd_entry_d (j P.k.val) (j Ω) u := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,κu,_⟩ := root.terminal
    exact κu
  have kg := factor ((entry ..).mp kf) kΩ
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have wv := em.1.1.output_mem_of_pairMember
    (em.omega_l I Z ow (image_transitive_l j jf P.transitive) tr' src sm' ((image_member_l j ji jf).mpr wD))
  obtain ⟨z₀,empty,zω⟩ := hw.1.1
  have ez := W.1.eq_of_same_members z₀ z fun x => iff_of_false (empty x) (zero x)
  have zg := gm.natural_l Z ow tr' ty sm' sy wv (j z) ((image_member_l j ji jf).mpr (ez ▸ zω))
  have kp := image_smdl_models_l j ji jf L K P.src.1 P.kpD
  have stageKP := em.native_models_l Z ow src.1 sm'.1 kp
  obtain ⟨a,aD,aRead,aJ⟩ := (cl_saved_archive_move_l Z ow tr' ty sm' sy stageKP gm
    wv zg kg ag Jg rg).mpr saved
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice fun i => (jf (v 12) (a i)).mp (aD i)
  have mv : (fun i => j (b i)) = a := funext fun i => (hb i).2
  have oldCert := (cl_limit_record_image_l K L j ji jf).mpr (mv.symm ▸ aRead)
  have oldIdeal : b 18 = v 15 := ji ((congrFun mv 18).trans aJ)
  have trace : Co_ns_trace0_d (v 15) (v 12) U.J.val := by
    obtain ⟨_,_,_,cert,_⟩ := av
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
  obtain ⟨_,_,_,_,d,V,C,_,_,_,ty,sy,cone,_,zu,ku,_,_,_⟩ := root.terminal
  let src := image_smem_l j ji jf L K P.src
  have tr := image_transitive_l j jf P.transitive
  have kp := image_smdl_models_l j ji jf L K P.src.1 P.kpD
  have fm := cone.elementary _ _ _ _ _ zu root.history.first src.1
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have ww := (image_member_l j ji jf).mpr wD
  obtain ⟨z₀,empty,zω⟩ := hw.1.1
  have ez := W.1.eq_of_same_members z₀ z fun x => iff_of_false (empty x) (zero x)
  have zz := fm.natural_l Z ow tr ty src sy ww (j z) ((image_member_l j ji jf).mpr (ez ▸ zω))
  obtain ⟨J',_,jJ⟩ := fm.1.1.2.2 (j P.J.val) ((image_member_l j ji jf).mpr P.J.property)
  have srcFamily : ∀ r, M.mem r (j X) → Kh_counted_in_d (j P.D) (j ω) r ∧
      Cl_saved_archive_d (j P.D) (j ω) (j z) (j P.k.val) (j P.a.val) (j P.J.val) r := by
    intro r hr
    obtain ⟨s,sX,rfl⟩ := (jf X r).mp hr
    obtain ⟨cnt,v,own,record,last⟩ := family s sX
    exact ⟨(kh_counted_image_l W.1 Z.1 j ji jf).mp cnt,
      fun i => j (v i),fun i => (image_member_l j ji jf).mpr (own i),
      (cl_limit_record_image_l K L j ji jf).mp record,congrArg j last⟩
  have new := (cl_saved_family_move_l Z ow tr ty src sy kp fm ww zz ku root.parameter jJ edge).mp srcFamily
  intro x xX
  obtain ⟨cnt,record⟩ := new x xX
  obtain ⟨s,gs,U,lt,v,av,r,X₀,eq,hr,hX,cnt₀,b,S,g,trY,smY,gm,comp,rg⟩ :=
    Co_generic_root_d.capture_hc_l Z W j ji jf wf hw ow zero P root edge xX cnt
  obtain ⟨R₀⟩ := qualify s U v av r X₀ hX hr cnt₀
  subst x
  exact ⟨r,rfl,co_absorb_archive_l W Z j ji jf wf hw ow zero ord gen P R₀ root gs U av cnt₀ trY smY gm comp rg jJ record⟩

end YesMetaZFC.SetTheory.Pmax
