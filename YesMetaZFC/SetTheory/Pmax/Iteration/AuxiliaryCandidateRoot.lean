import YesMetaZFC.SetTheory.Pmax.Hull.CandidateRoot
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryWindowParameters
import YesMetaZFC.Model.SetTheory.Internal.RealTrace

/-! # 弱地面四参数根的实际闭性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l K

/-- 正则遗传截面在母背景中具有完整内部分离及各序数上的统一化。 -/
noncomputable def Il_section_theory_d (Z₀ : M.Models ZF) (ω : M.Domain) {d N S : M.Domain}
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) d N S)
    (kp : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z₀)) (R := S) src.1.2.1).Models KP) : Prop :=
  let J := kp_pair_l (ZF.modelsKP Z₀)
  let L := smdl_structure_l J (R := S) src.1.2.1
  ∀ w χ D : L.Domain, L.IsOmega w → L.mem w χ → L.IsRegularCardinal (kp_pair_l kp) χ →
    H_d (kp_pair_l kp) χ D → M.TransitiveSet D.val → ∀ {a R} (cut : Smem_d J a D.val R),
      (smdl_structure_l J (R := R) cut.1.2.1).Models KP ∧ Sc_theory_d J ω D.val R ∧
      ∀ κ, M.mem κ D.val → M.IsOrdinal κ → Sc_uniform_d J ω D.val R κ

/-- 用局部理论直接读取实际种子的原根。 -/
theorem il_window_candidate_root_l {ω N d S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP) (theory : Il_section_theory_d Z ω src kp)
    {γ χ η J : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    {s : Fin 10 → (smdl_structure_l I (R := S) src.1.2.1).Domain} (seed : Il_window_seed_d kp γ χ η J s)
    (root : Smem_d (kp_pair_l kp) (s 9) (s 7) (s 8)) :
    ∃ cut : Smem_d I (s 9).val (s 7).val (s 8).val,
      (smdl_structure_l I (R := (s 8).val) cut.1.2.1).Models KP ∧
      Sc_theory_d I (s 0).val (s 7).val (s 8).val ∧ Sc_uniform_d I (s 0).val (s 7).val (s 8).val (s 5).val := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src trN
  have wfL : WellFounded L.mem := Subrelation.wf (fun h => (image_member_l e ei full).mpr h) (InvImage.wf e wf)
  obtain_dep ⟨_,reg,wχ,_,_,hw₀,_,_,oκ,_,_,_,_,hered,tr,kX,_,_,_,_⟩ := seed
  have hw' := il_aux_omega_image_l kp wfL Z.1 e ei full hw₀
  have eq : (s 0).val = ω := Z.1.eq_of_same_members _ _ fun x => ⟨hw'.2 ω hw.1 x,hw.2 _ hw'.1 x⟩
  let cut := image_smem_l e ei full kp K root
  obtain_dep ⟨kD,th,un⟩ := theory (s 0) χ (s 7) hw₀ wχ reg hered (image_transitive_l e full tr) cut
  have ord := image_ordinal_l e ei full kp.1 (fun _ => KP.mem_minimal_exists_d K) oκ
  exact ⟨cut,kD,eq.symm ▸ th,eq.symm ▸ un _ ((image_member_l e ei full).mpr kX) ord⟩

/-- 较早大行中尾史的规范种子，使用的根恰是原候选根沿大行箭头的实际像。 -/
theorem il_window_candidate_image_l {ω B b R N d S j χ X κ e T : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (bt : M.TransitiveSet B) (nt : M.TransitiveSet N)
    (src : Smem_d I b B R) (dst : Smem_d I d N S) (map : Smap_d I ω b d B N j)
    (old : Mh_hereditary_d Z src χ X) (trX : M.TransitiveSet X) (kX : M.mem κ X)
    (root : Smem_d I e X T) (kc : (smdl_structure_l I (R := T) root.1.2.1).Models KP)
    (th : Sc_theory_d I ω X T) (un : Sc_uniform_d I ω X T κ)
    (kn : (smdl_structure_l I (R := S) dst.1.2.1).Models KP)
    {δ χ' ζ J' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    {s : Fin 10 → (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (seed : Il_window_seed_d kn δ χ' ζ J' s) (χj : Rd_entry_d χ χ'.val j)
    (κj : Rd_entry_d κ (s 5).val j) :
    ∃ f, ∃ target : Smem_d I (s 9).val (s 7).val (s 8).val,
      Smap_d I ω e (s 9).val X (s 7).val f ∧ Rd_entry_d κ (s 5).val f ∧
      (smdl_structure_l I (R := (s 8).val) target.1.2.1).Models KP ∧
      Sc_theory_d I (s 0).val (s 7).val (s 8).val ∧ Sc_uniform_d I (s 0).val (s 7).val (s 8).val (s 5).val := by
  let L := smdl_structure_l I (R := S) dst.1.2.1
  obtain_dep ⟨_,_,_,_,_,wL,_,_,_,_,_,_,_,hH,_,_,_,_,sm,_⟩ := seed
  let ρ : Env L 2 := ⟨Fin.cases χ' (fun _ => s 7),fun _ => χ'⟩
  have native : Mh_hereditary_d Z dst χ'.val (s 7).val :=
    ⟨χ'.property,(s 7).property,(h_sat_l (kp_pair_l kn) kn.1 ρ (.bound 0) (.bound 1)).mpr hH⟩
  have xB : M.mem X B := old.elim fun _ ⟨h,_⟩ => h
  obtain_dep ⟨Y,_,xy⟩ := map.1.1.2.2 X xB
  have same := mh_hereditary_unique_l Z dst kn (mh_hereditary_image_l Z hw src dst map χj xy old) native
  subst Y
  obtain_dep ⟨_,_,_,c,U,f,model,arrow,point,kp,closed,uniform⟩ :=
    mh_candidate_root_image_l Z wf hw bt nt src dst map χj xy κj old trX kX root kc th un
  have full := smem_full_l I dst nt
  have inj : Function.Injective (fun x : L.Domain => x.val) := fun _ _ h => Subtype.ext h
  have expected := image_smem_l (fun x : L.Domain => x.val) inj full kn K sm
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 model expected
  have wfL : WellFounded L.mem := Subrelation.wf (fun h => (smem_member_l I dst.1 dst.2 _ _).mp h)
    (InvImage.wf Subtype.val wf)
  have w := il_aux_omega_image_l kn wfL Z.1 Subtype.val inj full wL
  have eq : ω = (s 0).val := Z.1.eq_of_same_members _ _ fun x => ⟨hw.2 _ w.1 x,w.2 ω hw.1 x⟩
  exact_pack ⟨f,model,arrow,point,kp,eq ▸ closed,eq ▸ uniform⟩

end YesMetaZFC.SetTheory.Pmax
