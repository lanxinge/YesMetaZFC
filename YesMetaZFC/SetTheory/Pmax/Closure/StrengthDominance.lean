import YesMetaZFC.SetTheory.Pmax.Closure.HistoryDominance
import YesMetaZFC.SetTheory.Pmax.Closure.CountableUnion
import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalCut
import YesMetaZFC.SetTheory.Pmax.Closure.ClubMeasure
import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryLength

/-! # 实际严格加强内的满射和规范函数支配 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
section
variable (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

/-- 由指定原历史的早期可数行覆盖整个末端序数高度。
    满射、规范函数和所有逐函数支配 club 都在实际加强模型内。 -/
theorem cl_history_canonical_cut_l
    {ω Ω z p P₀ α T N G H l b W V j c E R : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p)
    (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    (hist : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H)
    (hα : M.SuccessorOf α l) (lb : Rd_entry_d l b N)
    (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κl : Rd_entry_d P.k.val l j)
    (src : Smem_d I c E R) (tr : M.TransitiveSet E)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (lE : M.mem l E) (ωE : M.mem ω E) (wE : M.mem W E) (jE : M.mem j E) (gE : M.mem G E)
    (own : ∀ i d Y S f, Rd_entry_d i d N → M.TransitiveSet Y → Smem_d I d Y S →
      It_map_d G i l f → M.mem Y E ∧ M.mem f E)
    (count : ∀ i d Y S, M.mem i l → Rd_entry_d i d N → Smdl_d I d Y S →
      ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f Y ω) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    Sep_schema_d L →
    (∀ A, ∃ η f, L.IsOrdinal η ∧ L.IsSetBijectionFromTo (kp_pair_l K) f η A) →
    L.IsOmega ⟨ω,ωE⟩ → L.IsHartogsNumber (kp_pair_l K) ⟨l,lE⟩ ⟨ω,ωE⟩ →
    ∃ β π g, (∀ y, M.mem y β ↔ M.mem y W ∧ M.IsOrdinal y) ∧ Cl_canonical_cut_d Z E l β π g ∧
      ∀ h, M.mem h W → Fn0_d l l h →
        ∃ C, M.mem C E ∧ Oc_club_d l C ∧ ∀ i, M.mem i C →
          ∃ x y, Rd_entry_d i x h ∧ Rd_entry_d i y g ∧ M.mem x y := by
  dsimp only
  intro sep choice hω hh
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : L.Domain := ⟨l,lE⟩
  let ω₀ : L.Domain := ⟨ω,ωE⟩
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have lim' := co_hartogs_omega_limit_l K hω hh
  let ρ : Env L 1 := ⟨fun _ => k,fun _ => k⟩
  have lim : M.IsLimitOrdinal l :=
    (KP.limit0_sat_l K₀ (image_env_l e ρ) .newest).mp
      ((smem_delta_image_l I src tr (KP.limit0_delta_l _) ρ).mp ((KP.limit0_sat_l K ρ .newest).mpr lim'))
  have zE := tr l lE z (lim.1.empty_mem_of_nonempty K₀ lim.2.1 zero)
  have kw : M.mem l W := (hist.diagram.elementary z l j P.c P.D P.R b W V zj hist.first lb
    P.src.1 last.1).1.1.output_mem_of_pairMember κl
  have rootE := (own z P.c P.D P.R j hist.first P.transitive P.src zj).1
  have κE := tr P.D rootE P.k.val P.k.property
  let φ : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq (.bound 1) .newest,delta0 := deltaₛ .atom ..}
  let η : Env L 0 := ⟨Fin.elim0,fun _ => ω₀⟩
  have same a b : φ.toBinarySchema.denote η a b ↔ a = b := readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain_dep ⟨f,id,read⟩ := co_bounded_graph_l K φ η (A := ω₀) (B := ω₀)
    (fun a ha => ⟨a,ha,(same a a).mpr rfl⟩)
    (fun a _ b c ab ac => ((same a b).mp ab).symm.trans ((same a c).mp ac))
  have wk : L.mem ω₀ k := (hh.2 ω₀ (hω.isOrdinal K)).mpr
    ⟨f,fn0_function_l K id,fun a b c ac bc =>
      ((same a c).mp ((read a c).mp ac).2).trans ((same b c).mp ((read b c).mp bc).2).symm⟩
  obtain_dep ⟨S,D,grid,pack⟩ := co_ad_task_index_l Z K sep e ei full (ω := ω₀) (κ := k) hω hw hh
  have sq := (oc_grid_read_l K.1 (KP.exists_pair K)).mp grid
  obtain_dep ⟨U,prod⟩ := rd_fun_exists_l K .prod k ω₀ ω₀
  have cart : L.IsCartesianProduct (kp_pair_l K) U k ω₀ := fun t => (prod t).trans
    ⟨fun ⟨a,b,ak,bw,p⟩ => ⟨a,ak,b,bw,p⟩,fun ⟨a,ak,b,bw,p⟩ => ⟨a,b,ak,bw,p⟩⟩
  obtain ⟨J,jf⟩ := co_injection_restrict_l K (X := U) (Y := S) (fun t ht => by
    obtain_dep ⟨a,ak,b,bw,p⟩ := (cart t).mp ht
    exact (sq t).mpr ⟨a,ak,b,hh.1.transitive ω₀ wk b bw,p⟩) pack
  obtain_dep ⟨β,B,F,filtration,height,_⟩ := cl_history_filtration_counted_inside_l Z hw zero root hist hα lim lb trW last
    zj κl tr src K wE jE ωE lE own count
  have kβ : L.mem k β := (mem k β).mpr ((height l).mpr ⟨kw,lim.1⟩)
  obtain_dep ⟨π,pf,onto⟩ := cl_countable_family_surjection_l K choice filtration.fn filtration.count
    filtration.cover cart jf kβ
  have fp : Fn0_d l β.val π.val :=
    fn0_of_function_l K₀ (image_function_l e ei full (fn0_function_l K pf))
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) Z.1
  have onto' : M.IsSetSurjectiveOnto I π.val l β.val := by
    intro y yβ
    let y₀ : L.Domain := ⟨y,tr β.val β.property y yβ⟩
    obtain_dep ⟨i,ik,iy⟩ := onto y₀ ((mem y₀ β).mpr yβ)
    exact ⟨i.val,(mem i k).mp ik,(entry i y₀ π).mp iy⟩
  have oβ : M.IsOrdinal β.val := KP.ordinal_of_transitive_l K₀
    (fun y yβ x xy => (height x).mpr ⟨trW y ((height y).mp yβ).1 x xy,((height y).mp yβ).2.mem xy⟩)
    (fun y yβ => ((height y).mp yβ).2)
  obtain_dep ⟨g,cut⟩ := cl_canonical_cut_row_l Z src tr K sep (w := ω₀) (k := k)
    (hω.isOrdinal K) hh β.property π.property oβ fp onto'
  obtain_dep ⟨C,cQ,club,aligned⟩ := cl_history_common_club_inside_l Z hw zero root hist hα lim lb trW last zj κl
    tr src K wE jE ωE lE π.property zE κE gE own count height fp
    (fun y hy => (onto' y hy).imp fun _ h => h.2) sep choice hω wk hh
  refine_pack ⟨β.val,π.val,g,height,cut,fun h hW hf => ?_⟩
  exact cl_history_club_dominance_l Z wf hw zero P root hist hα lim lb trW last zj κl tr src K
    lE cQ club (fun i hi => ⟨(aligned i hi).1,(aligned i hi).2.2⟩) oβ cut.function cut.rank hW hf

end

/-- 直接消费严格加强。末行沿用原历史和原理想迹，其序数高度满射随同支配证明返回。 -/
theorem co_strength_canonical_dominance_l (CM : M.Models ZFC) {ω Ω z p q : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q) :
    ∃ W J β π g, M.mem W Q.D ∧ M.TransitiveSet W ∧ Co_ns_trace0_d J W Q.J.val ∧
      (∀ y, M.mem y β ↔ M.mem y W ∧ M.IsOrdinal y) ∧
      Cl_canonical_cut_d (ZFC.models_zf_l CM) Q.D Q.k.val β π g ∧
      ∀ h, M.mem h W → Fn0_d Q.k.val Q.k.val h →
        ∃ C, M.mem C Q.D ∧ Oc_club_d Q.k.val C ∧ ∀ i, M.mem i C →
          ∃ x y, Rd_entry_d i x h ∧ Rd_entry_d i y g ∧ M.mem x y := by
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨α,T,N,G,H,B,b,W,V,j,J,hα,_,_,lb,trW,last,zj,κl,_,_,trace,_,_,_,gQ,_,_,wQ,jQ,_,count,hist,own⟩ :=
    co_strength_full_length_l CM wf hw zero P Q pq
  have ωE : M.mem ω Q.D := Eq.mp (congrArg (fun x => M.mem x Q.D) Q.omega_eq) Q.w.property
  have eq : Q.w = ⟨ω,ωE⟩ := Subtype.ext Q.omega_eq
  obtain_dep ⟨β,π,g,height,cut,dom⟩ :=
    cl_history_canonical_cut_l Z wf hw zero P root hist hα lb trW last zj κl Q.src Q.transitive Q.kpD
      Q.k.property ωE wQ jQ gQ own count (Co_zf_core_d.separates_l Q.circle.core) Q.circle.choice
      (eq ▸ Q.omega) (eq ▸ Q.height)
  exact_pack ⟨W,J,β,π,g,wQ,trW,trace,height,cut,dom⟩

/-- 实际严格加强给出的规范函数在共同商中支配原末行的全部临界长序数函数。 -/
theorem co_strength_measure_dominance_l (CM : M.Models ZFC) {ω Ω z p q X U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q)
    (sub : M.MemberSubset Q.D X) (ultra : Sf_ultra_d X Q.k.val U)
    (avoid : ∀ A, M.mem A Q.J.val → ¬ M.mem A U) :
    ∃ W J β π g, M.mem W Q.D ∧ M.TransitiveSet W ∧ Co_ns_trace0_d J W Q.J.val ∧
      (∀ y, M.mem y β ↔ M.mem y W ∧ M.IsOrdinal y) ∧
      Cl_canonical_cut_d (ZFC.models_zf_l CM) X Q.k.val β π g ∧
      ∀ h, M.mem h W → Fn0_d Q.k.val Q.k.val h → Cl_dominates_d U h g := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨W,J,β,π,g,wQ,trW,trace,height,cut,dom⟩ := co_strength_canonical_dominance_l CM wf hw zero P Q pq
  refine_pack ⟨W,J,β,π,g,wQ,trW,trace,height,cut.mono_l Z sub,fun h hW hf => ?_⟩
  obtain_dep ⟨C,cQ,club,lt⟩ := dom h hW hf
  have mem (a b : (smdl_structure_l I (R := Q.R) Q.src.1.2.1).Domain) := smem_member_l I Q.src.1 Q.src.2 a b
  have bounded : Id_bounded_d Q.k Q.J := fun a ak => (mem a Q.J).mpr (Q.bounded a.val ((mem a Q.k).mp ak))
  have lim := co_hartogs_omega_limit_l Q.kpD Q.omega Q.height
  exact ⟨C,cl_ultra_row_club_l Z Q.src Q.transitive Q.kpD lim Q.ideal.1 bounded Q.normal sub ultra avoid cQ club,lt⟩

end YesMetaZFC.SetTheory.Pmax
