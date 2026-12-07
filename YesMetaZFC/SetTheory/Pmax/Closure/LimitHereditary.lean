import YesMetaZFC.SetTheory.Pmax.Closure.LimitCriticalCut
import YesMetaZFC.SetTheory.Pmax.Closure.HereditaryCore

/-! # 从极限临界初段解码原始极限行的内部 HC -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- KP 中的恒等图已足以证明自然数的 Hartogs 高度严格超过自然数集。 -/
theorem cl_omega_below_hartogs_l (kp : M.Models KP) {ω k : M.Domain}
    (hw : M.IsOmega ω) (height : M.IsHartogsNumber (kp_pair_l kp) k ω) : M.mem ω k := by
  let φ : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq .newest (.bound 1),delta0 := deltaₛ .atom ..}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sat x y : φ.toBinarySchema.denote ρ x y ↔ y = x := readₛ Formula.satisfies_extensionalEq_iff_eq kp.1 ..
  obtain_dep ⟨f,fn,read⟩ := co_bounded_graph_l kp φ ρ (A := ω) (B := ω)
    (fun x hx => ⟨x,hx,(sat x x).mpr rfl⟩)
    (fun x _ y t xy xt => ((sat x y).mp xy).trans ((sat x t).mp xt).symm)
  exact (height.2 ω (hw.isOrdinal kp)).mpr ⟨f,fn0_function_l kp fn,fun x y t xt yt =>
    ((sat x t).mp ((read x t).mp xt).2).symm.trans ((sat y t).mp ((read y t).mp yt).2)⟩

/-- 同一实际极限锥的初等腿搬运内部可数秩断言。
    精确临界初段的良基性足以一次坍塌原始极限行的整个内部 HC。 -/
theorem cl_simultaneous_limit_hc_l {ω α T Q G H : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (diag : It_diagram_d I ω α T Q G)
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (dom : M.IsDomainOf I α H)
    (theory : ∀ i c k, Rd_entry_d i c Q → Rd_entry_d i k H →
      ∃ W S, ∃ src : Smem_d I c W S, M.TransitiveSet W ∧
        ∃ kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP,
          let N := smdl_structure_l I (R := S) src.1.2.1
          Sep_schema_d N ∧ ∃ wW : M.mem ω W, ∃ kW : M.mem k W,
            N.IsOmega ⟨ω,wW⟩ ∧ N.IsHartogsNumber (kp_pair_l kp) ⟨k,kW⟩ ⟨ω,wW⟩)
    (move : ∀ i l g k h, It_map_d G i l g → Rd_entry_d i k H → Rd_entry_d l h H → Rd_entry_d k h g)
    (fix : ∀ i l g k, It_map_d G i l g → Rd_entry_d i k H →
      ∀ x, M.mem x k → Rd_entry_d x x g) :
    ∃ L A p S U q c X R P m B Θ e, ∃ cone : It_cone_d I ω α Q G c X R P,
      It_system_d α L Q G A p S U ∧ Di_limit_d A p S U q X R ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i α ∧ It_project_d q i f) ∧
      M.mem m X ∧ (∀ i k f, Rd_entry_d i k H → Rd_entry_d i f P → Rd_entry_d k m f) ∧
      (∀ x, M.mem x B ↔ M.mem x X ∧ Rd_entry_d x m R) ∧ Cl_initial_d B X R ∧
      (∀ t, M.mem t Θ ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem t k) ∧ M.IsOrdinal Θ ∧ Wc_iso_d B R Θ e ∧
      (∀ x t, Rd_entry_d x t e ↔
        ∃ i f k, Rd_entry_d i f P ∧ Rd_entry_d i k H ∧ M.mem t k ∧ Rd_entry_d t x f) ∧
      let N := smdl_structure_l I (R := R) cone.model.2.1
      N.Models KP ∧ ∃ w : N.Domain, N.IsOmega w ∧ Rd_entry_d w.val ω e ∧
        ∃ D Y ε, Cl_hc_core_d Z cone.model.2.1 w D Y ε := by
  have src i c (ic : Rd_entry_d i c Q) : ∃ W S, M.TransitiveSet W ∧ Smem_d I c W S := by
    obtain_dep ⟨k,ik⟩ := (dom i).mp ((diag.model_domain i).mpr ⟨c,ic⟩)
    obtain_dep ⟨W,S,sm,tr,_⟩ := theory i c k ic ik
    exact ⟨W,S,tr,sm⟩
  have height i k c W S (ik : Rd_entry_d i k H) (ic : Rd_entry_d i c Q) (sm : Smem_d I c W S) :
      M.IsOrdinal k ∧ M.mem k W := by
    obtain_dep ⟨Y,V,old,tr,kp,_,_,ky,_,nk⟩ := theory i c k ic ik
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I old.1 sm.1
    exact ⟨(cl_inside_ordinal_l Z old tr kp ⟨k,ky⟩).mp nk.1,ky⟩
  obtain_dep ⟨L,A,p,S,U,q,c,X,R,P,m,B,Θ,e,sys,raw,cone,read,mx,mark,below,initial,bound,ord,iso,cut⟩ :=
    cl_simultaneous_limit_cut_l Z hw lim diag lin src dom height move fix
  obtain_dep ⟨i,hi⟩ := lim.2.1
  obtain_dep ⟨k,ik⟩ := (dom i).mp hi
  obtain_dep ⟨d,id⟩ := (diag.model_domain i).mp hi
  obtain_dep ⟨W,V,src,tr,kp,sep,wW,kW,nw,nk⟩ := theory i d k id ik
  obtain ⟨f,if₀⟩ := (cone.domain i).mp hi
  have em := cone.elementary i f d W V if₀ id src.1
  let W₀ := smdl_structure_l I (R := V) src.1.2.1
  let N := smdl_structure_l I (R := R) cone.model.2.1
  have kp' := em.native_models_l Z hw src.1 cone.model kp
  have wf₀ : WellFounded W₀.mem := Subrelation.wf (fun h => (smem_member_l I src.1 src.2 _ _).mp h)
    (InvImage.wf (Subtype.val : W₀.Domain → M.Domain) wf)
  have ranks := cl_hc_ranks_l kp sep wf₀ nw nk
  obtain_dep ⟨w,wx,ww⟩ := em.1.1.2.2 ω wW
  let w' : N.Domain := ⟨w,wx⟩
  let m' : N.Domain := ⟨m,mx⟩
  let ρ : Env W₀ 2 := ⟨Fin.cases ⟨ω,wW⟩ (fun _ => ⟨k,kW⟩),fun _ => ⟨ω,wW⟩⟩
  let η : Env N 2 := ⟨Fin.cases w' (fun _ => m'),fun _ => w'⟩
  have transfer (φ : Formula 1 2) (cl : φ.FreeClosed) :=
    smap_source_l I Z hw src.1 cone.model em φ cl ρ η (Fin.cases ww (fun _ => mark i k f ik if₀))
  have after := (cl_hc_ranks_sat_l kp' η (.bound 0) (.bound 1)).mp
    ((transfer (cl_hc_ranks_m (.bound 0) (.bound 1)) (cl_hc_ranks_m_freeClosed _ _ rfl rfl)).mp
      ((cl_hc_ranks_sat_l kp ρ (.bound 0) (.bound 1)).mpr ranks))
  have nw' := (Formula.satisfies_isOmega_iff η (.bound 0)).mp
    ((transfer (Formula.isOmega (.bound 0)) (Formula.isOmega_freeClosed _ rfl)).mp
      ((Formula.satisfies_isOmega_iff ρ (.bound 0)).mpr nw))
  have wκ := (smem_member_l I src.1 src.2 ⟨ω,wW⟩ ⟨k,kW⟩).mp (cl_omega_below_hartogs_l kp nw nk)
  have wE := (cut w ω).mpr ⟨i,f,k,if₀,ik,wκ,ww⟩
  have well := il_relation_external_wf_l Z wf (iso.well_founded_l K)
  obtain_dep ⟨D,Y,ε,core⟩ := cl_hc_core_l Z cone.model.2.1 kp'.1 w' (fun A trA hc => by
    obtain_dep ⟨θ,th,F,h⟩ := after A trA hc
    exact cl_hc_rank_collapse_l Z cone.model.2.1 below initial well kp'.1 A θ F trA th h)
  exact_pack ⟨L,A,p,S,U,q,c,X,R,P,m,B,Θ,e,cone,sys,raw,read,mx,mark,below,initial,bound,ord,iso,
    cut,kp',w',nw',wE,D,Y,ε,core⟩

end YesMetaZFC.SetTheory.Pmax
