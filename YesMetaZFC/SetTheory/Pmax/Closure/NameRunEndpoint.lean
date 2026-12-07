import YesMetaZFC.SetTheory.Pmax.Closure.NameRunPrefinal

/-! # 全长名称运行的普通末腿与参数并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 任意旧根的全长普通迭代有实际传递末行。末腿将原高度送到 κ，
    其参数像逐成员等于整个原下降链的参数并。 -/
theorem Co_prepared_q_d.name_run_endpoint_l {ω Ω A z X p₀ u x E : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω)
    {z' C i p : W[Q.src,Q.R].Domain} (ez : z'.val = z)
    (cs : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C Q.k)
    (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E)
    (ip : Rd_entry_d i p C) (P : Co_pmax_condition_d Z ω Ω z p.val) :
    ∃ T₀ N₀ G₀ H : W[Q.src,Q.R].Domain, ∃ α T N G d Y S L j b,
      Co_trans_history_d Z ω z P.c P.k.val P.J.val Q.k.val T₀.val N₀.val G₀.val H.val ∧
      It_order_d Q.k T₀ ∧
      (∀ t s, W[Q.src,Q.R].mem s Q.k → W[Q.src,Q.R].mem t s → Rd_entry_d t s T₀) ∧
      (∀ t d Y S, Rd_entry_d t d N₀.val → Smem_d I d Y S → Kh_counted_in_d Q.D ω Y) ∧
      M.SuccessorOf α Q.k.val ∧ Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H.val ∧
      Rd_entry_d Q.k.val d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧
      It_cone_d I ω Q.k.val N₀.val G₀.val d Y S L ∧
      (∀ t f, M.mem t Q.k.val → (It_map_d G t Q.k.val f ↔ Rd_entry_d t f L)) ∧
      (∀ t, M.mem t Q.k.val → Co_history_stage_same_d t N₀.val N G₀.val G H.val H.val) ∧
      It_map_d G z Q.k.val j ∧ Rd_entry_d P.k.val Q.k.val j ∧ Rd_entry_d P.a.val b j ∧
      (∀ y, M.mem y b ↔ ∃ l q, Rd_entry_d l q C.val ∧
        ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem y R.a.val) ∧
      (∀ l q, M.mem i.val l → Rd_entry_d l q C.val → ∀ v,
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
        ∀ t, M.mem t (v 1) → Co_history_stage_same_d t (v 3) N (v 4) G (v 5) H.val) ∧
      ∀ l q, M.mem i.val l → Rd_entry_d l q C.val →
        ∀ (R : Co_pmax_condition_d Z ω Ω z q) v,
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
        Rd_entry_d R.k.val (v 11) N ∧ It_map_d G z R.k.val (v 14) ∧
        ∃ f, It_map_d G R.k.val Q.k.val f ∧ Rd_entry_d R.a.val b f ∧
          ∀ x, M.mem x R.k.val → Rd_entry_d x x f := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  let η : Env W 1 := ⟨fun _ => Q.k,fun _ => Q.k⟩
  have limK : M.IsLimitOrdinal Q.k.val := (KP.limit0_sat_l K (image_env_l e η) .newest).mp
    ((smem_delta_image_l I Q.src Q.transitive (KP.limit0_delta_l _) η).mp
      ((KP.limit0_sat_l k η .newest).mpr lim))
  have κΩ := co_critical_countable_l Z hΩ Q.transitive Q.count limK.1 Q.k.property
  obtain_dep ⟨T₀,N₀,G₀,H,h₀,order,lin,cofinal,preserve,counted⟩ := Q.name_run_prefinal_l CM wf hw zero ez cs view ip P
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨α,T,N,G,d,Y,S,L,j,len,h,tip,ty,sy,cone,zj,kj,legs,keep⟩ :=
    cl_history_prefix_endpoint_l CM hw zero hΩ.1 (.inr κΩ) limK P.iterable root h₀ cofinal
  have im := h.diagram.elementary z Q.k.val j P.c P.D P.R d Y S zj h.first tip P.src.1 sy.1
  obtain_dep ⟨b,_,pb⟩ := im.1.1.2.2 P.a.val P.a.property
  have sub := (im.subset_l Z hw P.transitive ty P.src sy pb kj).mp (cl_condition_parameter_subset_l Z P)
  have tail {l q} (il : M.mem i.val l) (lq : Rd_entry_d l q C.val)
      (R : Co_pmax_condition_d Z ω Ω z q) {v : Fin 19 → M.Domain}
      (vR : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v) :
      ∃ S f, Rd_entry_d R.k.val (v 11) N ∧ It_map_d G z R.k.val (v 14) ∧
        Smem_d I (v 11) (v 12) S ∧ M.TransitiveSet (v 12) ∧
        It_map_d G R.k.val Q.k.val f ∧ Smap_d I ω (v 11) d (v 12) Y f ∧ Rd_entry_d R.a.val b f ∧
        ∀ x, M.mem x R.k.val → Rd_entry_d x x f := by
    obtain_dep ⟨_,_,_,_,old,last,atR,tr,src,zv,kv,ac⟩ := cl_chain_archive_read_l Z hw P R root vR
    obtain_dep ⟨bd,read⟩ := preserve l q il lq v vR
    have rk := bd R.k.val last.predecessor_mem
    have early := read R.k.val last.predecessor_mem
    have now := keep R.k.val rk
    have endR := (now.model _).mp ((early.model _).mp atR)
    have zr := old.diagram.order.forward _ _ (old.diagram.map_bound_l Z zv)
    have zR := (now.arrows z zr _).mp ((early.arrows z zr _).mp zv)
    obtain_dep ⟨f,rf⟩ := h.leg_l Z len.predecessor_mem (.inr rk)
    have em := h.diagram.elementary _ _ f (v 11) (v 12) (v 13) d Y S rf endR tip src.1 sy.1
    have rm := old.diagram.elementary _ _ (v 14) P.c P.D P.R (v 11) (v 12) (v 13) zv old.first atR P.src.1 src.1
    obtain_dep ⟨b',_,ab⟩ := em.1.1.2.2 R.a.val (rm.1.1.output_mem_of_pairMember ac)
    have eq := im.1.1.1.2 _ _ _ (h.diagram.comp _ _ _ _ _ _ zR rf zj _ _ _ ac ab) pb
    exact_pack ⟨v 13,f,endR,zR,src,tr,rf,em,eq ▸ ab,
      co_history_tail_fixed_l Z wf hw zero h.diagram h.linear h.steps h.limits
        (fun _ _ ht => h.model_l Z ht) root h.first endR src tr zR kv Q.k.val len.predecessor_mem (.inr rk) f rf⟩
  have first := (rd i p C).mp ip
  have ik : M.mem i.val Q.k.val := (view.conditions.2 i.val).mpr ⟨p.val,first⟩
  have trace {l q} (il : M.mem i.val l) (lq : Rd_entry_d l q C.val)
      (R : Co_pmax_condition_d Z ω Ω z q) {x} (xr : M.mem x R.k.val) :
      M.mem x b ↔ M.mem x R.a.val := by
    obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict il first lq P R)
    obtain_dep ⟨V,f,_,_,sm,_,_,map,ab,fix⟩ := tail il lq R vR
    exact (Smap_d.member_l I Z hw sm sy map (fix x xr) ab).symm
  have params y : M.mem y b ↔ ∃ l q, Rd_entry_d l q C.val ∧
      ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem y R.a.val := by
    constructor
    · intro yb
      obtain_dep ⟨l,q,il,_,lq,R,yr⟩ := view.later_l Z limK ik (sub y yb)
      exact ⟨l,q,lq,R,(trace il lq R yr).mp yb⟩
    · rintro ⟨l,q,lq,R,yr⟩
      have lk := (view.conditions.2 l).mpr ⟨q,lq⟩
      obtain_dep ⟨m,r,im,lm,mr,S,_⟩ := view.later_l Z limK ik lk
      have rs := view.strict lm lq mr R S
      have yk := cl_condition_parameter_subset_l Z R y yr
      have ys := (cl_condition_height_l Z S).2.2.1.transitive R.k.val (co_strength_height_strict_l Z R S rs) y yk
      exact (trace im mr S ys).mpr ((cl_strength_parameter_trace_l CM wf hw zero R S rs y yk).mp yr)
  refine_pack ⟨T₀,N₀,G₀,H,α,T,N,G,d,Y,S,L,j,b,h₀,order,lin,counted,len,h,tip,ty,sy,cone,legs,keep,zj,kj,pb,params,?_,?_⟩
  · intro l q il lq v vR t tv
    obtain_dep ⟨bounded,read⟩ := preserve l q il lq v vR
    have old := read t tv
    have new := keep t (bounded t tv)
    exact ⟨fun d => (old.model d).trans (new.model d),fun a at' f => (old.arrows a at' f).trans (new.arrows a at' f),
      fun F => (old.filter F).trans (new.filter F)⟩
  · intro l q il lq R v vR
    obtain_dep ⟨_,f,endR,zR,_,_,rf,_,ab,fix⟩ := tail il lq R vR
    exact_pack ⟨endR,zR,f,rf,ab,fix⟩

end YesMetaZFC.SetTheory.Pmax
