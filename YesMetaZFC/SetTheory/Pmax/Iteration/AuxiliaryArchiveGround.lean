import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryArchive
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveGround
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveCollapse
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryGroundFrame
import YesMetaZFC.Model.SetTheory.Relations.NumericKeyBound
import YesMetaZFC.Model.Forcing.Extension.WeakZFC

/-! # 实际辅助泛型中读取地面档案见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M N : Structure.{u}}

/-- 在同一个外层泛型内比较地面见证与完整档案。
    正向只要求该泛型接受见证的公共加强，反向在该滤子内找回地面条件。 -/
theorem il_aux_ground_archive_l (kp : M.Models KP) (kn : N.Models KP)
    (sep : Sep_schema_d M) (sepN : Sep_schema_d N)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (powerN : ∀ A, ∃ P, N.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {n} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → M.Domain)
    (ha : ∀ q ∈ want, M.mem (a q.2) (a A))
    {X B R : M.Domain} {U V : Nat → M.Domain}
    (hw : M.IsOmega (a ω)) (oθ : M.IsOrdinal (a θ)) (trA : M.TransitiveSet (a A))
    (θX : M.MemberSubset (a θ) X) (aX : M.MemberSubset (a A) X) (inh : ∃ x, M.mem x X)
    (grid : Nr_grid_d (a ω) U V) (pU : a P = U 1) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (U n) (a A))
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t (a ω) → M.mem p (U n) → KPair_d M r t p → M.mem r (a A))
    (space : Fseq_space_d (kp_pair_l kp) (a ω) X B) (O : Cond_order_d M B R B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {G : N.Domain → Prop} (g : Generic_d N (j B) (j R) (j B) G) :
    let W := il_weak_names_l kn wn (j B)
    let F := ext_structure_l W G
    ∃ (f : M.Domain → F.Domain) (pair : ∀ x y, ∃ p, Pair_d F p x y) (I J h D S c : F.Domain),
      (∀ x, (f x).val = ground_map_l N wn (j x)) ∧
      F.IsOmega (f (a ω)) ∧ F.MemberSubset I (f (a ω)) ∧ Wc_iso_d I J (f (a θ)) h ∧
      F.MemberSubset D (f (a ω)) ∧ Wc_iso_d D S (f (a A)) c ∧
      ((∃ q, G (j q) ∧ Check_forces_at_d B R B q (il_archive_test_m ω P θ A want) a) ↔
        Il_param_archive_d (kpair_interpretation_l F (ext_extensional_l W G) pair)
          (f (a ω)) (f (a P)) (f (a θ)) (f (a A)) (want.map (fun q => (q.1,f (a q.2))))) := by
  obtain ⟨e,k,pairE,pairF,I,J,h,D,S,c,emap,kmap,ωF,iw,rank,dw,ref,compare⟩ :=
    il_aux_archive_l kp kn sep sepN power powerN enum wf wn j ji jf
    hw oθ trA θX aX inh grid depth rows keys space O order g
  let wanted : List (Fin 22 × {x : M.Domain // M.mem x (a A)}) :=
    want.attach.map (fun q => (q.val.1,⟨a q.val.2,ha q.val q.property⟩))
  have empty : ∃ t, Name_d M B t := by
    obtain ⟨s,hs⟩ := KP.exists_empty kp
    exact ⟨s,name_empty_l M (KP.exists_pair kp) B s hs⟩
  have small := g.ground_pull_l kp kn.1 j ji jf
  have check := il_ground_archive_generic_l kp sep wf O empty ω P θ A want a hw small e emap
  have agreement := compare wanted
  have projection {T : Type (u+1)} (m : M.Domain → T) :
      wanted.map (fun q => (q.1,m q.2.val)) = want.map (fun q => (q.1,m (a q.2))) := by
    simp only [wanted,List.map_map,Function.comp_def]
    exact List.attach_map_val (l := want) (f := fun q => (q.1,m (a q.2)))
  rw [projection e,projection (fun x => k (e x)),← pU] at agreement
  exact ⟨k ∘ e,pairF,I,J,h,D,S,c,kmap,ωF,iw,rank,dw,ref,check.trans agreement⟩

/-- 每一份通过地面公式的框架都在同一个真实外层扩张中给出三层秩、
    两份实际数字副本及地面强迫与实际坏历史档案之间的双向比较。 -/
theorem il_aux_ground_budget_l (kp : M.Models KP) (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {n} (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → M.Domain) (hw : M.IsOmega (a ω))
    (s : Fin 8 → M.Domain) (frame : Il_ground_frame_d ω a s) :
    let A := s 0
    let P := s 1
    let ν := s 2
    let μ := s 3
    let θ := s 4
    let B := s 6
    let R := s 7
    ∀ {G : N.Domain → Prop}, Generic_d N (j B) (j R) (j B) G →
      let kn := ZF.modelsKP (ZFC.models_zf_l zc)
      let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
      ∃ (f : M.Domain → F.Domain) (zfc : F.Models ZFC) (V U W E S e D T k : F.Domain),
        let kf := ZF.modelsKP (ZFC.models_zf_l zfc)
        let I := kp_pair_l kf
        let good := ∃ q, G (j q) ∧ Check_forces_at_d B R B q (il_frame_test_m ω want) (il_frame_values_m a s)
        (∀ x, (f x).val = ground_map_l N wn (j x)) ∧ Function.Injective f ∧
        (∀ x y, F.mem y (f x) ↔ ∃ t, M.mem t x ∧ f t = y) ∧
        F.IsOmega (f (a ω)) ∧ F.IsCartesianProduct I (f P) (f (a ω)) (f (a ω)) ∧
        F.IsLimitOrdinal (f ν) ∧ V_d I (f ν) V ∧ F.mem (f A) V ∧ (∀ i, F.mem (f (a i)) V) ∧
        F.mem (f ν) (f μ) ∧ F.IsLimitOrdinal (f μ) ∧ V_d I (f μ) U ∧
        F.mem (f μ) (f θ) ∧ F.IsLimitOrdinal (f θ) ∧ V_d I (f θ) W ∧ F.MemberSubset (f A) W ∧
        F.MemberSubset E (f (a ω)) ∧ Wc_iso_d E S (f θ) e ∧
        F.MemberSubset D (f (a ω)) ∧ Wc_iso_d D T (f A) k ∧
        (good ↔ Il_param_archive_d I (f (a ω)) (f P) (f θ) (f A) (want.map (fun q => (q.1,f (a q.2))))) ∧
        (good → ∃ (C p : F.Domain) (b : Fin 22 → F.Domain),
          F.TransitiveSet C ∧ F.MemberSubset (f A) C ∧ F.mem p C ∧ (∀ i, F.mem (b i) C) ∧
          Rt_tuple_d b p ∧ Il_bad_cols_d kf b ∧ ∀ q ∈ want, b q.1 = f (a q.2)) := by
  dsimp only
  intro G g
  let A := s 0
  let P := s 1
  let θ := s 4
  let X := s 5
  let B := s 6
  let R := s 7
  let Z := ZFC.models_zf_l zc
  let kn := ZF.modelsKP Z
  obtain ⟨collapse,budget,tower,aA⟩ := frame
  obtain ⟨space,O,order⟩ := il_aux_collapse_order_l kp collapse
  obtain ⟨U,V,grid⟩ := nr_grid_exists_l kp (a ω)
  obtain ⟨_,bounds⟩ := grid.key_bound_l tower
  have pEq : U 1 = P := kp.1.eq_of_same_members _ _
    (fun p => (grid.square_l p).trans (collapse.2.1 p).symm)
  have tx x (hx : M.mem x θ) := (collapse.2.2.1 x).mpr (.inl hx)
  have ax x (hx : M.mem x A) := (collapse.2.2.1 x).mpr (.inr hx)
  have nonempty : ∃ x, M.mem x X := ⟨a ω,ax (a ω) (aA ω)⟩
  let v := il_frame_values_m a s
  let w := il_frame_slots_m want
  have vω : v (ω.castAdd 3) = a ω := Fin.addCases_left ω
  have vP' : v ((0 : Fin 3).natAdd n) = P := Fin.addCases_right 0
  have vP : v ((0 : Fin 3).natAdd n) = U 1 := vP'.trans pEq.symm
  have vA : v ((1 : Fin 3).natAdd n) = A := Fin.addCases_right 1
  have vθ : v ((2 : Fin 3).natAdd n) = θ := Fin.addCases_right 2
  have typed : ∀ q ∈ w, M.mem (v q.2) (v ((1 : Fin 3).natAdd n)) := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    rw [vA,show v (p.2.castAdd 3) = a p.2 from Fin.addCases_left p.2]
    exact aA p.2
  have h := il_aux_ground_archive_l kp kn sep (ZF.separates_l Z) power (ZF.exists_powerSet Z) enum wf wn j ji jf
    (ω.castAdd 3) ((0 : Fin 3).natAdd n) ((2 : Fin 3).natAdd n) ((1 : Fin 3).natAdd n) w v typed
    (vω.symm ▸ hw) (vθ.symm ▸ budget.2.2.2.2.2.1) (vA.symm ▸ collapse.1)
    (vθ.symm ▸ tx) (vA.symm ▸ ax) nonempty
    (vω.symm ▸ grid) vP il_archive_key_depth_l (fun m hm => vA.symm ▸ (bounds m hm).1)
    (fun m hm t p r ht hp c => vA.symm ▸ (bounds m hm).2.2 t p r (vω ▸ ht) (.inl hp) c)
    (vω.symm ▸ space) O order g
  obtain ⟨f,pair,E,S,e,D,T,k,fmap,hwF,ew,copy,dw,ref,eq⟩ := h
  have empty : ∃ s, Name_d N (j B) s := by
    obtain ⟨z,hz⟩ := KP.exists_empty kn
    exact ⟨z,name_empty_l N (KP.exists_pair kn) (j B) z hz⟩
  have zfc := val_extension_zfc_l (image_cond_order_l kp kn.1 j ji jf O) zc wn empty g
  let ZF' := ZFC.models_zf_l zfc
  let K := ZF.modelsKP ZF'
  let I := kp_pair_l K
  let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
  have fi : Function.Injective f := fun x y xy => ji (ground_map_injective_l N wn kn.1
    ((fmap x).symm.trans ((congrArg (fun t : F.Domain => t.val) xy).trans (fmap y))))
  have full x (y : F.Domain) : F.mem y (f x) ↔ ∃ t, M.mem t x ∧ f t = y := by
    change y.val ∈ (f x).val ↔ _
    rw [fmap]
    constructor
    · intro hy
      obtain ⟨s,sx,sy⟩ := (ground_map_full_l N wn (j x) y.val).mp hy
      obtain ⟨t,tx,rfl⟩ := (jf x s).mp sx
      exact ⟨t,tx,Subtype.ext ((fmap t).trans sy)⟩
    · rintro ⟨t,tx,rfl⟩
      exact (ground_map_full_l N wn (j x) (f t).val).mpr
        ⟨j t,(jf x (j t)).mpr ⟨t,tx,rfl⟩,(fmap t).symm⟩
  obtain ⟨V,U',W,lim,rV,aV,lt,lim',rU,lt',lim'',rW,aW⟩ :=
    il_archive_budget_image_l kp ZF' wf f fi full budget
  have all i : F.mem (f (a i)) V :=
    v_transitive_l I rV (f A) aV (f (a i)) ((image_member_l f fi full).mpr (aA i))
  have prod : F.IsCartesianProduct I (f P) (f (a ω)) (f (a ω)) :=
    image_product_l (hEM := kp.1) (hPM := KP.exists_pair kp) (hEN := K.1) (hPN := KP.exists_pair K) f fi full collapse.2.1
  have copy' : Wc_iso_d E S (f θ) e := by simpa only [vθ] using copy
  have ref' : Wc_iso_d D T (f A) k := by simpa only [vA] using ref
  refine ⟨f,zfc,V,U',W,E,S,e,D,T,k,fmap,fi,full,vω ▸ hwF,prod,lim,rV,aV,all,lt,lim',rU,lt',lim'',rW,aW,
    vω ▸ ew,copy',vω ▸ dw,ref',?_,?_⟩
  · simpa only [vω,vθ,vP',vA,il_frame_test_m,w,il_frame_slots_m,List.map_map,Function.comp_def,v,
      il_frame_values_m,Fin.addCases_left,I,kp_pair_l] using! eq
  · intro good
    have archive : Il_param_archive_d I (f (a ω)) (f P) (f θ) (f A) (want.map (fun q => (q.1,f (a q.2)))) := by
      simpa only [vω,vθ,vP',vA,w,il_frame_slots_m,List.map_map,Function.comp_def,v,il_frame_values_m,
        Fin.addCases_left,I,kp_pair_l] using! eq.mp good
    obtain ⟨C,p,b,tr,inc,pc,bc,tuple,hist,read⟩ := il_param_archive_collapse_l K (ZF.separates_l ZF') archive
    exact ⟨C,p,b,tr,inc,pc,bc,tuple,hist,fun q hq => read _ (List.mem_map.mpr ⟨q,hq,rfl⟩)⟩

end YesMetaZFC.SetTheory.Pmax
