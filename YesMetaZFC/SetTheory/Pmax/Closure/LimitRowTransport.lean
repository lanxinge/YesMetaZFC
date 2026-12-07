import YesMetaZFC.SetTheory.Pmax.Closure.PrefixArchive
import YesMetaZFC.SetTheory.Pmax.Closure.CommonOldCoordinates

/-! # 沿两条相容极限腿运输原行表的实际连结 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 大行的极限腿把原小行的成员关系、理想迹、计数图和档案一同送入传递极限。
    小行的理想像由两腿在原小行上的逐点一致性确定。 -/
theorem Cl_limit_row_table_d.limit_link_l
    {ω Ω z δ a E F N J X i l Y W L U β a' Y' W' d V g f : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (il : M.mem i l) (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J)
    (lw : Rd_entry_d l W N) (lU : Rd_entry_d l U J)
    (tr : M.TransitiveSet W') (dst : Smem_d I d W' V)
    (lift : ∀ c R, Smem_d I c W R → Smap_d I ω c d W W' g)
    (fn : M.IsSetFunctionFromTo I f Y Y')
    (agree : ∀ x y, Rd_entry_d x y f → Rd_entry_d x y g)
    (yy : Rd_entry_d Y Y' g) (kk : Rd_entry_d δ β g) (aa : Rd_entry_d a a' g)
    (fix : ∀ t, M.mem t δ → Rd_entry_d t t g) :
    M.mem Y' W' ∧ ∃ L' U', Rd_entry_d L L' f ∧ Rd_entry_d U U' g ∧ Co_ns_trace0_d L' Y' U' ∧
      (∃ s, M.mem s W' ∧ M.IsSetInjectionFromTo I s Y' β) ∧
      ∃ p r', ∃ _ : Co_pmax_condition_d Z ω Ω z p, ∃ w : Fin 19 → M.Domain,
        Rd_entry_d i p E ∧ Kh_counted_in_d W' ω p ∧ M.mem r' W' ∧
        Rt_tuple_d w r' ∧ Cl_limit_record_d ω z β a' p w ∧ w 12 = Y' ∧ w 15 = L' ∧
        ∃ r v, M.mem r W ∧ Rd_entry_d r r' g ∧ Cl_limit_record_d ω z δ a p v ∧
          ∀ t, M.mem t δ → Co_history_stage_same_d t (v 3) (w 3) (v 4) (w 4) (v 5) (w 5) := by
  obtain_dep ⟨_,trace,⟨s,sW,inj⟩,p,r,v,ip,count,rW,code,record,vy,vL⟩ := h.link il iy iL lw lU
  obtain_dep ⟨q,P,_,_,iq,_⟩ := h.row i Y L iy iL
  have eq := ef.2 i q p iq ip
  subst q
  obtain_dep ⟨_,basis⟩ := P.row_l Z wf hw
  obtain_dep ⟨c,R,_,work,sep,wW,nw,height⟩ := h.theory l W U lw lU
  obtain_dep ⟨_,_,_,lower,_⟩ := h.theory i Y L iy iL
  have map := lift c R work.model
  have own := Rt_tuple_d.members_l code work.transitive rW
  have rootCoords : v 7 = P.k.val ∧ v 8 = P.J.val ∧ v 9 = P.c ∧ v 16 = P.a.val := by
    obtain_dep ⟨_,_,_,_,_,A,S,tag,chart,ht⟩ := record
    have reads := rt_tuple_inj_l tag P.code
    have eqA : A = P.D := congrFun reads 0
    obtain_dep ⟨_,src⟩ := (co_member0_iff_l K).mp chart
    exact ⟨cl_upper_height_unique_l Z (eqA ▸ ht) (cl_condition_height_l Z P),
      congrFun reads 1,(smem_unique_l I Z.1 (eqA ▸ src) P.src).1,congrFun reads 2⟩
  obtain_dep ⟨vk,vj,vc,va⟩ := rootCoords
  have move := co_strength_root_fixed_l CM hw zero P work.transitive work.model wW count (vc ▸ own 9) tr dst map
  obtain_dep ⟨zz,kfix,jfix,cfix,afix,count'⟩ := move
  have vz : v 6 = z := record.2.1
  have vδ : v 10 = δ := record.2.2.1
  have vb : v 17 = a := record.2.2.2.1
  have ktip : Rd_entry_d (v 7) δ (v 14) := record.2.2.2.2.1
  obtain_dep ⟨w,img,check,new,len',_,_,_,_,kβ,_⟩ := cl_history_archive_image_l Z hw basis work.transitive tr work.model dst
    map v own record.1 (vz.symm ▸ zz) (vk.symm ▸ kfix) (vj.symm ▸ jfix) (vc.symm ▸ cfix)
    (vδ.symm ▸ kk) (vδ.symm ▸ ktip)
  have val {n : Fin 19} {x y : M.Domain} (hx : v n = x) (xy : Rd_entry_d x y g) : w n = y :=
    map.1.1.1.2 _ _ _ (img n).2 (hx.symm ▸ xy)
  have wa := val va afix
  have wi := val vj jfix
  have wk := val vk kfix
  have record' : Cl_limit_record_d ω z β a' p w := by
    refine_pack ⟨check,val vz zz,val vδ kk,val vb aa,wk.symm ▸ kβ,P.D,P.R,?_,?_,wk.symm ▸ cl_condition_height_l Z P⟩
    · exact wi.symm ▸ wa.symm ▸ P.code
    · exact (val vc cfix).symm ▸ (co_member0_iff_l K).mpr ⟨P.transitive,P.src⟩
  obtain_dep ⟨L',_,ll⟩ := fn.2.2 L lower.ideal_mem
  obtain_dep ⟨U',_,uu⟩ := map.1.1.2.2 U work.ideal_mem
  obtain_dep ⟨s',s'W,ss⟩ := map.1.1.2.2 s sW
  obtain_dep ⟨r',r'W,rr⟩ := map.1.1.2.2 r rW
  have transfer {n : Nat} := smap_delta_l I Z hw work.transitive tr work.model dst map (n := n)
  let ρ : Env M 3 := ⟨fun i => [L,Y,U].get i,fun _ => Y⟩
  let η : Env M 3 := ⟨fun i => [L',Y',U'].get i,fun _ => Y'⟩
  let φ := co_ns_trace0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have trace' := (co_ns_trace0_sat_l η ..).mp
    ((transfer φ (co_ns_trace0_m_freeClosed _ _ _ rfl rfl rfl) (co_ns_trace0_delta_l ..) ρ η
      (Fin.cases (agree L L' ll) (Fin.cases yy (Fin.cases uu (fun i => i.elim0))))).mp
      ((co_ns_trace0_sat_l ρ ..).mpr trace))
  let ρ₁ : Env M 3 := ⟨fun i => [Y,δ,s].get i,fun _ => Y⟩
  let η₁ : Env M 3 := ⟨fun i => [Y',β,s'].get i,fun _ => Y'⟩
  let ψ := co_inj0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have inj' := (co_inj0_iff_l K).mp ((co_inj0_sat_l Z.1 η₁ ..).mp
    ((transfer ψ (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..) ρ₁ η₁
      (Fin.cases yy (Fin.cases kk (Fin.cases ss (fun i => i.elim0))))).mp
      ((co_inj0_sat_l Z.1 ρ₁ ..).mpr ((co_inj0_iff_l K).mpr inj))))
  let ρ₂ : Env M 20 := ⟨Fin.cases r v,fun _ => r⟩
  let η₂ : Env M 20 := ⟨Fin.cases r' w,fun _ => r'⟩
  let t : Fin 19 → Term 20 := fun i => .bound i.succ
  have code' := (rt_tuple0_sat_l Z.1 η₂ t .newest).mp
    ((transfer (rt_tuple0_m t .newest) (rt_tuple0_closed_l _ _ (fun _ => rfl) rfl) (rt_tuple0_delta_l ..)
      ρ₂ η₂ (Fin.cases rr fun i => (img i).2)).mp ((rt_tuple0_sat_l Z.1 ρ₂ t .newest).mpr code))
  obtain_dep ⟨old,len,_,_,_,_,_,_,_,eval⟩ := cl_limit_record_read_l Z hw P basis record
  have counts := (cl_archive_early_count_l Z wf hw zero P record work own count work.kappa_mem wW sep nw height).1
  have fixed t q A S (td : M.mem t δ) (tq : Rd_entry_d t q (v 3)) (sm : Smdl_d I q A S) :
      Rd_entry_d A A g ∧ ∀ x, M.mem x A → Rd_entry_d x x g := by
    obtain_dep ⟨B,L,trB,src⟩ := old.model_l Z tq
    obtain_dep ⟨bd,ls⟩ := smdl_unique_l I src.1 sm
    subst B L
    have qW := (rd_entry_transitive_l work.transitive (own 3) tq).2
    have aW := (sm.1.mem_l M work.transitive qW).1
    obtain_dep ⟨e,eW,inj⟩ := counts t q A S td tq sm
    obtain_dep ⟨aa,points,_⟩ := map.countable_fixed_l Z hw work.transitive tr work.model dst wW aW trB eW inj
    exact ⟨aa,points⟩
  have truth : Cl_delta_truth_d g := fun φ closed delta ρ η paired => transfer φ closed delta ρ η paired
  obtain_dep ⟨models,arrows,filters⟩ := cl_history_coordinates_fixed_l Z old len eval work.transitive
    (fun _ h => h) (own 3) (own 4) (own 5) map.1.1 truth fixed
  have δβ t (td : M.mem t δ) := (Smap_d.member_l I Z hw work.model dst map (fix t td) kk).mp td
  have kept := cl_history_prefix_image_l Z old (vz ▸ new) len len' δβ truth (img 3).2 (img 4).2 (img 5).2 fix
    (fun t q td tq => by
      obtain_dep ⟨A,S,_,sm⟩ := old.model_l Z tq
      exact (models t q A S td tq sm.1).1) arrows filters
  exact_pack ⟨map.1.1.output_mem_of_pairMember yy,L',U',ll,uu,trace',⟨s',s'W,inj'⟩,
    p,r',P,w,ip,count',r'W,code',record',val vy yy,val vL (agree L L' ll),r,v,rW,rr,record,kept⟩

end YesMetaZFC.SetTheory.Pmax
