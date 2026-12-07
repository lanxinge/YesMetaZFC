import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryGroundImage

/-! # 同一对条件的加强在成员满包含下保持 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (W : N.Models ZF) (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W

variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, M.mem y (e x) ↔ ∃ a, N.mem a x ∧ e a = y)
include ei ef

-- 高度检验只在原载体中查找计数单射。
omit ei ef in
private theorem co_height_delta_l {n} (D ω k : Term n) : (cl_upper_height_m D ω k).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _) (.conj (KP.ord0_delta_l ..) (.forallMem _
    (.imp (KP.ord0_delta_l ..) (.iff (.mem _ _) (.existsMem _ (co_inj0_delta_l ..)))))))

/-- 两侧实际条件的原码决定同一载体、关系码、理想、参数和内部高度。 -/
theorem co_condition_coords_image_l {ω Ω z p : N.Domain}
    (P : Co_pmax_condition_d W ω Ω z p)
    (P' : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e p)) :
    e P.D = P'.D ∧ e P.c = P'.c ∧ e P.R = P'.R ∧
      e P.k.val = P'.k.val ∧ e P.J.val = P'.J.val ∧ e P.a.val = P'.a.val := by
  let ρ : Env N 4 := ⟨fun i => [P.D,P.J.val,P.a.val,p].get i,fun _ => p⟩
  let t : Fin 3 → Term 4 := fun i => .bound (Fin.castAdd 1 i)
  have code : Rt_tuple_d (fun i : Fin 3 => [e P.D,e P.J.val,e P.a.val].get i) (e p) := by
    have inside := (rt_tuple0_sat_l W.1 ρ t (.bound 3)).mpr P.code
    have outside := (rt_tuple0_sat_l Z.1 (image_env_l e ρ) t (.bound 3)).mp
      ((delta0_image_l e ei ef (rt_tuple0_delta_l t (.bound 3)) ρ).mp inside)
    have cols : (fun i : Fin 3 => e ((t i).eval ρ)) = (fun i : Fin 3 => [e P.D,e P.J.val,e P.a.val].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    change Rt_tuple_d (fun i : Fin 3 => e ((t i).eval ρ)) (e p) at outside
    exact cols ▸ outside
  have eq := rt_tuple_inj_l code P'.code
  have d : e P.D = P'.D := congrFun eq 0
  have j : e P.J.val = P'.J.val := congrFun eq 1
  have a : e P.a.val = P'.a.val := congrFun eq 2
  have src := image_smem_l e ei ef L K P.src
  obtain_dep ⟨c,r⟩ := smem_unique_l (kp_pair_l K) Z.1 (d ▸ src) P'.src
  let σ : Env N 3 := ⟨fun i => [P.D,ω,P.k.val].get i,fun _ => ω⟩
  have height : Cl_upper_height_d (e P.D) (e ω) (e P.k.val) :=
    (cl_upper_height_sat_l K (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (co_height_delta_l ..) σ).mp
        ((cl_upper_height_sat_l L σ (.bound 0) (.bound 1) (.bound 2)).mpr (cl_condition_height_l W P)))
  exact_pack ⟨d,c,r,cl_upper_height_unique_l Z (d ▸ height) (cl_condition_height_l Z P'),j,a⟩

/-- 对同一对条件码，原严格加强双向保持。
    向内使用原上方条件所含的规范档案，向外使用原历史的完整像。 -/
theorem co_strength_absolute_l {ω Ω z p q : N.Domain}
    (wf : WellFounded M.mem) (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (zero : ∀ a, ¬ N.mem a z)
    (P : Co_pmax_condition_d W ω Ω z p) (Q : Co_pmax_condition_d W ω Ω z q)
    (P' : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e p))
    (Q' : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e q)) :
    Co_pmax_lt_d W P Q ↔ Co_pmax_lt_d Z P' Q' := by
  obtain_dep ⟨_,pc,_,pk,pJ,pa⟩ := co_condition_coords_image_l W CM e ei ef P P'
  obtain_dep ⟨qD,_,_,_,qJ,qa⟩ := co_condition_coords_image_l W CM e ei ef Q Q'
  have mem {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have count := kh_counted_image_l W.1 Z.1 e ei ef (D := Q.D) (ω := ω) (p := p)
  change Kh_counted_in_d Q.D ω p ∧ _ ↔ Kh_counted_in_d Q'.D (e ω) (e p) ∧ _
  constructor
  · rintro ⟨small,α,T,A,G,H,i,d,Y,S,j,U,last,diag,lin,init,steps,limits,id,tr,md,leg,jD,YD,ab,jJ,trace⟩
    refine ⟨qD ▸ count.mp small,?_⟩
    obtain_dep ⟨dg,ln,st,lm⟩ := il_iteration_image_l W Z e ei ef hw hw' diag lin init P.src.1 P.kpD.1 steps limits
    obtain_dep ⟨r,rij,rj⟩ := leg
    have trace' : Co_ns_trace0_d (e U) (e Y) (e Q.J.val) := by
      let ρ : Env N 3 := ⟨fun k => [U,Y,Q.J.val].get k,fun _ => Y⟩
      exact (co_ns_trace0_sat_l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
        ((delta0_image_l e ei ef (co_ns_trace0_delta_l ..) ρ).mp
          ((co_ns_trace0_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr trace))
    have h : Co_strength_history_d Z (e ω) (e z) (e P.c) (e P.k.val) (e P.J.val) (e P.a.val)
        (e Q.D) (e Q.J.val) (e Q.a.val) :=
      ⟨e α,e T,e A,e G,e H,e i,e d,e Y,e S,e j,e U,image_successor_l (hEN := Z.1) e ei ef W.1 last,
      dg,ln,(entry z P.c A).mp init,st,lm,(entry i d A).mp id,image_transitive_l e ef tr,
      image_smem_l e ei ef L K md,⟨e r,image_kpair_l e ef rij,(entry r j G).mp rj⟩,
      mem.mpr jD,mem.mpr YD,(entry P.a.val Q.a.val j).mp ab,(entry P.J.val U j).mp jJ,trace'⟩
    simpa only [pc,pk,pJ,pa,qD,qJ,qa] using h
  · rintro ⟨counted,hist⟩
    refine ⟨count.mpr (qD.symm ▸ counted),?_⟩
    have zero' a (az : M.mem a (e z)) : False := by
      obtain_dep ⟨b,bz,_⟩ := (ef z a).mp az
      exact zero b bz
    obtain_dep ⟨v,archive,_⟩ := cl_strength_archive_l CM wf hw' zero' P' Q' ⟨counted,hist⟩
    obtain_dep ⟨D,qd,inside,cert,hz,hk,hJ,hc,ha,_,_⟩ := archive
    have columns := rt_tuple_inj_l qd Q'.code
    have same : D = e Q.D := (congrFun columns 0).trans qD.symm
    obtain ⟨w,own,read⟩ : ∃ w : Fin 19 → N.Domain, (∀ i, N.mem (w i) Q.D) ∧ ∀ i, e (w i) = v i := by
      obtain_dep ⟨w,h⟩ := Classical.axiomOfChoice (fun i => (ef Q.D (v i)).mp (same ▸ inside i))
      exact ⟨w,fun i => (h i).1,fun i => (h i).2⟩
    let η : Env N 19 := ⟨w,fun _ => z⟩
    let s : Fin 19 → Term 19 := fun i => .bound i
    have check : Co_strength_check0_d w := by
      have outer : Co_strength_check0_d (fun i => e (w i)) := (funext read).symm ▸ cert
      exact (co_strength_check0_sat_l L η s).mp
        ((delta0_image_l e ei ef (co_strength_check0_delta_l s) η).mpr
          ((co_strength_check0_sat_l K (image_env_l e η) s).mpr outer))
    have ez : w 6 = z := ei ((read 6).trans hz)
    have ek : w 7 = P.k.val := ei ((read 7).trans (hk.trans pk.symm))
    have eJ : w 8 = P.J.val := ei ((read 8).trans (hJ.trans pJ.symm))
    have ec : w 9 = P.c := ei ((read 9).trans (hc.trans pc.symm))
    have ea : w 16 = P.a.val := ei ((read 16).trans (ha.trans pa.symm))
    have eb : w 17 = Q.a.val := ei ((read 17).trans ((congrFun columns 2).trans qa.symm))
    have eB : w 18 = Q.J.val := ei ((read 18).trans ((congrFun columns 1).trans qJ.symm))
    obtain_dep ⟨ch,last,init,tip,mdl,leg,ju,ab,trace⟩ := check
    change Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) at ch
    change Rd_entry_d (w 6) (w 9) (w 3) at init
    change It_map0_d (w 4) (w 6) (w 10) (w 14) at leg
    change Rd_entry_d (w 8) (w 15) (w 14) at ju
    change Rd_entry_d (w 16) (w 17) (w 14) at ab
    change Co_ns_trace0_d (w 15) (w 12) (w 18) at trace
    rw [ez,ek,eJ] at ch
    rw [ez,ec] at init
    rw [ez] at leg
    rw [eJ] at ju
    rw [ea,eb] at ab
    rw [eB] at trace
    have wf' : WellFounded N.mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
    obtain_dep ⟨_,row⟩ := P.row_l W wf' hw
    have h := co_history_eval_transitive_l W hw init row ch
    obtain_dep ⟨tr,dst⟩ := (co_member0_iff_l L).mp mdl
    exact_pack ⟨w 1,w 2,w 3,w 4,w 5,w 10,w 11,w 12,w 13,w 14,w 15,last,h.diagram,h.linear,init,
      h.steps,h.limits,tip,tr,dst,it_map0_iff_l.mp leg,own 14,own 12,ab,ju,trace⟩

end YesMetaZFC.SetTheory.Pmax
