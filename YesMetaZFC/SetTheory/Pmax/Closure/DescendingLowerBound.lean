import YesMetaZFC.SetTheory.Pmax.Closure.NativeTerminalParameter
import YesMetaZFC.SetTheory.Pmax.Closure.NativeTerminalTrace
import YesMetaZFC.SetTheory.Pmax.Closure.AbsorptionArchive

/-! # 从原下降链的实码取得实际严格下界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 同一实际末端装配严格下界，并把准确的目标理想写进已保存的普通档案。 -/
theorem Cl_native_terminal_d.lower_bound_l {ω Ω z q : M.Domain} {P : Co_pmax_condition_d Z ω Ω z q}
    {ω₀ z₀ E S F T Qs Gs H As L U C D B b A N J V A₀ : W[P.src,P.R].Domain}
    (h : Cl_native_terminal_d CM P ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V)
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (chain : M.IsSetFunction I E.val) (dom : M.IsDomainOf I ω E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (count : ∀ i p, Rd_entry_d i p E.val → Kh_counted_in_d P.D ω p)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F P.k)
    (prod : W[P.src,P.R].IsCartesianProduct (kp_pair_l P.kpD) A₀ P.k ω₀)
    (sched : W[P.src,P.R].IsDomainOf (kp_pair_l P.kpD) A₀ S)
    (pos : ∀ p A, Rd_entry_d p A S → Id_pos_d P.k P.J A) :
    ∃ q', ∃ P' : Co_pmax_condition_d Z ω Ω z q',
      P'.D = P.D ∧ P'.k.val = P.k.val ∧ P'.J.val = P.J.val ∧ P'.a.val = b.val ∧
      ∀ i p, Rd_entry_d i p E.val → ∀ Q : Co_pmax_condition_d Z ω Ω z p,
        Co_pmax_lt_d Z Q P' ∧ Cl_saved_archive_d P'.D ω z P'.k.val P'.a.val P'.J.val p := by
  let W := W[P.src,P.R]
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have pull {G : W.Domain} {a b : M.Domain} (ab : Rd_entry_d a b (e G)) := cl_image_entry_pull_l K P.kpD e ei full ab
  obtain_dep ⟨q',P',eD,eK,eJ,ea⟩ := h.condition_l CM wω zz wf hw chain dom roots
  refine_pack ⟨q',P',eD,eK,eJ,ea,?_⟩
  intro i p ip Q₀
  have iw := (dom i).mpr ⟨p,ip⟩
  obtain_dep ⟨Y,L,v,iY,iL,record,own,vY,vL,history,_⟩ := h.history_parameter_l CM wω zz wf hw chain iw ip Q₀
  obtain_dep ⟨j,Y₀,jY,rfl,rfl⟩ := pull iY
  obtain_dep ⟨j',L₀,jL,ej,rfl⟩ := pull iL
  have trace := h.ideal_trace_l CM wω zz wf hw roots tape prod sched pos jY (ei ej ▸ jL)
  let ρ : Env W 3 := ⟨fun i => [L₀,Y₀,P.J].get i,fun _ => L₀⟩
  let φ := co_ns_trace0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have target : Co_ns_trace0_d (e L₀) (e Y₀) (e P.J) :=
    (co_ns_trace0_sat_l (image_env_l e ρ) ..).mp
      ((delta0_image_l e ei full (co_ns_trace0_delta_l ..) ρ (φ := φ)).mp ((co_ns_trace0_sat_l ρ ..).mpr trace))
  refine ⟨⟨eD.symm ▸ count (e j) p ip,by simpa only [eD,eJ,ea] using history P.J.val target⟩,?_⟩
  rw [eK,ea,eJ,eD]
  let v' : Fin 19 → M.Domain := fun j => if j = 18 then P.J.val else v j
  have owns j : M.mem (v' j) P.D := by
    by_cases eq : j = 18
    · simpa only [v',ite_eq_left eq] using P.J.property
    · simpa only [v',ite_eq_right eq] using own j
  have trace' : Co_ns_trace0_d (v 15) (v 12) P.J.val := vL.symm ▸ vY.symm ▸ target
  obtain_dep ⟨⟨eval,len,init,tip,model,map,ideal,param,_⟩,hz,hd,ha,crit,X,R,code,src,k⟩ := record
  have checked : Cl_limit_record_d ω z P.k.val b.val p v' := by
    refine_pack ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,X,R,?_,?_,?_⟩
    · simpa [v'] using eval
    · simpa [v'] using len
    · simpa [v'] using init
    · simpa [v'] using tip
    · simpa [v'] using model
    · simpa [v'] using map
    · simpa [v'] using ideal
    · simpa [v'] using param
    · simpa [v'] using trace'
    · simpa [v'] using hz
    · simpa [v'] using hd
    · simpa [v'] using ha
    · simpa [v'] using crit
    · simpa [v'] using code
    · simpa [v'] using src
    · simpa [v'] using k
  exact ⟨v',owns,checked,by simp [v']⟩

/-- 实码属于任意实际工作条件后，同一载体上的末参数给出整条原严格下降链的下界。 -/
theorem cl_descending_lower_bound_code_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ b, Bc_binary_d ω b ∧
      ∀ q (P : Co_pmax_condition_d Z ω Ω z q), M.mem b P.D →
        ∃ q', ∃ P' : Co_pmax_condition_d Z ω Ω z q', P'.D = P.D ∧ P'.J.val = P.J.val ∧
          ∀ i p, Rd_entry_d i p E → ∀ Q : Co_pmax_condition_d Z ω Ω z p, Co_pmax_lt_d Z Q P' := by
  obtain_dep ⟨b,bin,inside⟩ := cl_descending_native_run_l CM wf hw zero hΩ chain dom step
  have roots := cl_chain_condition_roots_l CM hw dom step
  refine ⟨b,bin,fun q P bP => ?_⟩
  obtain_dep ⟨count,z₀,E₀,A₀,_,S,F,_,_,_,_,_,_,_,_,zz,eqE,prod,_,fn,pos,tape,_⟩ := inside q P bP
  have ef : M.IsSetFunction I E₀.val := eqE.symm ▸ chain
  have ed : M.IsDomainOf I ω E₀.val := eqE.symm ▸ dom
  have er i p (ip : Rd_entry_d i p E₀.val) := roots i p (eqE ▸ ip)
  obtain_dep ⟨T,Q,G,H,As,L,U,C,D,B,a,A,N,J,V,h⟩ :=
    P.tape_terminal_l CM P.omega_eq zz wf hw zero hΩ ef er tape
  obtain_dep ⟨q',P',eD,_,eJ,_,lower⟩ := h.lower_bound_l CM P.omega_eq zz wf hw ef ed er
    (fun i p ip => count i p (eqE ▸ ip)) tape prod (fn0_function_l P.kpD fn).2.1 pos
  exact ⟨q',P',eD,eJ,fun i p ip Q => (lower i p (eqE.symm ▸ ip) Q).1⟩

end YesMetaZFC.SetTheory.Pmax
