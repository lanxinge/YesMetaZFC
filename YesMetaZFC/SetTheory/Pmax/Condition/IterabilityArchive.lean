import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityHereditary
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCheck
import YesMetaZFC.Model.SetTheory.Truth.CountableParameters

/-! # 可数坏历史的有界档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Co_descent0_d / co_descent0_m (ω X R f) in M using hE :=
  ⟪Fn0_d(ω,X,f) ∧ ∀ i ∈ ω, ∀ j ∈ ω, KP.succ0_sat_l(j,i) → ∀ x ∈ X, ∀ y ∈ X,
    rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → rd_entry0_sat_l(y,x,R)⟫

theorem co_descent0_delta_l {n} (ω X R f : Term n) : (co_descent0_m ω X R f).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..) ?_)))
  exact .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

-- 前十七列保留语法表、迭代及下降列，余下六列用于核验原历史。
variable (kp : M.Models KP) in
set_predicate Co_short_check_d / co_short_check_m (v:17 u:6) in M using kp, kp.1 :=
  ⟪Il_history0_d(u[0] ,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7] ,v[8] ,v[9] ,v[10] ,
      u[1] ,u[2] ,u[3] ,u[4] ,u[5]) ∧
    KP.succ0_sat_l(v[3] ,v[11]) ∧ rd_entry0_sat_l(v[7] ,v[16] ,v[5]) ∧
    rd_entry0_sat_l(v[11] ,v[12] ,v[5]) ∧ Smdl0_d(v[12] ,v[13] ,v[14]) ∧
    Co_descent0_d(v[0] ,v[13] ,v[14] ,v[15])⟫

theorem co_short_check_delta_l {n} (v : Fin 17 → Term n) (u : Fin 6 → Term n) :
    (co_short_check_m v u).IsDelta0 :=
  .conj (il_history0_delta_l ..) (.conj (KP.succ0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (smdl0_delta_l ..) (co_descent0_delta_l ..)))))

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 固定档案参数的整个传递闭包。仅坍塌额外证书的坐标，同时保持全部有界检验。 -/
private theorem co_hc_check_l {ω Ω HC : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω HC)
    {n m : Nat} (v : Fin n → M.Domain) (w : Fin m → M.Domain)
    (hv : ∀ i, M.mem (v i) HC) {φ : Formula 1 (n + m)}
    (closed : φ.FreeClosed) (delta : φ.IsDelta0)
    (sat : Formula.satisfies (⟨Fin.addCases v w,fun _ => ω⟩ : Env M (n + m)) φ) :
    ∃ w' : Fin m → M.Domain, (∀ i, M.mem (w' i) HC) ∧
      Formula.satisfies (⟨Fin.addCases v w',fun _ => ω⟩ : Env M (n + m)) φ := by
  obtain ⟨F,fin,fread⟩ := ZF.finite_params_l I Z hw v
  have FH := ZFC.h_small_closed_l I CM hw reg wΩ hc (A := F)
    (fun a ha => by
      obtain ⟨i,rfl⟩ := (fread a).mp ha
      exact hv i) wΩ (ZF.finite_countable_l I Z hw fin)
  obtain ⟨A,μ,tc,mΩ,⟨f,inj⟩⟩ := (hc F).mp FH
  let x : Fin (n + m) → M.Domain := Fin.addCases v w
  obtain ⟨E,_,eread⟩ := ZF.finite_params_l I Z hw x
  obtain ⟨D,add⟩ := KP.exists_insert kp E A
  obtain ⟨T,t⟩ := ZF.tc_exists_l I Z D
  have AT := t.1 D t.2.1 A ((add A).mpr (.inr rfl))
  have xT i := t.1 D t.2.1 (x i) ((add (x i)).mpr (.inl ((eread (x i)).mpr ⟨i,rfl⟩)))
  obtain ⟨g,ig⟩ := (hΩ.2 μ (hΩ.1.mem mΩ)).mp mΩ
  have count := ZF.exists_compositionInjection Z I inj ig
  obtain ⟨B,_,y,tr,size,_,hy,fix,_,_,_,_,compare⟩ :=
    sc_countable_params_l CM hw t.1 ⟨D,t.2.1⟩ tc.1 count (t.1 A AT) x xT
  let w' : Fin m → M.Domain := fun i => y (Fin.natAdd n i)
  have eq : y = Fin.addCases v w' := by
    funext i
    refine Fin.addCases (motive := fun j => y j = Fin.addCases v w' j) ?_ ?_ i
    · intro j
      simpa [x] using fix (Fin.castAdd m j) (show M.mem (x (Fin.castAdd m j)) A from by
        simpa [x] using tc.1 F tc.2.1 (v j) ((fread (v j)).mpr ⟨j,rfl⟩))
    · intro j
      simp [w']
  exact ⟨w',fun i => (hc _).mpr (ZF.hmem_of_transitive_l I Z tr (hy (Fin.natAdd n i)) wΩ size),
    eq ▸ (compare φ closed delta).mpr sat⟩

/-- 可数原迭代的全部后继证书与初等证书都可取在同一个遗传可数层。 -/
theorem co_short_archive_hc_l {ω Ω z c X R κ J HC P L C : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hc : H_d I Ω HC)
    (zero : ∀ a, ¬ M.mem a z) (src : Smdl_d I c X R) (tr : M.TransitiveSet X)
    (count : M.CardinalLessOrEqual I X ω) (κX : M.mem κ X) (JX : M.mem J X)
    (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (pr : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (LH : M.mem L HC) (CH : M.mem C HC) (bad : Co_short_bad_d Z ω Ω z c κ J) :
    ∃ α T Q G H i b B S f, ∃ a : Fin 6 → M.Domain, M.mem α Ω ∧
      Co_short_check_d kp (fun j => [ω,L,C,α,T,Q,G,z,κ,J,H,i,b,B,S,f,c].get j) a ∧
      (∀ j : Fin 10, M.mem ([α,T,Q,G,H,i,b,B,S,f].get j) HC) ∧ ∀ j, M.mem (a j) HC := by
  obtain ⟨α,T,Q,G,H,i,b,B,S,f,aΩ,last,diag,lin,root,steps,limits,ib,mdl,desc,small⟩ :=
    co_hc_short_bad_l CM hw hΩ hc zero src tr count κX JX kx th un bad
  obtain ⟨d,id⟩ := ZF.exists_identityBijection Z I ω
  have ow := hw.isOrdinal kp
  have wΩ := (hΩ.2 ω ow).mpr ⟨d,id.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,d,id.1⟩ hΩ
  have zα := diag.order.ordinal.empty_mem_of_nonempty kp ⟨i,last.predecessor_mem⟩ zero
  obtain ⟨V,D,W,A,U,K,_,_,_,_,arch,_⟩ := il_history0_l CM hw diag lin zα zero root src κX JX kx th un
    steps limits ((hΩ.2 α diag.order.ordinal).mp aΩ) count pr ops codes
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc wΩ
  have zH := ZF.h_transitive_l I Z hc α (small 0) z zα
  have cH := (rd_entry_transitive_l (ZF.h_transitive_l I Z hc) (small 2) root).2
  have xH := (hc X).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal tr (fun _ h => h) wΩ count)
  have kH := ZF.h_transitive_l I Z hc X xH κ κX
  have jH := ZF.h_transitive_l I Z hc X xH J JX
  let v : Fin 17 → M.Domain := fun j => [ω,L,C,α,T,Q,G,z,κ,J,H,i,b,B,S,f,c].get j
  let a : Fin 6 → M.Domain := fun j => [V,D,W,A,U,K].get j
  have hv : ∀ j, M.mem (v j) HC := by
    refine Fin.cases wH (Fin.cases LH (Fin.cases CH (Fin.cases (small 0)
      (Fin.cases (small 1) (Fin.cases (small 2) (Fin.cases (small 3) ?_))))))
    refine Fin.cases zH (Fin.cases kH (Fin.cases jH (Fin.cases (small 4)
      (Fin.cases (small 5) (Fin.cases (small 6) (Fin.cases (small 7) ?_))))))
    exact Fin.cases (small 8) (Fin.cases (small 9) (Fin.cases cH (fun j => j.elim0)))
  let p : Fin 17 → Term 23 := fun j => .bound (Fin.castAdd 6 j)
  let q : Fin 6 → Term 23 := fun j => .bound (Fin.natAdd 17 j)
  have sat (t : Fin 6 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases (motive := fun _ : Fin (17 + 6) => M.Domain) v t,fun _ => ω⟩ : Env M 23)
        (co_short_check_m p q) ↔
        Co_short_check_d kp v t := by
    let ρ : Env M (17 + 6) := ⟨Fin.addCases (motive := fun _ => M.Domain) v t,fun _ => ω⟩
    simpa [p,q,ρ] using
      (co_short_check_sat_l kp ρ p q)
  have chk : Co_short_check_d kp v a := ⟨arch,last,root,ib,(smdl0_iff_l kp).mpr mdl,desc⟩
  obtain ⟨a',ha,new⟩ := co_hc_check_l CM hw hΩ reg wΩ hc v a
    hv (co_short_check_m_freeClosed _ _ (fun _ => rfl) (fun _ => rfl))
    (co_short_check_delta_l ..) ((sat a).mpr chk)
  exact ⟨α,T,Q,G,H,i,b,B,S,f,a',aΩ,(sat a').mp new,small,ha⟩

end YesMetaZFC.SetTheory.Pmax
