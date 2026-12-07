import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.KP.Finite
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph

/-! # KP 中实际函数的自然数次迭代 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

section Syntax
variable (K : M.Models KP)

private set_predicate Ki_run_d / ki_run_m (X F a z d H) in M using K, K.1 :=
  ⟪KP.ord0_sat_l(d) ∧ fn0_sat_l(d,X,H) ∧ rd_entry0_sat_l(z,a,H) ∧
    ∀ i ∈ d, ∀ j ∈ d, KP.succ0_sat_l(j,i) → ∀ x ∈ X, ∀ y ∈ X,
      rd_entry0_sat_l(i,x,H) → rd_entry0_sat_l(j,y,H) → rd_entry0_sat_l(x,y,F)⟫

private set_predicate Ki_value_d / ki_value_m (X F a z n v) in M using K, K.1 :=
  ⟪∃ d H, Ki_run_d(X,F,a,z,d,H) ∧ n ∈ d ∧ rd_entry0_sat_l(n,v,H)⟫

end Syntax

private theorem ki_run_delta_l {n} (X F a z d H : Term n) :
    (ki_run_m X F a z d H).IsDelta0 :=
  .conj (KP.ord0_delta_l _) <| .conj (fn0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .forallMem _ <| .imp (KP.succ0_delta_l ..) <| .forallMem _ <|
      .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

/-- 用内部自然数归纳延伸有限轨迹并比较任意两段轨迹，再用 Σ₁ 收集形成整条函数图。 -/
theorem kp_iterate_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω X F a z : M.Domain} (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (ha : M.mem a X) (fn : Fn0_d X X F) :
    ∃ H, Fn0_d ω X H ∧ Rd_entry_d z a H ∧
      ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x H → Rd_entry_d j y H → Rd_entry_d x y F := by
  let I := kp_pair_l K
  have ze e (he : ∀ x, ¬ M.mem x e) : e = z :=
    K.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x))
  let ρ : Env M 4 := ⟨fun i => [X,F,a,z].get i,fun _ => z⟩
  let φ : UnarySchema 4 := {
    code := closedₛ .existsE <| .existsE <|
      .conj (KP.succ0_m (.bound 1) (.bound 2))
        (ki_run_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest) }
  have stage n : φ.denote ρ n ↔ ∃ d H, M.SuccessorOf d n ∧ Ki_run_d X F a z d H := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      KP.succ0_sat_l K.1,ki_run_sat_l K]
    rfl
  have stages n (hn : M.mem n ω) : ∃ d H, M.SuccessorOf d n ∧ Ki_run_d X F a z d H := by
    apply (stage n).mp
    refine hw.induction (fun n => φ.denote ρ n) (sep φ ρ ω) ?_ ?_ n hn
    · intro e he
      have eq := ze e he
      subst e
      obtain_dep ⟨d,od,dz⟩ := KP.ordinal_successor_l K (Structure.IsOrdinal.of_no_members hz)
      obtain_dep ⟨H,seq,read⟩ := (Structure.IsSequenceOfLength.empty I hz).exists_append K I od dz (value := a)
      have atz := (read z a).mpr (.inr ⟨rfl,rfl⟩)
      have only i x (ix : Rd_entry_d i x H) : i = z ∧ x = a :=
        ((read i x).mp ix).resolve_left fun ⟨p,_,hp⟩ => hz p hp
      have typed : M.IsSetFunctionFromTo I H d X :=
        ⟨seq.2.1,seq.2.2,fun i hi => by
          obtain_dep ⟨x,ix⟩ := (seq.2.2 i).mp hi
          exact ⟨x,(only i x ix).2.symm ▸ ha,ix⟩⟩
      apply (stage z).mpr
      refine_pack ⟨d,H,dz,od,fn0_of_function_l K typed,atz,?_⟩
      intro i _ j _ ji x _ y _ ix jy
      have iz := (only i x ix).1
      have jz := (only j y jy).1
      subst i j
      exact (hz z ji.predecessor_mem).elim
    · intro n _ ih m mn
      obtain_dep ⟨d,H,dn,od,ff,atz,step⟩ := (stage n).mp ih
      have eq := Structure.SuccessorOf.eq K.1 dn mn
      subst d
      obtain_dep ⟨v,vX,nv⟩ := ff.2.1 n mn.predecessor_mem
      obtain_dep ⟨w,wX,vw⟩ := fn.2.1 v vX
      obtain_dep ⟨s,os,sm⟩ := KP.ordinal_successor_l K od
      have hf := fn0_function_l K ff
      obtain_dep ⟨G,seq,read⟩ := (show M.IsSequenceOfLength I H m from ⟨od,hf.1,hf.2.1⟩).exists_append K I os sm
        (value := w)
      have typed : M.IsSetFunctionFromTo I G s X :=
        ⟨seq.2.1,seq.2.2,fun i hi => by
          obtain_dep ⟨x,ix⟩ := (seq.2.2 i).mp hi
          refine ⟨x,?_,ix⟩
          rcases (read i x).mp ix with old | ⟨_,rfl⟩
          · exact hf.output_mem_of_pairMember old
          · exact wX⟩
      apply (stage m).mpr
      refine_pack ⟨s,G,sm,os,fn0_of_function_l K typed,(read z a).mpr (.inl atz),?_⟩
      intro i _ j _ ji x xX y yX ix jy
      rcases (read j y).mp jy with old | ⟨ej,ey⟩
      · have jm := hf.input_mem_of_pairMember old
        have im := od.transitive j jm i ji.predecessor_mem
        have ix' := ((read i x).mp ix).resolve_right fun e => KP.mem_irrefl_d K m (e.1 ▸ im)
        exact step i im j jm ji x xX y yX ix' old
      · subst j y
        have ei := Structure.SuccessorOf.predecessor_eq K.1 (od.mem ji.predecessor_mem) ji mn
        subst i
        have old := ((read n x).mp ix).resolve_right fun e => KP.mem_irrefl_d K m (e.1 ▸ mn.predecessor_mem)
        exact (hf.1.2 n x v old nv).symm ▸ vw
  let ψ : S1_binary 4 := ⟨{
    code := closedₛ Formula.existsMem .newest <| Formula.existsMem (.bound 1) <|
      .conj (ki_run_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest) <|
        .conj (.mem (.bound 4) (.bound 1)) (rd_entry0_m (.bound 4) (.bound 3) .newest)
    delta0 := deltaₛ .existsMem _ (.existsMem _
      (.conj (ki_run_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..)))) }⟩
  have value n v : ψ.schema.denote ρ n v ↔ ∃ d H, Ki_run_d X F a z d H ∧ M.mem n d ∧ Rd_entry_d n v H := by
    rw [ψ.sat_l]
    constructor
    · rintro ⟨W,h⟩
      simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,ki_run_sat_l K,
        Formula.satisfies_mem_iff,rd_entry0_sat_l K.1] at h
      obtain_dep ⟨d,_,H,_,r,nd,nv⟩ := h
      exact ⟨d,H,r,nd,nv⟩
    · rintro ⟨d,H,r,nd,nv⟩
      obtain_dep ⟨W,h⟩ := kp_finite_cover_l K [d,H]
      refine ⟨W,?_⟩
      simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,ki_run_sat_l K,
        Formula.satisfies_mem_iff,rd_entry0_sat_l K.1]
      exact_pack ⟨d,(h d (by simp)).2,H,(h H (by simp)).2,r,nd,nv⟩
  let χ : UnarySchema 4 := {
    code := closedₛ .forallE <| .forallE <|
      .imp (ki_value_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 2) (.bound 1)) <|
        .imp (ki_value_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 2) .newest)
          (Formula.extensionalEq (.bound 1) .newest) }
  have agree n : χ.denote ρ n ↔ ∀ v w, ψ.schema.denote ρ n v → ψ.schema.denote ρ n w → v = w := by
    simp only [χ,schema_eval,Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff,ki_value_sat_l K,Formula.satisfies_extensionalEq_iff_eq K.1,value]
    rfl
  have unique n (hn : M.mem n ω) : ∀ v w, ψ.schema.denote ρ n v → ψ.schema.denote ρ n w → v = w := by
    apply (agree n).mp
    refine hw.induction (fun n => χ.denote ρ n) (sep χ ρ ω) ?_ ?_ n hn
    · intro e he
      have eq := ze e he
      subst e
      apply (agree z).mpr
      intro v w hv hw'
      obtain_dep ⟨d,H,r,_,zv⟩ := (value z v).mp hv
      obtain_dep ⟨d',H',r',_,zw⟩ := (value z w).mp hw'
      exact ((fn0_function_l K r.2.1).1.2 z v a zv r.2.2.1).trans
        ((fn0_function_l K r'.2.1).1.2 z w a zw r'.2.2.1).symm
    · intro n _ ih m mn
      apply (agree m).mpr
      intro v w hv hw'
      obtain_dep ⟨d,H,r,md,mv⟩ := (value m v).mp hv
      obtain_dep ⟨d',H',r',md',mw⟩ := (value m w).mp hw'
      have nd := r.1.transitive m md n mn.predecessor_mem
      have nd' := r'.1.transitive m md' n mn.predecessor_mem
      obtain_dep ⟨x,xX,nx⟩ := r.2.1.2.1 n nd
      obtain_dep ⟨y,yX,ny⟩ := r'.2.1.2.1 n nd'
      have e := (agree n).mp ih x y ((value n x).mpr ⟨d,H,r,nd,nx⟩) ((value n y).mpr ⟨d',H',r',nd',ny⟩)
      exact (fn0_function_l K fn).1.2 x v w
        (r.2.2.2 n nd m md mn x xX v (r.2.1.bound_l mv).2 nx mv)
        (e.symm ▸ r'.2.2.2 n nd' m md' mn y yX w (r'.2.1.bound_l mw).2 ny mw)
  obtain_dep ⟨H,hH,read⟩ := s1_function_l K ψ ρ ω X (fun n hn => by
    obtain_dep ⟨d,G,dn,r⟩ := stages n hn
    obtain_dep ⟨v,_,nv⟩ := r.2.1.2.1 n dn.predecessor_mem
    exact ⟨v,(value n v).mpr ⟨d,G,r,dn.predecessor_mem,nv⟩⟩) unique (fun n _ v hv => by
      obtain_dep ⟨d,G,r,_,nv⟩ := (value n v).mp hv
      exact (r.2.1.bound_l nv).2)
  obtain_dep ⟨e,he,ew⟩ := hw.1.1
  have zw := ze e he ▸ ew
  obtain_dep ⟨d,G,dz,r⟩ := stages z zw
  refine ⟨H,hH,(read z a).mpr ⟨zw,(value z a).mpr ⟨d,G,r,dz.predecessor_mem,r.2.2.1⟩⟩,?_⟩
  intro i j x y ji ix jy
  obtain_dep ⟨d,G,r,jd,jy'⟩ := (value j y).mp ((read j y).mp jy).2
  have id := r.1.transitive j jd i ji.predecessor_mem
  obtain_dep ⟨v,vX,iv⟩ := r.2.1.2.1 i id
  have eq := unique i ((read i x).mp ix).1 v x ((value i v).mpr ⟨d,G,r,id,iv⟩) ((read i x).mp ix).2
  exact eq ▸ r.2.2.2 i id j jd ji v vX y (r.2.1.bound_l jy').2 iv jy'

end YesMetaZFC.SetTheory
