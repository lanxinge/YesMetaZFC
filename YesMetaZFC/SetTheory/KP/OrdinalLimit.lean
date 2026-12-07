import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.KP.Finite
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 弱理论中的实际极限序数界 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

section Syntax
variable (kp : M.Models KP)

private set_predicate Kp_succ_run_d / kp_succ_run_m (a z d U F) in M using kp, kp.1 :=
  ⟪KP.ord0_sat_l(d) ∧ KP.ord0_sat_l(U) ∧ fn0_sat_l(d,U,F) ∧ rd_entry0_sat_l(z,a,F) ∧
    ∀ i ∈ d, ∀ j ∈ d, KP.succ0_sat_l(j,i) → ∀ x ∈ U, ∀ y ∈ U,
      rd_entry0_sat_l(i,x,F) → rd_entry0_sat_l(j,y,F) → KP.succ0_sat_l(y,x)⟫

private set_predicate Kp_succ_value_d / kp_succ_value_m (a z n v) in M using kp, kp.1 :=
  ⟪∃ d U F, Kp_succ_run_d(a,z,d,U,F) ∧ n ∈ d ∧ rd_entry0_sat_l(n,v,F)⟫

end Syntax

private theorem kp_succ_run_delta_l {n} (a z d U F : Term n) :
    (kp_succ_run_m a z d U F).IsDelta0 :=
  .conj (KP.ord0_delta_l _) <| .conj (KP.ord0_delta_l _) <| .conj (fn0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .forallMem _ <| .forallMem _ <| .imp (KP.succ0_delta_l ..) <|
      .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
        .imp (rd_entry0_delta_l ..) (KP.succ0_delta_l ..)

/-- 从给定序数起取内部有限个后继。所有有限计算都有实际函数图，
    以 Σ₁ 收集界住端值，再对精确端值取并，得到严格更大的极限序数。 -/
theorem kp_ordinal_limit_above_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {ω a : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal a) :
    ∃ b, M.IsLimitOrdinal b ∧ M.mem a b := by
  let I := kp_pair_l kp
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => z),fun _ => z⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .existsE <| .existsE <| .existsE <| .existsE <|
      .conj (kp_succ_run_m (.bound 5) (.bound 6) (.bound 3) (.bound 2) (.bound 1)) <|
        .conj (KP.succ0_m (.bound 3) (.bound 4)) <|
          .conj (KP.succ0_m (.bound 2) .newest) (rd_entry0_m (.bound 4) .newest (.bound 1)) }
  have stage n : φ.denote ρ n ↔ ∃ d U F v, Kp_succ_run_d a z d U F ∧
      M.SuccessorOf d n ∧ M.SuccessorOf U v ∧ Rd_entry_d n v F := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kp_succ_run_sat_l kp, KP.succ0_sat_l kp.1,rd_entry0_sat_l kp.1]
    rfl
  have stages n (hn : M.mem n ω) :
      ∃ d U F v, Kp_succ_run_d a z d U F ∧ M.SuccessorOf d n ∧ M.SuccessorOf U v ∧ Rd_entry_d n v F := by
    apply (stage n).mp
    refine hw.induction (fun n => φ.denote ρ n) (sep φ ρ ω) ?_ ?_ n hn
    · intro e he
      have eq := kp.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x))
      subst e
      obtain_dep ⟨d,od,dz⟩ := KP.ordinal_successor_l kp (Structure.IsOrdinal.of_no_members hz)
      obtain_dep ⟨U,oU,Ua⟩ := KP.ordinal_successor_l kp oa
      obtain_dep ⟨F,ff,entry⟩ := (Structure.IsSequenceOfLength.empty I hz).exists_append kp I od dz (value := a)
      have atz : Rd_entry_d z a F := (entry z a).mpr (.inr ⟨rfl,rfl⟩)
      have read i x (ix : Rd_entry_d i x F) : i = z ∧ x = a :=
        ((entry i x).mp ix).resolve_left (fun ⟨p,_,hp⟩ => hz p hp)
      have typed : M.IsSetFunctionFromTo I F d U := ⟨ff.2.1,ff.2.2,fun i hi => by
        obtain_dep ⟨x,ix⟩ := (ff.2.2 i).mp hi
        exact ⟨x,(read i x ix).2.symm ▸ Ua.predecessor_mem,ix⟩⟩
      apply (stage z).mpr
      refine_pack ⟨d,U,F,a,⟨od,oU,fn0_of_function_l kp typed,atz,?_⟩,dz,Ua,atz⟩
      intro i _ j _ succ x _ y _ ix jy
      have iz := (read i x ix).1
      have jz := (read j y jy).1
      subst i j
      exact (hz z succ.predecessor_mem).elim
    · intro n _ ih m mn
      obtain_dep ⟨d,U,F,v,run,dn,Uv,nv⟩ := (stage n).mp ih
      have eq := Structure.SuccessorOf.eq kp.1 dn mn
      subst d
      obtain_dep ⟨s,os,sm⟩ := KP.ordinal_successor_l kp run.1
      obtain_dep ⟨V,oV,VU⟩ := KP.ordinal_successor_l kp run.2.1
      have ff := fn0_function_l kp run.2.2.1
      obtain_dep ⟨G,gg,entry⟩ := (show M.IsSequenceOfLength I F m from ⟨run.1,ff.1,ff.2.1⟩).exists_append kp I os sm
        (value := U)
      have mU : Rd_entry_d m U G := (entry m U).mpr (.inr ⟨rfl,rfl⟩)
      have typed : M.IsSetFunctionFromTo I G s V := ⟨gg.2.1,gg.2.2,fun i hi => by
        obtain_dep ⟨x,ix⟩ := (gg.2.2 i).mp hi
        refine ⟨x,?_,ix⟩
        rcases (entry i x).mp ix with old | ⟨_,rfl⟩
        · exact (VU x).mpr (.inl (ff.output_mem_of_pairMember old))
        · exact VU.predecessor_mem⟩
      apply (stage m).mpr
      refine_pack ⟨s,V,G,U,⟨os,oV,fn0_of_function_l kp typed,(entry z a).mpr (.inl run.2.2.2.1),?_⟩,sm,VU,mU⟩
      intro i _ j _ succ x _ y _ ix jy
      rcases (entry j y).mp jy with jy | ⟨ej,ey⟩
      · have jm := ff.input_mem_of_pairMember jy
        rcases (entry i x).mp ix with ix | ⟨ei,_⟩
        · exact run.2.2.2.2 i (ff.input_mem_of_pairMember ix) j jm succ
            x (ff.output_mem_of_pairMember ix) y (ff.output_mem_of_pairMember jy) ix jy
        · exact (KP.mem_irrefl_d kp m (run.1.transitive j jm m (ei ▸ succ.predecessor_mem))).elim
      · subst j y
        have ei := Structure.SuccessorOf.predecessor_eq kp.1 (run.1.mem succ.predecessor_mem) succ mn
        subst i
        have ix := ((entry n x).mp ix).resolve_right (fun e => KP.mem_irrefl_d kp m (e.1 ▸ mn.predecessor_mem))
        have ex := ff.1.2 n x v ix nv
        exact ex.symm ▸ Uv
  let χ : UnarySchema 2 := {
    code := closedₛ .forallE <| .forallE <|
      .imp (kp_succ_value_m (.bound 3) (.bound 4) (.bound 2) (.bound 1)) <|
        .imp (kp_succ_value_m (.bound 3) (.bound 4) (.bound 2) .newest) <|
          Formula.extensionalEq (.bound 1) .newest }
  have agree n : χ.denote ρ n ↔ ∀ v w, Kp_succ_value_d a z n v → Kp_succ_value_d a z n w → v = w := by
    simp only [χ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      kp_succ_value_sat_l kp,Formula.satisfies_extensionalEq_iff_eq kp.1]
    rfl
  have uniq n (hn : M.mem n ω) : ∀ v w, Kp_succ_value_d a z n v → Kp_succ_value_d a z n w → v = w := by
    apply (agree n).mp
    refine hw.induction (fun n => χ.denote ρ n) (sep χ ρ ω) ?_ ?_ n hn
    · intro e he
      have eq := kp.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x))
      subst e
      apply (agree z).mpr
      rintro v w ⟨d,U,F,run,_,zv⟩ ⟨d',U',F',run',_,zw'⟩
      exact ((fn0_function_l kp run.2.2.1).1.2 z v a zv run.2.2.2.1).trans
        ((fn0_function_l kp run'.2.2.1).1.2 z w a zw' run'.2.2.2.1).symm
    · intro n _ ih m mn
      apply (agree m).mpr
      rintro v w ⟨d,U,F,run,md,mv⟩ ⟨d',U',F',run',md',mw⟩
      have nd := run.1.transitive m md n mn.predecessor_mem
      have nd' := run'.1.transitive m md' n mn.predecessor_mem
      obtain_dep ⟨x,xU,nx⟩ := run.2.2.1.2.1 n nd
      obtain_dep ⟨y,yU,ny⟩ := run'.2.2.1.2.1 n nd'
      have sx := run.2.2.2.2 n nd m md mn x xU v (run.2.2.1.bound_l mv).2 nx mv
      have sy := run'.2.2.2.2 n nd' m md' mn y yU w (run'.2.2.1.bound_l mw).2 ny mw
      have e := (agree n).mp ih x y ⟨d,U,F,run,nd,nx⟩ ⟨d',U',F',run',nd',ny⟩
      exact Structure.SuccessorOf.eq kp.1 sx (e.symm ▸ sy)
  have total n (hn : M.mem n ω) : ∃ v, Kp_succ_value_d a z n v := by
    obtain_dep ⟨d,U,F,v,run,dn,_,nv⟩ := stages n hn
    exact_pack ⟨v,d,U,F,run,dn.predecessor_mem,nv⟩
  let ψ : S1_binary 2 := ⟨{
    code := closedₛ Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      .conj (kp_succ_run_m (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest) <|
        .conj (.mem (.bound 5) (.bound 2)) (rd_entry0_m (.bound 5) (.bound 4) .newest)
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _
      (.conj (kp_succ_run_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..))))) }⟩
  have matrix n v W : ψ.matrix.toUnarySchema.denote ((ρ.push n).push v) W ↔
      ∃ d, M.mem d W ∧ ∃ U, M.mem U W ∧ ∃ F, M.mem F W ∧
        Kp_succ_run_d a z d U F ∧ M.mem n d ∧ Rd_entry_d n v F := by
    simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kp_succ_run_sat_l kp,
      Formula.satisfies_mem_iff,rd_entry0_sat_l kp.1]
    rfl
  obtain ⟨B,collect⟩ := KP.s1_collection_l kp ψ ρ ω (fun n hn => by
    obtain_dep ⟨v,d,U,F,r,nd,nv⟩ := total n hn
    obtain_dep ⟨W,w⟩ := kp_finite_cover_l kp [d,U,F]
    exact ⟨v,(ψ.sat_l ρ n v).mpr ⟨W,(matrix n v W).mpr
      ⟨d,(w d (by simp)).2,U,(w U (by simp)).2,F,(w F (by simp)).2,r,nd,nv⟩⟩⟩)
  have cap n (hn : M.mem n ω) v (nv : Kp_succ_value_d a z n v) : M.mem v B := by
    obtain_dep ⟨w,wB,W,_,hW⟩ := collect n hn
    obtain_dep ⟨d,_,U,_,F,_,r,nd,nw⟩ := (matrix n w W).mp hW
    exact (uniq n hn v w nv ⟨d,U,F,r,nd,nw⟩).symm ▸ wB
  let η := ρ.push ω
  let σ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) <| kp_succ_value_m (.bound 3) (.bound 4) .newest (.bound 1) }
  obtain_dep ⟨D,hD⟩ := sep σ η B
  have values v : M.mem v D ↔ ∃ n, M.mem n ω ∧ Kp_succ_value_d a z n v := by
    have sat : σ.denote η v ↔ ∃ n, M.mem n ω ∧ Kp_succ_value_d a z n v := by
      simp only [σ,schema_eval,Formula.satisfies_existsMem_iff,kp_succ_value_sat_l kp]
      rfl
    exact ((hD v).trans (and_congr_right fun _ => sat)).trans
      ⟨And.right,fun ⟨n,hn,nv⟩ => ⟨cap n hn v nv,n,hn,nv⟩⟩
  have next v (vD : M.mem v D) : ∃ w, M.mem w D ∧ M.SuccessorOf w v := by
    obtain_dep ⟨n,hn,nv⟩ := (values v).mp vD
    obtain_dep ⟨m,mn,hm⟩ := hw.1.2 n hn
    obtain_dep ⟨w,d,U,F,r,md,mw⟩ := total m hm
    have nd := r.1.transitive m md n mn.predecessor_mem
    obtain_dep ⟨x,xU,nx⟩ := r.2.2.1.2.1 n nd
    have ex := uniq n hn x v ⟨d,U,F,r,nd,nx⟩ nv
    have sw := r.2.2.2.2 n nd m md mn x xU w (r.2.2.1.bound_l mw).2 nx mw
    exact ⟨w,(values w).mpr ⟨m,hm,d,U,F,r,md,mw⟩,ex ▸ sw⟩
  obtain_dep ⟨b,hb⟩ := KP.exists_union kp D
  have ordD v (hv : M.mem v D) : M.IsOrdinal v := by
    obtain_dep ⟨n,_,d,U,F,r,_,nv⟩ := (values v).mp hv
    exact r.2.1.mem (r.2.2.1.bound_l nv).2
  have ob : M.IsOrdinal b := KP.ordinal_of_transitive_l kp (fun v vb w wv => by
    obtain_dep ⟨u,uD,vu⟩ := (hb v).mp vb
    exact (hb w).mpr ⟨u,uD,(ordD u uD).transitive v vu w wv⟩)
    (fun v vb => by
      obtain_dep ⟨u,uD,vu⟩ := (hb v).mp vb
      exact (ordD u uD).mem vu)
  obtain_dep ⟨v,d,U,F,r,zd,zv⟩ := total z zw
  have eq := (fn0_function_l kp r.2.2.1).1.2 z v a zv r.2.2.2.1
  have aD := (values a).mpr ⟨z,zw,d,U,F,r,zd,eq ▸ zv⟩
  obtain_dep ⟨w,wD,wa⟩ := next a aD
  have ab := (hb a).mpr ⟨w,wD,wa.predecessor_mem⟩
  refine ⟨b,⟨ob,⟨a,ab⟩,?_⟩,ab⟩
  intro y hy
  obtain_dep ⟨v,vD,yv⟩ := (hb y).mp hy
  obtain_dep ⟨w,wD,wv⟩ := next v vD
  exact ⟨v,(hb v).mpr ⟨w,wD,wv.predecessor_mem⟩,yv⟩

end YesMetaZFC.SetTheory
