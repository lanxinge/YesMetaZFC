import YesMetaZFC.SetTheory.Pmax.Closure.NameRunCount
import YesMetaZFC.SetTheory.Pmax.Closure.StageColumnTables

section _merged_0_NameRunSyntax
/-! # 名称运行的原生阶段判据 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

theorem cl_name_counted_sat_l (ext : Extensional M) {d} (ρ : Env M d) (ω x : Term d) :
    Formula.satisfies ρ (kh_counted_m ω x) ↔ Kh_counted_d (ω.eval ρ) (x.eval ρ) := by
  simp only [kh_counted_m,Kh_counted_d,Formula.satisfies_exists_iff,kc_cover_sat_l ext,
    Definitional.Term.eval_weaken,Term.eval_bound_one_push,Definitional.Term.eval_newest]
  rfl

private theorem cl_name_hc_truth_l (ext : Extensional M) {n d} (φ : Kh_form_m n)
    (ρ : Env M d) (v : Fin n → Term d) (ω A : Term d) :
    Formula.satisfies ρ (φ.native_l v ω A) ↔
      Kh_truth_d (A.eval ρ) (Kh_counted_d (ω.eval ρ)) φ (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff ..
  | equal i j => exact Formula.satisfies_extensionalEq_iff_eq ext ρ ..
  | member i j => exact Formula.satisfies_mem_iff ..
  | holds i => exact Formula.satisfies_mem_iff ..
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ v ω A))
  | conj _ _ ih jh => exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ρ v ω A) (jh ρ v ω A))
  | existsE ψ ih =>
    let w := Fin.cases (motive := fun _ => Term (d+1)) .newest (fun i => (v i).weaken)
    refine (Formula.satisfies_exists_iff ..).trans (exists_congr fun x => ?_)
    have slots : (fun i => (w i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
      funext (Fin.cases rfl (fun i => Definitional.Term.eval_weaken ..))
    exact (Formula.satisfies_conj_iff ..).trans (and_congr
      (by simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
        cl_name_counted_sat_l ext (ρ.push x) ω.weaken .newest)
      (by simpa only [Definitional.Term.eval_weaken,slots] using ih (ρ.push x) w ω.weaken A.weaken))

noncomputable def cl_name_bit_m {n} (ω A z f g p α i : Term n) : Formula 1 n :=
  co_name_stage_form_l.native_l (fun j => [ω,z,f,g,p,α,i].get j) ω A

theorem cl_name_bit_m_freeClosed {n} (ω A z f g p α i : Term n)
    (hω : ω.freeSupport = []) (hA : A.freeSupport = []) (hz : z.freeSupport = [])
    (hf : f.freeSupport = []) (hg : g.freeSupport = []) (hp : p.freeSupport = [])
    (hα : α.freeSupport = []) (hi : i.freeSupport = []) : (cl_name_bit_m ω A z f g p α i).FreeClosed :=
  co_name_stage_form_l.native_closed_l _ _ _
    (Fin.cases hω (Fin.cases hz (Fin.cases hf (Fin.cases hg (Fin.cases hp (Fin.cases hα
      (Fin.cases hi (fun j => j.elim0)))))))) hω hA

theorem cl_name_bit_sat_l (ext : Extensional M) {d} (ρ : Env M d) (ω A z f g p α i : Term d) :
    Formula.satisfies ρ (cl_name_bit_m ω A z f g p α i) ↔
      Kh_truth_d (A.eval ρ) (Kh_counted_d (ω.eval ρ)) co_name_stage_form_l
        (fun j => [ω.eval ρ,z.eval ρ,f.eval ρ,g.eval ρ,p.eval ρ,α.eval ρ,i.eval ρ].get j) := by
  have vals : (fun j : Fin 7 => ([ω,z,f,g,p,α,i].get j).eval ρ) =
      (fun j : Fin 7 => [ω.eval ρ,z.eval ρ,f.eval ρ,g.eval ρ,p.eval ρ,α.eval ρ,i.eval ρ].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun j => j.elim0))))))))
  simpa only [cl_name_bit_m,vals] using cl_name_hc_truth_l ext co_name_stage_form_l ρ
    (fun j => [ω,z,f,g,p,α,i].get j) ω A

attribute [local simp] kh_counted_closed_l cl_name_bit_m_freeClosed

variable (k : M.Models KP)
local notation "I" => kp_pair_l k

set_predicate Cl_name_coords_d / cl_name_coords_m (ω p D J a κ) in M using k,k.1 :=
  ⟪rt_tuple0_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ Cl_upper_height_d(D,ω,κ)⟫

theorem cl_name_coords_delta_l {n} (ω p D J a κ : Term n) : (cl_name_coords_m ω p D J a κ).IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (cl_height0_delta_l ..)

set_predicate Cl_name_read_d / cl_name_read_m (F i p e) in M :=
  ⟪∃ r, rd_entry0_sat_l(i,r,F) ∧ kpair0_sat_l(r,p,e)⟫

/-- 到期正集读取原准备行的同一份调度表及旧运行值。 -/
set_predicate Cl_name_tape_request_d / cl_name_tape_request_m (ω S F δ i p b) in M :=
  ⟪∃ n ∈ ω, ∃ t U e, kpair0_sat_l(t,i,n) ∧ rd_entry0_sat_l(t,U,S) ∧ δ ∈ U ∧
    Cl_name_read_d(F,i,p,e) ∧ rd_entry0_sat_l(n,b,e)⟫

set_predicate Cl_name_height_union_d / cl_name_height_union_m (ω F β δ) in M using k :=
  ⟪∀ x, x ∈ δ ↔ ∃ i ∈ β, ∃ p e D J a κ,
    Cl_name_read_d(F,i,p,e) ∧ Cl_name_coords_d(ω,p,D,J,a,κ) ∧ x ∈ κ⟫

/-- 极限步的旧正集兑现以实际上行中保存的普通档案为证。 -/
set_predicate Cl_name_hit_d / cl_name_hit_m (ω z δ D J a κ p b) in M using k,k.1 :=
  ⟪∃ v : 19, (⋀ᶠ j : 19, v[j] ∈ D) ∧ Cl_limit_record_d(ω,z,κ,a,p,v) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[18] ,J) ∧ ∃ y, rd_entry0_sat_l(b,y,v[14] ) ∧ δ ∈ y⟫

set_predicate Cl_name_limit_law_d / cl_name_limit_law_m (ω z K S F β D J a κ) in M using k,k.1 :=
  ⟪KP.limit0_sat_l(β) → ∃ δ ∈ K, Cl_name_height_union_d(ω,F,β,δ) ∧
    ∀ i p b, Cl_name_tape_request_d(ω,S,F,δ,i,p,b) → Cl_name_hit_d(ω,z,δ,D,J,a,κ,p,b)⟫

/-- 一步同时登记条件和正集枚举。旧前段通过原递归图的限制读入。 -/
set_predicate Cl_name_run_step_d / cl_name_run_step_m (ω K z A f g o t S p₀ F r) in M using k,k.1,I :=
  ⟪∃ β ∈ K, ∃ p e D J a κ T, esp_domain(β,F) ∧ kpair0_sat_l(r,p,e) ∧
    cl_name_counted_sat_l(ω,p) ∧ cl_name_counted_sat_l(ω,e) ∧
    Cl_name_coords_d(ω,p,D,J,a,κ) ∧ β ∈ κ ∧ Cl_name_enum_d(ω,D,κ,J,T,e) ∧
    cl_name_bit_sat_l(ω,A,z,f,g,p,p,t) ∧
    (Formula.satisfies_extensionalEq_iff_eq(β,z) → Formula.satisfies_extensionalEq_iff_eq(p,p₀)) ∧
    (∀ i q h, Cl_name_read_d(F,i,q,h) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(p,q) ∧ cl_name_bit_sat_l(ω,A,z,f,g,p,q,t)) ∧
    (∀ i ∈ β, KP.succ0_sat_l(β,i) →
      cl_name_bit_sat_l(ω,A,z,f,g,p,i,o) ∨ cl_name_bit_sat_l(ω,A,z,f,g,p,i,z)) ∧
    Cl_name_limit_law_d(ω,z,K,S,F,β,D,J,a,κ)⟫

/-- 递归只使用在模型内部可直接求值的一条公式。 -/
noncomputable def cl_name_run_schema_l : BinarySchema 10 where
  code := closedₛ[cl_name_run_step_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] cl_name_run_step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest

theorem cl_name_run_schema_sat_l (ρ : Env M 10) (F r : M.Domain) :
    cl_name_run_schema_l.denote ρ F r ↔ Cl_name_run_step_d k (ρ.bound 0) (ρ.bound 1)
      (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8)
      (ρ.bound 9) F r := by
  simp only [cl_name_run_schema_l, schema_read]
  exact cl_name_run_step_sat_l k (ρ.push F |>.push r) ..

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NameRunSyntax

section _merged_1_NameRunFrames
/-! # 从同一份原生名称运行读取条件列和全正集枚举列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (k : M.Models KP)
local notation "J" => kp_pair_l k

/-- 每个递归值使用的前段正是全图在当前指标处的实际限制。 -/
theorem cl_name_run_at_l {ρ : Env M 10} {F β i r : M.Domain}
    (run : M.IsRecursiveSequence J (cl_name_run_schema_l.denote ρ) F β) (ir : Rd_entry_d i r F) :
    ∃ G, M.IsRestrictionOf J G F i ∧ M.mem i (ρ.bound 1) ∧
      ∃ p e D U a κ T, KPair_d M r p e ∧ Kh_counted_d (ρ.bound 0) p ∧ Kh_counted_d (ρ.bound 0) e ∧
        Cl_name_coords_d (ρ.bound 0) p D U a κ ∧ M.mem i κ ∧ Cl_name_enum_d (ρ.bound 0) D κ U T e ∧
        Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
          (fun j => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,p,ρ.bound 7].get j) ∧
        (i = ρ.bound 2 → p = ρ.bound 9) ∧
        (∀ j q h, Cl_name_read_d G j q h → p ≠ q ∧
          Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
            (fun j => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,q,ρ.bound 7].get j)) ∧
        (∀ j, M.mem j i → M.SuccessorOf i j →
          Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
            (fun l => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,j,ρ.bound 6].get l) ∨
          Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
            (fun l => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,j,ρ.bound 2].get l)) ∧
        Cl_name_limit_law_d (ρ.bound 0) (ρ.bound 2) (ρ.bound 1) (ρ.bound 8) G i D U a κ := by
  have hi := (run.1.2.2 i).mpr ⟨r,ir⟩
  obtain_dep ⟨G,cut,law⟩ := run.2 i hi r ir
  obtain_dep ⟨j,jK,p,e,D,U,a,κ,T,dom,rest⟩ := (cl_name_run_schema_sat_l k ρ G r).mp law
  have same := k.1.eq_of_same_members j i fun t => (dom t).trans ((run.1.restriction hi cut).2.2 t).symm
  subst j
  exact_pack ⟨G,cut,jK,p,e,D,U,a,κ,T,rest⟩

/-- 对实际运行前段投影两次，两个列的逐项配对值精确恢复原阶段。 -/
theorem cl_name_run_columns_l {ρ : Env M 10} {F β : M.Domain}
    (run : M.IsRecursiveSequence J (cl_name_run_schema_l.denote ρ) F β) :
    ∃ C E, M.IsSequenceOfLength J C β ∧ M.IsSequenceOfLength J E β ∧
      ∀ i p e, Cl_name_read_d F i p e ↔ Rd_entry_d i p C ∧ Rd_entry_d i e E := by
  obtain_dep ⟨C,cf,cd,c⟩ := cl_pair_column_l k run.1.2.1 run.1.2.2 false
  obtain_dep ⟨E,ef,ed,e⟩ := cl_pair_column_l k run.1.2.1 run.1.2.2 true
  refine ⟨C,E,⟨run.1.1,cf,cd⟩,⟨run.1.1,ef,ed⟩,fun i p a => ⟨?_,?_⟩⟩
  · rintro ⟨r,ir,tag⟩
    exact ⟨(c i p).mpr ⟨r,ir,(rp_proj_pair_l k.1 tag false).mpr rfl⟩,
      (e i a).mpr ⟨r,ir,(rp_proj_pair_l k.1 tag true).mpr rfl⟩⟩
  · rintro ⟨ip,ia⟩
    obtain_dep ⟨r,ir,rp⟩ := (c i p).mp ip
    obtain_dep ⟨s,is,sa⟩ := (e i a).mp ia
    have eq := run.1.2.1.2 i s r is ir
    subst s
    obtain_dep ⟨_,_,_,p',a',_,_,_,_,_,tag,_⟩ := cl_name_run_at_l k run ir
    have ep : p = p' := (rp_proj_pair_l k.1 tag false).mp rp
    have ea : a = a' := (rp_proj_pair_l k.1 tag true).mp sa
    exact ⟨r,ir,ep.symm ▸ ea.symm ▸ tag⟩

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

theorem Co_prepared_q_d.name_counted_iff_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (p : W[Q.src,Q.R].Domain) : Kh_counted_d Q.w p ↔ Kh_counted_in_d Q.D ω p.val := by
  let ρ : Env W[Q.src,Q.R] 2 := ⟨Fin.cases Q.w (fun _ => p),fun _ => p⟩
  have h := (cl_name_counted_sat_l Q.kpD.1 ρ (.bound 0) (.bound 1)).symm.trans
    (kh_counted_native_sat_l Z Q.src Q.transitive ρ (.bound 0) (.bound 1))
  change Kh_counted_d Q.w p ↔ Kh_counted_in_d Q.D Q.w.val p.val at h
  simpa only [Q.omega_eq] using h

/-- 任意内部短递归前段给出同一准备行中的两张内部 HC 列。 -/
theorem Co_prepared_q_d.name_short_columns_l {ω Ω A z X p₀ u x H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    {ρ : Env W[Q.src,Q.R] 10} (w : ρ.bound 0 = Q.w)
    {F β : W[Q.src,Q.R].Domain} (βκ : W[Q.src,Q.R].mem β Q.k)
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F β) :
    ∃ C E : W[Q.src,Q.R].Domain,
      W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C β ∧
      W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) E β ∧
      Kh_counted_in_d Q.D ω C.val ∧ Kh_counted_in_d Q.D ω E.val ∧
      ∀ i p e, Cl_name_read_d F i p e ↔ Rd_entry_d i p C ∧ Rd_entry_d i e E := by
  obtain_dep ⟨C,E,cf,ef,read⟩ := cl_name_run_columns_l Q.kpD run
  have hc {i r p e} (ir : Rd_entry_d i r F) (tag : KPair_d (W[Q.src,Q.R]) r p e) :
      Kh_counted_in_d Q.D ω p.val ∧ Kh_counted_in_d Q.D ω e.val := by
    obtain_dep ⟨_,_,_,p',e',_,_,_,_,_,tag',hp,he,_⟩ := cl_name_run_at_l Q.kpD run ir
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ tag tag'
    exact ⟨(Q.name_counted_iff_l CM p).mp (w ▸ hp),(Q.name_counted_iff_l CM e).mp (w ▸ he)⟩
  have xh i p (ip : Rd_entry_d i p C) : Kh_counted_in_d Q.D ω p.val := by
    obtain_dep ⟨e,ie⟩ := (ef.2.2 i).mp ((cf.2.2 i).mpr ⟨p,ip⟩)
    obtain_dep ⟨r,ir,tag⟩ := (read i p e).mpr ⟨ip,ie⟩
    exact (hc ir tag).1
  have yh i e (ie : Rd_entry_d i e E) : Kh_counted_in_d Q.D ω e.val := by
    obtain_dep ⟨p,ip⟩ := (cf.2.2 i).mp ((ef.2.2 i).mpr ⟨e,ie⟩)
    obtain_dep ⟨r,ir,tag⟩ := (read i p e).mpr ⟨ip,ie⟩
    exact (hc ir tag).2
  exact_pack ⟨C,E,cf,ef,Q.name_run_seq_counted_l CM hw zero hΩ hH βκ cf xh,
    Q.name_run_seq_counted_l CM hw zero hΩ hH βκ ef yh,read⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NameRunFrames
