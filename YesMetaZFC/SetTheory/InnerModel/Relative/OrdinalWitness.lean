import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalDefinition
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 相对构造模型的最小序数见证 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ja_real_value_d / ja_real_value_m (ω B b q x) in M using I :=
  ⟪∃ s p, Oa_seq_d(B, s) ∧ rs_code_sat_l(ω, s, b) ∧ kpair0_sat_l(p, B, s) ∧ Ob_eval_d(q, p, x)⟫

theorem Ja_real_value_d.unique_l (z : M.Models ZF) {ω B b q x y : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B)
    (hx : Ja_real_value_d (kp_pair_l (ZF.modelsKP z)) ω B b q x)
    (hy : Ja_real_value_d (kp_pair_l (ZF.modelsKP z)) ω B b q y) : x = y := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨s,p,hs,sb,pair,vx⟩ := hx
  obtain_dep ⟨t,r,ht,tb,pair',vy⟩ := hy
  obtain_dep ⟨n,_,fs⟩ := (oa_seq_decode_l z space.1).mp hs
  obtain_dep ⟨m,_,ft⟩ := (oa_seq_decode_l z space.1).mp ht
  have seq := rs_code_unique_l z space fs ft sb tb
  subst t
  have eq := kpair_unique_l M z.1 pair pair'
  subst r
  exact ob_eval_unique_l I z vx vy

/-- 原 OD(B) 码可以用一个实际实数加一个实际序数读出。 -/
theorem ja_real_value_total_l (z : M.Models ZF) {ω B x : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B) (hx : Op_d B x) :
    ∃ b q, M.mem b B ∧ M.IsOrdinal q ∧ Ja_real_value_d (kp_pair_l (ZF.modelsKP z)) ω B b q x := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨n,s,p,hn,fs,pair,defn⟩ := (op_statement_l z space.1).mp hx
  obtain_dep ⟨b,hb,read⟩ := rs_code_exists_l z space hn fs
  obtain_dep ⟨q,val⟩ := (ob_code_l I z).mp defn
  have ord : M.IsOrdinal q := val.elim fun _ v => od_eval_ordinal_l I z v.1
  exact_pack ⟨b,q,hb,ord,s,p,(oa_seq_decode_l z space.1).mpr ⟨n,hn,fs⟩,read,pair,val⟩

section
variable (I : kpair_convention_l.Interpretation M) {n : Nat} (φ : UnarySchema n)

set_predicate Ja_real_search_d / ja_real_search_m (v:assign[n] ω B q) in M using I, φ
    satisfies ja_real_search_read_l :=
  ⟪∃ b, b ∈ B ∧ (∃ x, Ja_real_value_d(ω, B, b, q, x) ∧ pred_sat_l(v, x))⟫

variable (hKP : M.Models KP)

set_predicate Ja_real_least_d / ja_real_least_m (v:assign[n] ω B q) in M using I, φ, hKP, hKP.1 :=
  ⟪KP.ord0_sat_l(q) ∧ Ja_real_search_d(v, ω, B, q) ∧ (∀ t, t ∈ q → ¬ Ja_real_search_d(v, ω, B, t))⟫

end

theorem ja_real_search_closed_l {n d} (φ : UnarySchema n) (v : Fin n → Term d) (ω B q : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hω : ω.freeSupport = []) (hB : B.freeSupport = [])
    (hq : q.freeSupport = []) : (ja_real_search_m φ v ω B q).FreeClosed :=
  ja_real_search_m_freeClosed φ v ω B q hv hω hB hq

theorem ja_real_search_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {n d} (σ : Env M d) (φ : UnarySchema n) (v : Fin n → Term d) (ω B q : Term d) :
    Formula.satisfies σ (ja_real_search_m φ v ω B q) ↔
      ∃ b, M.mem b (B.eval σ) ∧ ∃ x, Ja_real_value_d I (ω.eval σ) (B.eval σ) b (q.eval σ) x ∧
        φ.denote (⟨fun i => (v i).eval σ,σ.free⟩ : Env M n) x :=
  ja_real_search_read_l I φ hE σ v ω B q

theorem ja_real_least_closed_l {n d} (φ : UnarySchema n) (v : Fin n → Term d) (ω B q : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hω : ω.freeSupport = []) (hB : B.freeSupport = [])
    (hq : q.freeSupport = []) : (ja_real_least_m φ v ω B q).FreeClosed :=
  ja_real_least_m_freeClosed φ v ω B q hv hω hB hq

/-- 把最小序数见证写成一条统一的源公式。参数保持原样，只有真实实数码最后任取。 -/
theorem ja_real_least_l (z : M.Models ZF) {ω B : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B) (cover : ∀ x, Op_d B x)
    {n} (φ : UnarySchema n) (ρ : Env M n) (yes : ∃ x, φ.denote ρ x) :
    ∃ q b x, M.mem b B ∧ φ.denote ρ x ∧
      Ja_real_value_d (kp_pair_l (ZF.modelsKP z)) ω B b q x ∧
      ∀ y, Formula.satisfies (((ρ.push B).push ω).push y)
        (ja_real_least_m φ (fun i => .bound ⟨i.val + 3,by omega⟩) (.bound 1) (.bound 2) .newest) ↔ y = q := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let τ := (ρ.push B).push ω
  let v (i : Fin n) : Term (n+2+1) := .bound ⟨i.val + 3,by omega⟩
  let ψ : UnarySchema (n+2) := {
    code := closedₛ[ja_real_search_closed_l φ v _ _ _ (fun _ => rfl) rfl rfl rfl] ja_real_search_m φ v (.bound 1) (.bound 2) .newest }
  let P q := ∃ b, M.mem b B ∧ ∃ x, Ja_real_value_d I ω B b q x ∧ φ.denote ρ x
  have read q : ψ.denote τ q ↔ P q := readₛ ja_real_search_sat_l I z.1 (τ.push q) φ v (.bound 1) (.bound 2) .newest
  obtain_dep ⟨x,hx⟩ := yes
  obtain_dep ⟨b,q,hb,oq,val⟩ := ja_real_value_total_l z space (cover x)
  obtain_dep ⟨q₀,oq₀,hit,min⟩ := ZF.ordinal_min_l z ψ τ oq ((read q).mpr ⟨b,hb,x,val,hx⟩)
  obtain_dep ⟨b₀,hb₀,x₀,val₀,hx₀⟩ := (read q₀).mp hit
  have least y : Formula.satisfies (τ.push y) (ja_real_least_m φ v (.bound 1) (.bound 2) .newest) ↔
      M.IsOrdinal y ∧ P y ∧ ∀ r, M.mem r y → ¬ P r := by
    simp only [ja_real_least_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,
      KP.ord0_sat_l kp,ja_real_search_sat_l I z.1,Definitional.Term.eval_weaken]
    rfl
  refine_pack ⟨q₀,b₀,x₀,hb₀,hx₀,val₀,fun y => (least y).trans ⟨?_,?_⟩⟩
  · rintro ⟨oy,hit',min'⟩
    rcases Structure.IsOrdinal.trichotomy z.1 oy oq₀ (KP.difference_exists_d kp)
        (KP.intersection_exists_d kp y q₀) with eq | lt | gt
    · exact z.1.eq_of_same_members y q₀ eq
    · exact (min y lt ((read y).mpr hit')).elim
    · exact (min' q₀ gt ⟨b₀,hb₀,x₀,val₀,hx₀⟩).elim
  · intro eq
    subst y
    exact ⟨oq₀,⟨b₀,hb₀,x₀,val₀,hx₀⟩,fun r hr h => min r hr ((read r).mpr h)⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
