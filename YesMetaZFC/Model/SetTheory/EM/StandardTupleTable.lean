import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.EM.ParameterReading
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode

/-! # 标准项值的实际有限元组表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 把一个固定源公式在真实元组图上的取值收成集合。头部参数固定，最后一槽读取候选值。 -/
theorem st_tuple_table_l (z : M.Models ZF) {c X R S Y : M.Domain}
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset Y X) {n m : Nat} (φ : Formula 1 (n+m+1)) (cl : φ.FreeClosed)
    (p : Fin m → M.Domain) (hp : ∀ i, M.mem (p i) X) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ V, ∀ (a : Fin n → M.Domain) s y, ∀ ha : ∀ i, M.mem (a i) X,
      Wt_seq_d I a s → M.mem s S → ∀ hy : M.mem y Y,
      (Rd_entry_d s y V ↔ Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l I (R := R) src.1.2.1 a p y ha hp (sub y hy)) φ) := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain ⟨q,hq⟩ := wt_collect_l (fun i : Fin n => num_exists_l k i.val)
  let σ : Env M (n+m+1) := ⟨Pr_values_l q p X,fun _ => X⟩
  let B := n+m+1+2
  let x : Fin B := (Fin.last (n+m)).succ.succ
  let a₀ (i : Fin n) : Fin B := (i.castAdd m).castSucc.succ.succ
  let p₀ (i : Fin m) : Fin B := (i.natAdd n).castSucc.succ.succ
  let s₀ : Fin B := 1
  let y₀ : Fin B := 0
  let body : ∀ d, (Fin B → Term d) → (Fin n → Term d) → Formula 1 d := fun _ e w =>
    .conj (st_conj_m (fun i => rd_entry0_m (e (a₀ i)) (w i) (e s₀)))
      (.conj (st_conj_m (fun i => .mem (w i) (e x)))
        (lr_rel_m φ (e x) (Fin.lastCases (e y₀) (Fin.addCases w (fun i => e (p₀ i))))))
  let ψ : BinarySchema (n+m+1) := {
    code := closedₛ[st_bind_closed_l body (fun _ e w he hw =>
      ⟨st_conj_closed_l _ (fun i => rd_entry0_m_freeClosed _ _ _ (he (a₀ i)) (hw i) (he s₀)),
        st_conj_closed_l _ (fun i => ⟨hw i,he x⟩),
        lr_rel_closed_l φ cl _ _ (he x) (by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.lastCases_last] using he y₀
          · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
            · simpa only [Fin.lastCases_castSucc,Fin.addCases_left] using hw j
            · simpa only [Fin.lastCases_castSucc,Fin.addCases_right] using he (p₀ j))⟩)] st_bind_m n body }
  have read (a : Fin n → M.Domain) s y (ha : ∀ i, M.mem (a i) X)
      (sa : Wt_seq_d I a s) (hy : M.mem y Y) :
      ψ.denote σ s y ↔ Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l I (R := R) src.1.2.1 a p y ha hp (sub y hy)) φ := by
    let ρ := (σ.push s).push y
    let P (w : Fin n → M.Domain) := (∀ i, Rd_entry_d (q i) (w i) s) ∧
      ∃ hw : ∀ i, M.mem (w i) X,
        Definitional.Semantics.satisfies Semantics.interpretation
          (pr_env_l I (R := R) src.1.2.1 w p y hw hp (sub y hy)) φ
    have h := st_bind_sat_l ρ body P (by
      intro d θ e w he _
      have hq₀ i : (e (a₀ i)).eval θ = q i := (he _).trans (by
        change Pr_values_l q p X (i.castAdd m).castSucc = q i
        simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left])
      have hp₀ i : (e (p₀ i)).eval θ = p i := (he _).trans (by
        change Pr_values_l q p X (i.natAdd n).castSucc = p i
        simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right])
      have hx : (e x).eval θ = X := (he _).trans (by
        change Pr_values_l q p X (Fin.last (n+m)) = X
        exact Fin.lastCases_last)
      have hs : (e s₀).eval θ = s := he _
      have hy₀ : (e y₀).eval θ = y := he _
      let v i := (w i).eval θ
      have decode (hv : ∀ i, M.mem (v i) X) :
          Formula.satisfies θ (lr_rel_m φ (e x)
            (Fin.lastCases (e y₀) (Fin.addCases w (fun i => e (p₀ i))))) ↔
            Definitional.Semantics.satisfies Semantics.interpretation
              (pr_env_l I (R := R) src.1.2.1 v p y hv hp (sub y hy)) φ := by
        apply lr_rel_decode_l I src.1 src.2 tr φ cl _ θ _ _ hx
        intro i
        refine Fin.lastCases (by simpa only [pr_env_l,Pr_values_l,Fin.lastCases_last] using hy₀) (fun j => ?_) i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left,v]
        · simpa only [pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right] using hp₀ j
      change (_ ∧ (_ ∧ _)) ↔ P v
      simp only [st_conj_sat_l,P,v]
      have fst : (∀ i, Formula.satisfies θ (rd_entry0_m (e (a₀ i)) (w i) (e s₀))) ↔
          ∀ i, Rd_entry_d (q i) (v i) s := forall_congr' fun i => by
        rw [rd_entry0_sat_l z.1,hq₀,hs]
      have typed : (∀ i, Formula.satisfies θ (.mem (w i) (e x))) ↔ ∀ i, M.mem (v i) X :=
        forall_congr' fun i => by rw [Formula.satisfies_mem_iff,hx]
      exact and_congr fst ⟨fun ⟨hv,h⟩ => ⟨typed.mp hv,(decode (typed.mp hv)).mp h⟩,
        fun ⟨hv,h⟩ => ⟨typed.mpr hv,(decode hv).mpr h⟩⟩)
    simp only [schema_read, ψ]
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨w,hw,wx,v⟩
      have eq : w = a := funext fun i => by
        obtain ⟨j,hj,e⟩ := (sa.entries (q i) (w i)).mp (hw i)
        have ij : j = i := Fin.ext (num_injective_l k hj (hq i))
        exact ij ▸ e.symm
      subst w
      exact v
    · intro v
      exact ⟨a,fun i => (sa.entries _ _).mpr ⟨i,hq i,rfl⟩,ha,v⟩
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct z I S Y
  obtain ⟨V,sep⟩ := ZF.separation_exists_d z (UnarySchema.relationMember kpair_convention_l ψ) σ D
  refine ⟨V,fun a s y ha sa hs hy => ⟨?_,?_⟩⟩
  · rintro ⟨d,code,hd⟩
    obtain ⟨s',y',code',h⟩ := (Formula.satisfies_relationMember_iff I ψ σ d).mp ((sep d).mp hd).2
    obtain ⟨rfl,rfl⟩ := I.injective code' code
    exact (read a _ _ ha sa hy).mp h
  · intro v
    obtain ⟨d,code⟩ := I.total s y
    exact ⟨d,code,(sep d).mpr ⟨(prod d).mpr ⟨s,hs,y,hy,code⟩,
      (Formula.satisfies_relationMember_iff I ψ σ d).mpr ⟨s,y,code,(read a s y ha sa hy).mpr v⟩⟩⟩

end YesMetaZFC.SetTheory.Internal
