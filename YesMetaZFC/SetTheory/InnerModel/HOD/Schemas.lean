import YesMetaZFC.SetTheory.InnerModel.HOD.Relative
import YesMetaZFC.SetTheory.InnerModel.OD.Separation

section _merged_0_Relativization
/-! # 原公式在两种遗传参数类中的统一相对化 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def ha_rel_m (k : Bool) : {n d : Nat} → Formula 1 n → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem s t, _, e => .mem (s.bind e) (t.bind e)
  | _, _, .atom r hr ts, _, e => .atom r hr (ts.bind e)
  | _, _, .neg φ, A, e => .neg (ha_rel_m k φ A e)
  | _, _, .conj φ ψ, A, e => .conj (ha_rel_m k φ A e) (ha_rel_m k ψ A e)
  | _, _, .disj φ ψ, A, e => .disj (ha_rel_m k φ A e) (ha_rel_m k ψ A e)
  | _, _, .imp φ ψ, A, e => .imp (ha_rel_m k φ A e) (ha_rel_m k ψ A e)
  | _, _, .iff φ ψ, A, e => .iff (ha_rel_m k φ A e) (ha_rel_m k ψ A e)
  | _, _, .existsE φ, A, e => .existsE (.conj (ha_m k A.weaken .newest)
      (ha_rel_m k φ A.weaken (Fin.cases .newest (fun i => (e i).weaken))))
  | _, _, .forallE φ, A, e => .forallE (.imp (ha_m k A.weaken .newest)
      (ha_rel_m k φ A.weaken (Fin.cases .newest (fun i => (e i).weaken))))

@[simp] theorem ha_rel_closed_l (k : Bool) {n d} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (A : Term d) (e : Fin n → Term d) (hA : A.freeSupport = []) (he : ∀ i, (e i).freeSupport = []) :
    (ha_rel_m k φ A e).FreeClosed := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum | truth => simp only [ha_rel_m, Definitional.Formula.FreeClosed]
  case mem s t =>
    simp only [ha_rel_m, Definitional.Formula.FreeClosed]
    exact ⟨(Definitional.Term.freeSupport_bind_of_closed e he s).trans hφ.1,
      (Definitional.Term.freeSupport_bind_of_closed e he t).trans hφ.2⟩
  case atom _ _ ts =>
    simp only [ha_rel_m, Definitional.Formula.FreeClosed]
    exact (Definitional.TermVector.freeClosed_bind_iff_of_closed e he ts).mpr hφ
  case neg φ ih =>
    simp only [ha_rel_m, Definitional.Formula.FreeClosed]
    exact ih hφ A e hA he
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    simp only [ha_rel_m, Definitional.Formula.FreeClosed]
    exact ⟨ih hφ.1 A e hA he, jh hφ.2 A e hA he⟩
  case existsE φ ih | forallE φ ih =>
    simp only [ha_rel_m, Definitional.Formula.FreeClosed]
    exact ⟨ha_closed_l k A.weaken .newest (by simpa using hA) rfl,
      ih hφ A.weaken _ (by simpa using hA) (Fin.cases rfl (fun i => by simpa using he i))⟩

private theorem ha_bind_sat_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {n d}
    (φ : Formula 1 n) (hφ : φ.FreeClosed) (hδ : φ.IsDelta0) (η : Env (ha_model_l hZF k A) n)
    (ρ : Env M d) (e : Fin n → Term d) (he : ∀ i, (e i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (φ.bind e) ↔ Formula.satisfies η φ := by
  rw [Formula.satisfies_bind]
  exact (lr_env_congr_l φ hφ _ (image_env_l Subtype.val η) he).trans (ha_model_delta_l hZF k A hδ η).symm

theorem ha_rel_sat_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {n d}
    (φ : Formula 1 n) (hφ : φ.FreeClosed) (η : Env (ha_model_l hZF k A) n)
    (ρ : Env M d) (T : Term d) (e : Fin n → Term d) (hT : T.eval ρ = A)
    (he : ∀ i, (e i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (ha_rel_m k φ T e) ↔ Formula.satisfies η φ := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum | truth => simp only [ha_rel_m, Formula.satisfies_falsum_iff, Formula.satisfies_truth_iff]
  case mem s t =>
    exact ha_bind_sat_l hZF k A (.mem s t)
      (by simpa only [Definitional.Formula.FreeClosed] using hφ) (.mem _ _) η ρ e he
  case atom r hr ts =>
    exact ha_bind_sat_l hZF k A (.atom r hr ts)
      (by simpa only [Definitional.Formula.FreeClosed] using hφ) (.atom _ _ _) η ρ e he
  case neg φ ih => simpa only [ha_rel_m, Formula.satisfies_neg_iff] using not_congr (ih hφ η ρ T e hT he)
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    simp only [ha_rel_m, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, ih hφ.1 η ρ T e hT he, jh hφ.2 η ρ T e hT he]
  case existsE φ ih | forallE φ ih =>
    have tr (x : (ha_model_l hZF k A).Domain) := ih hφ (η.push x) (ρ.push x.val) T.weaken
      (Fin.cases .newest (fun i => (e i).weaken)) (by simpa using hT)
      (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken ρ x.val (e i)).trans (he i)))
    first
    | simp only [ha_rel_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, ha_sat_l hZF.1,
        Definitional.Term.eval_weaken, Definitional.Term.eval_newest, hT]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (tr ⟨x, hx⟩).mp h⟩,
        fun ⟨x, h⟩ => ⟨x.val, x.property, (tr x).mpr h⟩⟩
    | simp only [ha_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, ha_sat_l hZF.1,
        Definitional.Term.eval_weaken, Definitional.Term.eval_newest, hT]
      exact ⟨fun h x => (tr x).mp (h x.val x.property), fun h x hx => (tr ⟨x, hx⟩).mpr (h ⟨x, hx⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Relativization

section _merged_1_Closure
/-! # 遗传参数类的配对、并集与内部幂集 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ha_pair_l (hZF : M.Models ZF) {k A x y} (hx : Ha_d (M := M) k A x) (hy : Ha_d k A y) :
    ∃ p, Ha_d k A p ∧ ∀ z, M.mem z p ↔ z = x ∨ z = y := by
  obtain_dep ⟨p, hp⟩ := KP.exists_pair (ZF.modelsKP hZF) x y
  let φ : UnarySchema 2 := { code := closedₛ Formula.isUnorderedPair .newest (.bound 1) (.bound 2) }
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  have ho : Oa_d k A p := oa_unique_l hZF k A φ ρ (Fin.cases (ha_oa_l hx) (fun _ => ha_oa_l hy))
    (fun q => by
      simp only [schema_read, φ]
      exact (pair_sat_l M hZF.1 _ _ _ _).trans
        ⟨fun hq => hZF.1.eq_of_same_members q p (fun z => (hq z).trans (hp z).symm), fun he => he.symm ▸ hp⟩)
  exact ⟨p, ha_of_members_l hZF ho (fun z hz => ((hp z).mp hz).elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy)), hp⟩

theorem ha_union_l (hZF : M.Models ZF) {k A X} (hX : Ha_d (M := M) k A X) :
    ∃ U, Ha_d k A U ∧ ∀ z, M.mem z U ↔ ∃ y, M.mem y X ∧ M.mem z y := by
  obtain_dep ⟨U, hu⟩ := KP.exists_union (ZF.modelsKP hZF) X
  let φ : UnarySchema 1 := { code := closedₛ Formula.isUnion .newest (.bound 1) }
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  have ho : Oa_d k A U := oa_unique_l hZF k A φ ρ (fun _ => ha_oa_l hX)
    (fun V => by
      simp only [schema_read, φ]
      exact (Formula.satisfies_isUnion_iff _ _ _).trans
        ⟨fun hv => hZF.1.eq_of_same_members V U (fun z => (hv z).trans (hu z).symm), fun he => he.symm ▸ hu⟩)
  exact ⟨U, ha_of_members_l hZF ho (fun z hz => (hu z).mp hz |>.elim fun y hy =>
    ha_trans_l (ha_trans_l hX hy.1) hy.2), hu⟩

theorem ha_kpair_l (hZF : M.Models ZF) {k : Bool} {A a b p : M.Domain}
    (ha : Ha_d k A a) (hb : Ha_d k A b) (pair : KPair_d M p a b) : Ha_d k A p := by
  obtain_dep ⟨s,hs,ss⟩ := ha_pair_l hZF ha ha
  obtain_dep ⟨t,ht,tt⟩ := ha_pair_l hZF ha hb
  obtain_dep ⟨q,hq,qq⟩ := ha_pair_l hZF hs ht
  have same : q = p := kpair_unique_l M hZF.1
    ⟨s,t,fun z => (ss z).trans ⟨fun h => h.elim id id,Or.inl⟩,tt,qq⟩ pair
  exact same ▸ hq

/-- 传递闭包由原参数唯一确定，其成员留在原遗传容器中。 -/
theorem ha_tc_closed_l (hZF : M.Models ZF) {k : Bool} {A x S : M.Domain}
    (hx : Ha_d k A x) (tc : Tc_d x S) : Ha_d k A S := by
  let φ : UnarySchema 1 := { code := closedₛ tc_m (.bound 1) .newest }
  have defined : Oa_d k A S := oa_unique_l hZF k A φ ⟨fun _ => x,fun _ => x⟩
    (fun _ => ha_oa_l hx) (fun T => by
      simp only [schema_read, φ]
      exact (tc_sat_l _ _ _).trans
        ⟨fun h => tc_unique_l hZF.1 h tc,fun eq => eq.symm ▸ tc⟩)
  apply ha_of_members_l hZF defined
  obtain_dep ⟨T,trans,inside,all⟩ := hx
  exact fun y hy => ⟨T,trans,tc.2.2 T trans inside y hy,all⟩

theorem ha_power_l (hZF : M.Models ZF) {k A X} (hX : Ha_d (M := M) k A X) :
    ∃ S, Ha_d k A S ∧ ∀ z, M.mem z S ↔ M.MemberSubset z X ∧ Ha_d k A z := by
  obtain_dep ⟨P, hp⟩ := ZF.exists_powerSet hZF X
  let φ : UnarySchema 1 := { code := closedₛ Formula.isPowerSet .newest (.bound 1) }
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  have ho : Oa_d k A P := oa_unique_l hZF k A φ ρ (fun _ => ha_oa_l hX)
    (fun Q => by
      simp only [schema_read, φ]
      exact (Formula.satisfies_isPowerSet_iff _ _ _).trans
        ⟨fun hq => hZF.1.eq_of_same_members Q P (fun z => (hq z).trans (hp z).symm), fun he => he.symm ▸ hp⟩)
  let ψ : UnarySchema 1 := { code := closedₛ ha_m k (.bound 1) .newest }
  obtain_dep ⟨S, hs, hS'⟩ := oa_separation_l hZF k A ψ ⟨fun _ => A, fun _ => A⟩ (fun _ => oa_parameter_l hZF k A) ho
  have hS z : M.mem z S ↔ M.MemberSubset z X ∧ Ha_d k A z :=
    (hS' z).trans (and_congr (hp z) (readₛ ha_sat_l hZF.1 _ _ _ _))
  exact ⟨S, ha_of_members_l hZF hs (fun z hz => ((hS z).mp hz).2), hS⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Closure

section _merged_2_Schemas
/-! # 两种遗传参数类的全分离与全收集

分离集从原参数唯一可定义。收集先在背景取见证界，再以 H∩Vα 代替见证池；
这个秩切片已经属于 H，所以无需挑选参数列或假设选择公理。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ha_model_separation_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {n} (φ : UnarySchema n)
    (ρ : Env (ha_model_l hZF k A) n) (X : (ha_model_l hZF k A).Domain) :
    ∃ Y : (ha_model_l hZF k A).Domain, ∀ x,
      M.mem x.val Y.val ↔ M.mem x.val X.val ∧ φ.denote ρ x := by
  let η := (image_env_l (N := M) Subtype.val ρ).push A
  let e : Fin (n+1) → Term (n+2) := Fin.cases .newest (fun i => .bound ⟨i.val+2, by omega⟩)
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[ha_rel_closed_l k _ φ.code.closed _ _ rfl (Fin.cases rfl (fun _ => rfl))] ha_rel_m k φ.code.erase (.bound 1) e }
  obtain_dep ⟨Y, hy, hY⟩ := oa_separation_l hZF k A ψ η
    (Fin.cases (oa_parameter_l hZF k A) (fun i => ha_oa_l (ρ.bound i).property)) (ha_oa_l X.property)
  have hHY : Ha_d k A Y := ha_of_members_l hZF hy (fun x hx => ha_trans_l X.property ((hY x).mp hx).1)
  refine ⟨⟨Y, hHY⟩, fun x => (hY x.val).trans (and_congr_right fun _ => ?_)⟩
  apply (UnarySchema.read_open _ _ η x.val).trans
  exact (ha_rel_sat_l hZF k A φ.code.erase φ.code.closed (ρ.push x) (η.push x.val) (.bound 1) e
    rfl (Fin.cases rfl (fun _ => rfl))).trans (UnarySchema.denote_iff φ ρ x).symm

theorem ha_model_collection_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) {n} (φ : BinarySchema n)
    (ρ : Env (ha_model_l hZF k A) n) (X : (ha_model_l hZF k A).Domain)
    (ht : ∀ x, M.mem x.val X.val → ∃ y, φ.denote ρ x y) :
    ∃ Y : (ha_model_l hZF k A).Domain, ∀ x, M.mem x.val X.val → ∃ y,
      M.mem y.val Y.val ∧ φ.denote ρ x y := by
  let η := (image_env_l (N := M) Subtype.val ρ).push A
  let e : Fin (n+2) → Term (n+3) := Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound ⟨i.val+3, by omega⟩))
  let ψ : BinarySchema (n+1) := {
    code := closedₛ[by
      simp only [Definitional.Formula.FreeClosed]
      exact ⟨ha_closed_l k _ _ rfl rfl,
        ha_rel_closed_l k _ φ.code.closed _ _ rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))⟩] .conj (ha_m k (.bound 2) .newest) (ha_rel_m k φ.code.erase (.bound 2) e) }
  have sat x y : ψ.denote η x y ↔ Ha_d k A y ∧
      Formula.satisfies ((η.push x).push y) (ha_rel_m k φ.code.erase (.bound 2) e) := by
    simp only [schema_eval, ψ, Formula.satisfies_conj_iff, ha_sat_l hZF.1]
    rfl
  have tr (x y : (ha_model_l hZF k A).Domain) :
      Formula.satisfies ((η.push x.val).push y.val) (ha_rel_m k φ.code.erase (.bound 2) e) ↔ φ.denote ρ x y :=
    (ha_rel_sat_l hZF k A φ.code.erase φ.code.closed ((ρ.push x).push y) ((η.push x.val).push y.val)
      (.bound 2) e rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).trans (BinarySchema.denote_iff φ ρ x y).symm
  obtain ⟨B, hB⟩ := ZF.collection_exists_d hZF ψ η X.val (fun x hx => by
    let z : (ha_model_l hZF k A).Domain := ⟨x, ha_trans_l X.property hx⟩
    obtain_dep ⟨y, hy⟩ := ht z hx
    exact ⟨y.val, (sat x y.val).mpr ⟨y.property, (tr z y).mpr hy⟩⟩)
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨a, V, hv, hBV⟩ := ZF.v_cover_l I hZF B
  obtain_dep ⟨S, hs, hS⟩ := ha_cut_l hZF k A hv
  refine ⟨⟨S, hs⟩, fun x hx => ?_⟩
  obtain_dep ⟨y, hyB, hy⟩ := hB x.val hx
  obtain ⟨hyH, hyφ⟩ := (sat x.val y).mp hy
  exact ⟨⟨y, hyH⟩, (hS y).mpr ⟨v_transitive_l I hv B hBV y hyB, hyH⟩,
    (tr x ⟨y, hyH⟩).mp hyφ⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Schemas
