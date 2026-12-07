import YesMetaZFC.Model.SetTheory.Relations.NumericRows

/-! # 固定赋值域的共同传递编号容器 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private theorem nr_pair_bound_l (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    {A : M.Domain} (tr : M.TransitiveSet A) :
    ∃ B, M.TransitiveSet B ∧ M.MemberSubset A B ∧
      ∀ x y p, M.mem x A → M.mem y A → KPair_d M p x y → M.mem p B := by
  have power_tr {V P : M.Domain} (h : M.TransitiveSet V) (p : M.IsPowerSetOf P V) :
      M.TransitiveSet P :=
    fun a ha b hb => (p b).mpr (h b ((p a).mp ha b hb))
  obtain ⟨P,hP⟩ := power A
  obtain ⟨B,hB⟩ := power P
  have trP := power_tr tr hP
  refine ⟨B,power_tr trP hB,fun a ha => (hB a).mpr (trP a ((hP a).mpr (tr a ha))),?_⟩
  intro x y p hx hy h
  obtain_dep ⟨s,t,hs,ht,hp⟩ := h
  have sP := (hP s).mpr fun z hz => ((hs z).mp hz).symm ▸ hx
  have tP := (hP t).mpr fun z hz => ((ht z).mp hz).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hy)
  exact (hB p).mpr fun z hz => ((hp z).mp hz).elim (fun eq => eq.symm ▸ sP) (fun eq => eq.symm ▸ tP)

variable (ext : Extensional M) in
set_predicate Nr_pair_cover_d / nr_pair_cover_m (X Y) in M using ext :=
  ⟪X ⊆ Y ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ p, kpair0_sat_l(p,x,y) → p ∈ Y⟫

/-- 每一层容纳前一层及其全部有序对，底层容纳原数字域。
    深度由要检查的固定语法决定。 -/
noncomputable def Nr_pair_tower_d (ω : M.Domain) : Nat → M.Domain → Prop
  | 0, A => M.MemberSubset ω A
  | n+1, A => ∃ X, Nr_pair_tower_d ω n X ∧ Nr_pair_cover_d X A

noncomputable def nr_pair_tower_m {d} (n : Nat) (ω A : Term d) : Formula 1 d :=
  match n with
  | 0 => Formula.subset ω A
  | k+1 => .existsE (.conj (nr_pair_tower_m k ω.weaken .newest) (nr_pair_cover_m .newest A.weaken))

theorem nr_pair_tower_closed_l {d} (n : Nat) (ω A : Term d) (w : ω.freeSupport = []) (a : A.freeSupport = []) :
    (nr_pair_tower_m n ω A).FreeClosed := by
  induction n generalizing d with
  | zero => exact (Formula.subset_freeClosed_iff ..).mpr ⟨w,a⟩
  | succ n ih =>
    exact ⟨ih _ _ (by simpa using w) rfl,nr_pair_cover_m_freeClosed _ _ rfl (by simpa using a)⟩

theorem nr_pair_tower_sat_l (ext : Extensional M) {d} (n : Nat) (ρ : Env M d) (ω A : Term d) :
    Formula.satisfies ρ (nr_pair_tower_m n ω A) ↔ Nr_pair_tower_d (ω.eval ρ) n (A.eval ρ) := by
  induction n generalizing d with
  | zero => exact Formula.satisfies_subset_iff ..
  | succ n ih =>
    have row X : Formula.satisfies (ρ.push X) (nr_pair_tower_m n ω.weaken .newest) ↔
        Nr_pair_tower_d (ω.eval ρ) n X := by
      simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using ih (ρ.push X) ω.weaken .newest
    exact (Formula.satisfies_exists_iff ..).trans (exists_congr fun X =>
      (Formula.satisfies_conj_iff ..).trans (and_congr (row X)
        (by simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
          nr_pair_cover_sat_l ext (ρ.push X) .newest A.weaken)))

/-- 在 KP 加幂集的同一地面中，有限次扩张构造实际锚。 -/
theorem nr_pair_tower_exists_l (kp : M.Models KP) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    {A ω : M.Domain} (trA : M.TransitiveSet A) (trω : M.TransitiveSet ω) (d : Nat) :
    ∃ B, M.TransitiveSet B ∧ M.MemberSubset A B ∧ Nr_pair_tower_d ω d B := by
  induction d with
  | zero =>
    obtain ⟨B,hB⟩ := KP.exists_unionOfTwo kp A ω
    refine ⟨B,?_,fun a ha => (hB a).mpr (.inl ha),fun a ha => (hB a).mpr (.inr ha)⟩
    intro a ha b hb
    exact (hB b).mpr (((hB a).mp ha).elim (fun h => .inl (trA a h b hb)) (fun h => .inr (trω a h b hb)))
  | succ n ih =>
    obtain_dep ⟨C,tr,inc,tower⟩ := ih
    obtain_dep ⟨B,tr',sub,cover⟩ := nr_pair_bound_l power tr
    exact_pack ⟨B,tr',fun a ha => sub a (inc a ha),C,tower,sub,fun x hx y hy p h => cover x y p hx hy h⟩

/-- 前 d 层覆盖所有实际赋值；再两层覆盖证人矩形和逐节点的键。
    证明适用于任何通过同一公式检验的锚。 -/
theorem Nr_grid_d.key_bound_l {A ω : M.Domain} {X Y : Nat → M.Domain} (g : Nr_grid_d ω X Y)
    {d : Nat} (h : Nr_pair_tower_d ω (d+2) A) :
    M.MemberSubset ω A ∧
      ∀ n, n ≤ d → M.MemberSubset (X n) A ∧ M.MemberSubset (Y n) A ∧
        ∀ t p r, M.mem t ω → (M.mem p (X n) ∨ M.mem p (Y n)) → KPair_d M r t p → M.mem r A := by
  have inside {j C} (levels : Nr_pair_tower_d ω j C) :
      M.MemberSubset ω C ∧ ∀ n, n ≤ j → M.MemberSubset (X n) C := by
    induction j generalizing C with
    | zero =>
      refine ⟨levels,fun n hn => ?_⟩
      have eq : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      exact g.start.symm ▸ levels
    | succ j ih =>
      obtain_dep ⟨D,low,sub,pair⟩ := levels
      have ⟨wD,xD⟩ := ih low
      refine ⟨fun x hx => sub x (wD x hx),fun n hn => ?_⟩
      by_cases h : n ≤ j
      · exact fun p hp => sub p (xD n h p hp)
      · have eq : n = j+1 := by omega
        subst n
        intro p hp
        obtain_dep ⟨t,ht,q,hq,c⟩ := (g.step j p).mp hp
        exact pair t (wD t ht) q (xD j (Nat.le_refl j) q hq) p c
  obtain_dep ⟨D,⟨C,low,cD,pairD⟩,dA,pairA⟩ := h
  have ⟨wC,xC⟩ := inside low
  have wD t (ht : M.mem t ω) := cD t (wC t ht)
  refine ⟨fun t ht => dA t (wD t ht),fun n hn => ?_⟩
  have xD p (hp : M.mem p (X n)) := cD p (xC n hn p hp)
  have yD p (hp : M.mem p (Y n)) : M.mem p D := by
    obtain_dep ⟨x,hx,t,ht,c⟩ := (g.witness n p).mp hp
    exact pairD x (xC n hn x hx) t (wC t ht) p c
  exact ⟨fun p hp => dA p (xD p hp),fun p hp => dA p (yD p hp),
    fun t p r ht hp c => pairA t (wD t ht) p (hp.elim (xD p) (yD p)) r c⟩

end YesMetaZFC.SetTheory.Internal
