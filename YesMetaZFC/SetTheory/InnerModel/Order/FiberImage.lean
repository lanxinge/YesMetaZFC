import YesMetaZFC.SetTheory.InnerModel.Order.Relation

/-! # 由最小原像给有界函数像定序

先在实际参数域中取最小原像，再把原良序推到值域。比较是 Δ₀，
适用于函数图只由有界公式给出、尚未在源层收集为集合的情形。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def Rw_fiber_min_d (f : M.Domain → M.Domain → Prop) (D R i x : M.Domain) : Prop :=
  M.mem i D ∧ f i x ∧ ∀ j, M.mem j D → Rd_entry_d j i R → ¬ f j x

def Rw_fiber_cmp_d (f : M.Domain → M.Domain → Prop) (D R x y : M.Domain) : Prop :=
  ∃ i, M.mem i D ∧ ∃ j, M.mem j D ∧
    Rw_fiber_min_d f D R i x ∧ Rw_fiber_min_d f D R j y ∧ Rd_entry_d i j R

theorem rw_fiber_cmp_congr_l {f g : M.Domain → M.Domain → Prop} {D R x y : M.Domain}
    (e : ∀ i, M.mem i D → ∀ v, f i v ↔ g i v) :
    Rw_fiber_cmp_d f D R x y ↔ Rw_fiber_cmp_d g D R x y := by
  have min i v : Rw_fiber_min_d f D R i v ↔ Rw_fiber_min_d g D R i v :=
    and_congr_right fun hi => and_congr (e i hi v) (forall_congr' fun j =>
      imp_congr_right fun hj => imp_congr_right fun _ => not_congr (e j hj v))
  exact exists_congr fun i => and_congr_right fun _ => exists_congr fun j =>
    and_congr_right fun _ => and_congr (min i x) (and_congr (min j y) Iff.rfl)

noncomputable def rw_fiber_min_s {n} (φ : Delta0BinarySchema n) : Delta0BinarySchema (n + 2) where
  code := closedₛ .conj (.mem (.bound 1) (.bound 2))
    (.conj (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 4, by omega⟩) (.bound 1) .newest)
      (Formula.forallMem (.bound 2) (.imp (rd_entry0_m .newest (.bound 2) (.bound 4))
        (.neg (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 5, by omega⟩) .newest (.bound 1))))))
  delta0 := deltaₛ .conj (.mem ..) (.conj (φ.delta0.bind_l _)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (φ.delta0.bind_l _)))))

theorem rw_fiber_min_sat_l (K : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (D R i x : M.Domain) : (rw_fiber_min_s φ).toBinarySchema.denote ((ρ.push R).push D) i x ↔
      Rw_fiber_min_d (φ.toBinarySchema.denote ρ) D R i x := by
  simp only [schema_eval, rw_fiber_min_s, Rw_fiber_min_d, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_neg_iff, rd_entry0_sat_l K.1, binary_pred_sat_l]
  rfl

noncomputable def rw_fiber_cmp_s {n} (φ : Delta0BinarySchema n) : Delta0BinarySchema (n + 2) where
  code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
    (.conj (binary_pred_m (rw_fiber_min_s φ).toBinarySchema (fun i => .bound ⟨i.val + 4, by omega⟩)
        (.bound 1) (.bound 3))
      (.conj (binary_pred_m (rw_fiber_min_s φ).toBinarySchema (fun i => .bound ⟨i.val + 4, by omega⟩)
        .newest (.bound 2)) (rd_entry0_m (.bound 1) .newest (.bound 5)))))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj ((rw_fiber_min_s φ).delta0.bind_l _)
    (.conj ((rw_fiber_min_s φ).delta0.bind_l _) (rd_entry0_delta_l ..))))

theorem rw_fiber_cmp_sat_l (K : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (D R x y : M.Domain) : (rw_fiber_cmp_s φ).toBinarySchema.denote ((ρ.push R).push D) x y ↔
      Rw_fiber_cmp_d (φ.toBinarySchema.denote ρ) D R x y := by
  simp only [schema_read, rw_fiber_cmp_s, Rw_fiber_cmp_d, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l K.1, binary_pred_sat_l]
  change (∃ i, M.mem i D ∧ ∃ j, M.mem j D ∧
    (rw_fiber_min_s φ).toBinarySchema.denote ((ρ.push R).push D) i x ∧
    (rw_fiber_min_s φ).toBinarySchema.denote ((ρ.push R).push D) j y ∧ Rd_entry_d i j R) ↔ _
  simp only [rw_fiber_min_sat_l K]

theorem rw_fiber_min_exists_l (K : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    {D R x : M.Domain} (wo : M.IsSetCodedWellOrder (kp_pair_l K) R D)
    (hx : ∃ i, M.mem i D ∧ φ.toBinarySchema.denote ρ i x) :
    ∃ i, Rw_fiber_min_d (φ.toBinarySchema.denote ρ) D R i x := by
  let ψ : Delta0UnarySchema (n+1) := {
    code := closedₛ binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1)
    delta0 := deltaₛ φ.delta0.bind_l _ }
  have sat i : ψ.toUnarySchema.denote (ρ.push x) i ↔ φ.toBinarySchema.denote ρ i x := by
    simp only [schema_read, ψ, binary_pred_sat_l]; rfl
  obtain_dep ⟨E, he⟩ := KP.separation_exists_d K ψ (ρ.push x) D
  have read i := (he i).trans (and_congr_right fun _ => sat i)
  obtain_dep ⟨i, hi, hm⟩ := wo.least E (fun j hj => ((read j).mp hj).1)
    (hx.imp fun j hj => (read j).mpr hj)
  obtain_dep ⟨hiD, hix⟩ := (read i).mp hi
  refine ⟨i, hiD, hix, fun j hj hji hjx => ?_⟩
  rcases hm j ((read j).mpr ⟨hj, hjx⟩) with e | hij
  · have eq := K.1.eq_of_same_members i j e
    exact wo.linear.2.1.1 j hj (eq ▸ hji)
  · exact wo.linear.2.1.1 i hiD (wo.linear.2.1.2 i hiD j hj i hiD hij hji)

theorem rw_fiber_min_unique_l (K : M.Models KP) {f : M.Domain → M.Domain → Prop} {D R x i j : M.Domain}
    (wo : M.IsSetCodedWellOrder (kp_pair_l K) R D)
    (h : Rw_fiber_min_d f D R i x) (g : Rw_fiber_min_d f D R j x) : i = j := by
  rcases wo.linear.2.2 i h.1 j g.1 with e | hij | hji
  · exact K.1.eq_of_same_members i j e
  · exact (g.2.2 i h.1 hij h.2.1).elim
  · exact (h.2.2 j g.1 hji g.2.1).elim

theorem rw_fiber_order_l (K : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n) {D R Y S : M.Domain}
    (wo : M.IsSetCodedWellOrder (kp_pair_l K) R D)
    (unique : ∀ i, M.mem i D → ∀ x y, φ.toBinarySchema.denote ρ i x → φ.toBinarySchema.denote ρ i y → x = y)
    (image : ∀ x, M.mem x Y ↔ ∃ i, M.mem i D ∧ φ.toBinarySchema.denote ρ i x)
    (hS : Rw_rel_d (Rw_fiber_cmp_d (φ.toBinarySchema.denote ρ) D R) Y S) :
    M.IsSetCodedWellOrder (kp_pair_l K) S Y := by
  let f := φ.toBinarySchema.denote ρ
  have least {E : M.Domain} (sub : M.MemberSubset E D) (ne : ∃ i, M.mem i E) :
      Po_min_d (fun i j => Rd_entry_d i j R) E := by
    obtain_dep ⟨i, hi, h⟩ := wo.least E sub ne
    exact ⟨i, hi, fun j hj => (h j hj).imp_left (K.1.eq_of_same_members i j)⟩
  have irr i (hi : M.mem i D) : ¬ Rd_entry_d i i R := wo.linear.2.1.1 i hi
  have tr {i j k} (hi : M.mem i D) (hj : M.mem j D) (hk : M.mem k D) :
      Rd_entry_d i j R → Rd_entry_d j k R → Rd_entry_d i k R := wo.linear.2.1.2 i hi j hj k hk
  have cmp {i j} (hi : M.mem i D) (hj : M.mem j D) :
      i = j ∨ Rd_entry_d i j R ∨ Rd_entry_d j i R :=
    (wo.linear.2.2 i hi j hj).imp_left (K.1.eq_of_same_members i j)
  have minFor {x : M.Domain} (hx : M.mem x Y) : ∃ i, Rw_fiber_min_d f D R i x :=
    rw_fiber_min_exists_l K φ ρ wo ((image x).mp hx)
  apply hS.wellorder_l K
  · intro x _ h
    obtain_dep ⟨i, hi, j, _, hix, hjx, hij⟩ := h
    exact irr i hi (rw_fiber_min_unique_l K wo hix hjx ▸ hij)
  · intro x _ y _ z _ h g
    obtain_dep ⟨i, hi, j, hj, hix, hjy, hij⟩ := h
    obtain_dep ⟨k, _, l, hl, hky, hlz, hkl⟩ := g
    have e := rw_fiber_min_unique_l K wo hjy hky
    subst k
    exact ⟨i, hi, l, hl, hix, hlz, tr hi hj hl hij hkl⟩
  · intro x hx y hy
    obtain_dep ⟨i, hi⟩ := minFor hx
    obtain_dep ⟨j, hj⟩ := minFor hy
    rcases cmp hi.1 hj.1 with e | h | h
    · subst j; exact Or.inl (unique i hi.1 x y hi.2.1 hj.2.1)
    · exact Or.inr (Or.inl ⟨i, hi.1, j, hj.1, hi, hj, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj.1, i, hi.1, hj, hi, h⟩)
  · intro W sub ne
    let ψ : Delta0UnarySchema (n+1) := {
      code := closedₛ Formula.existsMem (.bound 1)
        (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ) (.bound 1) .newest)
      delta0 := deltaₛ .existsMem _ (φ.delta0.bind_l _) }
    have sat i : ψ.toUnarySchema.denote (ρ.push W) i ↔ ∃ x, M.mem x W ∧ f i x := by
      simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, binary_pred_sat_l]; rfl
    obtain_dep ⟨E, he⟩ := KP.separation_exists_d K ψ (ρ.push W) D
    have read i := (he i).trans (and_congr_right fun _ => sat i)
    have neE : ∃ i, M.mem i E := by
      obtain_dep ⟨x, hx⟩ := ne
      obtain_dep ⟨i, hi, hix⟩ := (image x).mp (sub x hx)
      exact ⟨i, (read i).mpr ⟨hi, x, hx, hix⟩⟩
    obtain_dep ⟨i, hi, hm⟩ := least (fun j hj => ((read j).mp hj).1) neE
    obtain_dep ⟨hiD, x, hx, hix⟩ := (read i).mp hi
    have hix' : Rw_fiber_min_d f D R i x := by
      refine ⟨hiD, hix, fun j hj hji hjx => ?_⟩
      exact (hm j ((read j).mpr ⟨hj, x, hx, hjx⟩)).elim
        (fun e => irr j hj (e ▸ hji)) (fun hij => irr i hiD (tr hiD hj hiD hij hji))
    refine ⟨x, hx, fun y hy => ?_⟩
    obtain_dep ⟨j, hj⟩ := minFor (sub y hy)
    rcases hm j ((read j).mpr ⟨hj.1, y, hy, hj.2.1⟩) with e | h
    · subst j; exact Or.inl (unique i hiD x y hix hj.2.1)
    · exact Or.inr ⟨i, hiD, j, hj.1, hix', hj, h⟩

end YesMetaZFC.SetTheory.InnerModel
