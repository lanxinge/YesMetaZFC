import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform

/-! # 同一个弱工作模型内的阶段像表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Cl_image_slice_d / cl_image_slice_m (X j θ A) in M using (Extensional M) :=
  ⟪A ⊆ θ ∧ ∀ y ∈ θ, y ∈ A ↔ ∃ x ∈ X, rd_entry0_sat_l(x,y,j)⟫

theorem cl_image_slice_delta_l {n} (X j θ A : Term n) : (cl_image_slice_m X j θ A).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))

theorem Cl_image_slice_d.mem_l {X j θ A : M.Domain} (h : Cl_image_slice_d X j θ A) (y : M.Domain) :
    M.mem y A ↔ M.mem y θ ∧ ∃ x, M.mem x X ∧ Rd_entry_d x y j :=
  ⟨fun hy => ⟨h.1 y hy,(h.2 y (h.1 y hy)).mp hy⟩,fun ⟨hy,hx⟩ => (h.2 y hy).mpr hx⟩

private set_predicate Cl_filtration_row_d / cl_filtration_row_m (D L Q G θ i A) in M using (Extensional M) :=
  ⟪∃ X ∈ D, ∃ j ∈ L, rd_entry0_sat_l(i,X,Q) ∧ rd_entry0_sat_l(i,j,G) ∧ Cl_image_slice_d(X,j,θ,A)⟫

private theorem cl_filtration_row_delta_l {n} (D L Q G θ i A : Term n) :
    (cl_filtration_row_m D L Q G θ i A).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (cl_image_slice_delta_l ..))))

/-- 在原 KP 中一次收集末端像。源行的载体表、原末腿表和末端序数片段都作为实际集合。 -/
theorem cl_filtration_images_l (K : M.Models KP) {α D L Q G θ : M.Domain}
    (rows : Fn0_d α D Q) (legs : Fn0_d α L G) :
    ∃ U F, Fn0_d α U F ∧
      ∀ i A, Rd_entry_d i A F ↔ M.mem i α ∧
        ∃ X, M.mem X D ∧ ∃ j, M.mem j L ∧
          Rd_entry_d i X Q ∧ Rd_entry_d i j G ∧ Cl_image_slice_d X j θ A := by
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ cl_filtration_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ cl_filtration_row_delta_l .. }
  let ρ : Env M 5 := ⟨fun i => [D,L,Q,G,θ].get i,fun _ => θ⟩
  let ψ := S1_binary.of_delta0 φ
  have sat i A : ψ.schema.denote ρ i A ↔ Cl_filtration_row_d D L Q G θ i A :=
    (S1_binary.of_delta0_sat_l φ ρ i A).trans (readₛ cl_filtration_row_sat_l K.1 ..)
  have total i (h : M.mem i α) : ∃ A, ψ.schema.denote ρ i A := by
    obtain ⟨X,xD,ix⟩ := rows.2.1 i h
    obtain ⟨j,jL,ij⟩ := legs.2.1 i h
    let δ : Delta0UnarySchema 2 := {
      code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
      delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
    let η : Env M 2 := ⟨Fin.cases X (fun _ => j),fun _ => θ⟩
    obtain ⟨A,cut⟩ := KP.separation_exists_d K δ η θ
    have read y : δ.toUnarySchema.denote η y ↔ ∃ x, M.mem x X ∧ Rd_entry_d x y j := by
      simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l K.1]
      rfl
    refine ⟨A,(sat i A).mpr ⟨X,xD,j,jL,ix,ij,fun y hy => ((cut y).mp hy).1,fun y hy => ?_⟩⟩
    exact (cut y).trans ((and_iff_right hy).trans (read y))
  have unique i (_ : M.mem i α) A B (hA : ψ.schema.denote ρ i A) (hB : ψ.schema.denote ρ i B) : A = B := by
    obtain ⟨X,_,j,_,ix,ij,a⟩ := (sat i A).mp hA
    obtain ⟨Y,_,k,_,iy,ik,b⟩ := (sat i B).mp hB
    obtain rfl := (fn0_function_l K rows).1.2 i X Y ix iy
    obtain rfl := (fn0_function_l K legs).1.2 i j k ij ik
    exact K.1.eq_of_same_members A B (fun y => (a.mem_l y).trans (b.mem_l y).symm)
  obtain ⟨U,hU⟩ := KP.s1_image_l K ψ ρ α total unique
  obtain ⟨F,funF,read⟩ := s1_function_l K ψ ρ α U total unique (fun i hi A hA => (hU A).mpr ⟨i,hi,hA⟩)
  exact ⟨U,F,funF,fun i A => (read i A).trans (and_congr_right fun _ => sat i A)⟩

/-- 满射的全部初段像也在原 KP 工作模型中形成一张实际表。 -/
theorem cl_filtration_prefix_l (K : M.Models KP) (α θ p : M.Domain) :
    ∃ U F, Fn0_d α U F ∧ ∀ i A, Rd_entry_d i A F ↔ M.mem i α ∧ Cl_image_slice_d i p θ A := by
  let φ : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq (.bound 1) .newest,delta0 := deltaₛ .atom ..}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => p⟩
  have id i y : φ.toBinarySchema.denote ρ i y ↔ i = y := readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain ⟨Q,qf,qread⟩ := co_bounded_graph_l K φ ρ (A := α) (B := α)
    (fun i hi => ⟨i,hi,(id i i).mpr rfl⟩) (fun i _ a b ha hb => ((id i a).mp ha).symm.trans ((id i b).mp hb))
  obtain ⟨L,hL⟩ := KP.exists_singleton K p
  let ψ : Delta0BinarySchema 1 := {code := closedₛ Formula.extensionalEq (.bound 2) .newest,delta0 := deltaₛ .atom ..}
  let η : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  have const i y : ψ.toBinarySchema.denote η i y ↔ p = y := readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain ⟨G,gf,gread⟩ := co_bounded_graph_l K ψ η (A := α) (B := L)
    (fun i _ => ⟨p,(hL p).mpr rfl,(const i p).mpr rfl⟩)
    (fun i _ a b ha hb => ((const i a).mp ha).symm.trans ((const i b).mp hb))
  obtain ⟨U,F,fn,read⟩ := cl_filtration_images_l K (θ := θ) qf gf
  refine ⟨U,F,fn,fun i A => (read i A).trans (and_congr_right fun hi => ?_)⟩
  constructor
  · rintro ⟨X,_,j,_,iq,ig,h⟩
    have e := (id i X).mp ((qread i X).mp iq).2
    have t := (const i j).mp ((gread i j).mp ig).2
    exact e.symm ▸ t.symm ▸ h
  · intro h
    exact ⟨i,hi,p,(hL p).mpr rfl,(qread i i).mpr ⟨hi,(id i i).mpr rfl⟩,
      (gread i p).mpr ⟨hi,(const i p).mpr rfl⟩,h⟩

private set_predicate Cl_range_slice_d / cl_range_slice_m (R θ i A) in M :=
  ⟪A ⊆ θ ∧ ∀ y ∈ θ, y ∈ A ↔ rd_entry0_sat_l(i,y,R)⟫

private theorem cl_range_slice_delta_l {n} (R θ i A : Term n) : (cl_range_slice_m R θ i A).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..)))

/-- 已收集的末腿像关系可直接切出所有序数截面，无须另建阶段载体和箭头表。 -/
theorem cl_filtration_restrict_l (K : M.Models KP) (α θ R : M.Domain) :
    ∃ U F, Fn0_d α U F ∧ ∀ i A, Rd_entry_d i A F ↔ M.mem i α ∧
      ∀ y, M.mem y A ↔ M.mem y θ ∧ Rd_entry_d i y R := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ cl_range_slice_m (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ cl_range_slice_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => θ),fun _ => R⟩
  let ψ := S1_binary.of_delta0 φ
  have sat i A : ψ.schema.denote ρ i A ↔ ∀ y, M.mem y A ↔ M.mem y θ ∧ Rd_entry_d i y R := by
    apply (S1_binary.of_delta0_sat_l φ ρ i A).trans
    apply (BinarySchema.read_open _ _ ρ i A).trans
    refine (cl_range_slice_sat_l K.1 ..).trans ?_
    exact ⟨fun h y => ⟨fun hy => ⟨h.1 y hy,(h.2 y (h.1 y hy)).mp hy⟩,fun hy => (h.2 y hy.1).mpr hy.2⟩,
      fun h => ⟨fun y hy => ((h y).mp hy).1,fun y hy => (h y).trans (and_iff_right hy)⟩⟩
  have total i (_ : M.mem i α) : ∃ A, ψ.schema.denote ρ i A := by
    let δ : Delta0UnarySchema 2 := {
      code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
      delta0 := deltaₛ rd_entry0_delta_l .. }
    let η : Env M 2 := ⟨Fin.cases i (fun _ => R),fun _ => R⟩
    obtain ⟨A,cut⟩ := KP.separation_exists_d K δ η θ
    exact ⟨A,(sat i A).mpr fun y => (cut y).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ..)⟩
  have unique i (_ : M.mem i α) A B (hA : ψ.schema.denote ρ i A) (hB : ψ.schema.denote ρ i B) : A = B :=
    K.1.eq_of_same_members A B (fun y => ((sat i A).mp hA y).trans ((sat i B).mp hB y).symm)
  obtain ⟨U,hU⟩ := KP.s1_image_l K ψ ρ α total unique
  obtain ⟨F,fn,read⟩ := s1_function_l K ψ ρ α U total unique (fun i hi A hA => (hU A).mpr ⟨i,hi,hA⟩)
  exact ⟨U,F,fn,fun i A => (read i A).trans (and_congr_right fun _ => sat i A)⟩

end YesMetaZFC.SetTheory.Pmax
