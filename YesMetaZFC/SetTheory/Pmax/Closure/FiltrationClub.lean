import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform
import YesMetaZFC.SetTheory.Pmax.Closure.CountableBound
import YesMetaZFC.SetTheory.Pmax.Closure.WeakClub

section _merged_0_FiltrationImages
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
    obtain_dep ⟨X,xD,ix⟩ := rows.2.1 i h
    obtain_dep ⟨j,jL,ij⟩ := legs.2.1 i h
    let δ : Delta0UnarySchema 2 := {
      code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
      delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
    let η : Env M 2 := ⟨Fin.cases X (fun _ => j),fun _ => θ⟩
    obtain_dep ⟨A,cut⟩ := KP.separation_exists_d K δ η θ
    have read y : δ.toUnarySchema.denote η y ↔ ∃ x, M.mem x X ∧ Rd_entry_d x y j := by
      simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l K.1]
      rfl
    refine ⟨A,(sat i A).mpr ⟨X,xD,j,jL,ix,ij,fun y hy => ((cut y).mp hy).1,fun y hy => ?_⟩⟩
    exact (cut y).trans ((and_iff_right hy).trans (read y))
  have unique i (_ : M.mem i α) A B (hA : ψ.schema.denote ρ i A) (hB : ψ.schema.denote ρ i B) : A = B := by
    obtain_dep ⟨X,_,j,_,ix,ij,a⟩ := (sat i A).mp hA
    obtain_dep ⟨Y,_,k,_,iy,ik,b⟩ := (sat i B).mp hB
    obtain rfl := (fn0_function_l K rows).1.2 i X Y ix iy
    obtain rfl := (fn0_function_l K legs).1.2 i j k ij ik
    exact K.1.eq_of_same_members A B (fun y => (a.mem_l y).trans (b.mem_l y).symm)
  obtain_dep ⟨U,hU⟩ := KP.s1_image_l K ψ ρ α total unique
  obtain_dep ⟨F,funF,read⟩ := s1_function_l K ψ ρ α U total unique (fun i hi A hA => (hU A).mpr ⟨i,hi,hA⟩)
  exact ⟨U,F,funF,fun i A => (read i A).trans (and_congr_right fun _ => sat i A)⟩

/-- 满射的全部初段像也在原 KP 工作模型中形成一张实际表。 -/
theorem cl_filtration_prefix_l (K : M.Models KP) (α θ p : M.Domain) :
    ∃ U F, Fn0_d α U F ∧ ∀ i A, Rd_entry_d i A F ↔ M.mem i α ∧ Cl_image_slice_d i p θ A := by
  let φ : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq (.bound 1) .newest,delta0 := deltaₛ .atom ..}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => p⟩
  have id i y : φ.toBinarySchema.denote ρ i y ↔ i = y := readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain_dep ⟨Q,qf,qread⟩ := co_bounded_graph_l K φ ρ (A := α) (B := α)
    (fun i hi => ⟨i,hi,(id i i).mpr rfl⟩) (fun i _ a b ha hb => ((id i a).mp ha).symm.trans ((id i b).mp hb))
  obtain_dep ⟨L,hL⟩ := KP.exists_singleton K p
  let ψ : Delta0BinarySchema 1 := {code := closedₛ Formula.extensionalEq (.bound 2) .newest,delta0 := deltaₛ .atom ..}
  let η : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  have const i y : ψ.toBinarySchema.denote η i y ↔ p = y := readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain_dep ⟨G,gf,gread⟩ := co_bounded_graph_l K ψ η (A := α) (B := L)
    (fun i _ => ⟨p,(hL p).mpr rfl,(const i p).mpr rfl⟩)
    (fun i _ a b ha hb => ((const i a).mp ha).symm.trans ((const i b).mp hb))
  obtain_dep ⟨U,F,fn,read⟩ := cl_filtration_images_l K (θ := θ) qf gf
  refine ⟨U,F,fn,fun i A => (read i A).trans (and_congr_right fun hi => ?_)⟩
  constructor
  · rintro ⟨X,_,j,_,iq,ig,h⟩
    have e := (id i X).mp ((qread i X).mp iq).2
    have t := (const i j).mp ((gread i j).mp ig).2
    exact e.symm ▸ t.symm ▸ h
  · intro h
    exact_pack ⟨i,hi,p,(hL p).mpr rfl,(qread i i).mpr ⟨hi,(id i i).mpr rfl⟩,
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
    obtain_dep ⟨A,cut⟩ := KP.separation_exists_d K δ η θ
    exact ⟨A,(sat i A).mpr fun y => (cut y).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l K.1 ..)⟩
  have unique i (_ : M.mem i α) A B (hA : ψ.schema.denote ρ i A) (hB : ψ.schema.denote ρ i B) : A = B :=
    K.1.eq_of_same_members A B (fun y => ((sat i A).mp hA y).trans ((sat i B).mp hB y).symm)
  obtain_dep ⟨U,hU⟩ := KP.s1_image_l K ψ ρ α total unique
  obtain_dep ⟨F,fn,read⟩ := s1_function_l K ψ ρ α U total unique (fun i hi A hA => (hU A).mpr ⟨i,hi,hA⟩)
  exact ⟨U,F,fn,fun i A => (read i A).trans (and_congr_right fun _ => sat i A)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_FiltrationImages

section _merged_1_FiltrationClub
/-! # 两套可数滤过的共同闭包点 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}}

/-- 同一目标集合的递增连续可数滤过，行的可数性由源内实际注入见证。 -/
structure Cl_filtration_d (K : M.Models KP) (ω κ θ U F : M.Domain) : Prop where
  fn : Fn0_d κ U F
  count : ∀ i A, Rd_entry_d i A F → M.CardinalLessOrEqual (kp_pair_l K) A ω
  inc : ∀ i j A B, M.mem i j → Rd_entry_d i A F → Rd_entry_d j B F → M.MemberSubset A B
  continuous : ∀ i A, M.IsLimitOrdinal i → Rd_entry_d i A F →
    ∀ y, M.mem y A ↔ ∃ j B, M.mem j i ∧ Rd_entry_d j B F ∧ M.mem y B
  cover : ∀ y, M.mem y θ ↔ ∃ i A, Rd_entry_d i A F ∧ M.mem y A

/-- 满射的初段像在原模型内是连续可数滤过。可数性由旧初段的实际注入传给其像。 -/
theorem cl_prefix_filtration_l (K : M.Models KP) {ω κ θ p : M.Domain}
    (ow : M.IsOrdinal ω) (lim : M.IsLimitOrdinal κ) (height : M.IsHartogsNumber (kp_pair_l K) κ ω)
    (fn : Fn0_d κ θ p) (onto : ∀ y, M.mem y θ → ∃ i, Rd_entry_d i y p) :
    ∃ U F, Cl_filtration_d K ω κ θ U F ∧
      ∀ i A, Rd_entry_d i A F ↔ M.mem i κ ∧ Cl_image_slice_d i p θ A := by
  obtain_dep ⟨U,F,f,rows⟩ := cl_filtration_prefix_l K κ θ p
  have read {i A y} (iA : Rd_entry_d i A F) := ((rows i A).mp iA).2.mem_l y
  refine ⟨U,F,⟨f,?_,?_,?_,?_⟩,rows⟩
  · intro i A iA
    have ik := (f.bound_l iA).1
    exact co_relation_image_bound_l K ow ((height.2 i (lim.1.mem ik)).mp ik)
      (fun y ya => (read iA |>.mp ya).2) (fun x y z _ _ _ xy xz => (fn0_function_l K fn).1.2 x y z xy xz)
  · intro i j A B ij iA jB y ya
    obtain_dep ⟨yt,x,xi,xy⟩ := read iA |>.mp ya
    exact read jB |>.mpr ⟨yt,x,(lim.1.mem (f.bound_l jB).1).transitive i ij x xi,xy⟩
  · intro i A li iA y
    refine ⟨fun ya => ?_,fun ⟨j,B,ji,jB,yb⟩ => ?_⟩
    · obtain_dep ⟨yt,x,xi,xy⟩ := read iA |>.mp ya
      obtain_dep ⟨j,ji,xj⟩ := li.2.2 x xi
      obtain_dep ⟨B,_,jB⟩ := f.2.1 j (lim.1.transitive i (f.bound_l iA).1 j ji)
      exact ⟨j,B,ji,jB,read jB |>.mpr ⟨yt,x,xj,xy⟩⟩
    · obtain_dep ⟨yt,x,xj,xy⟩ := read jB |>.mp yb
      exact read iA |>.mpr ⟨yt,x,li.1.transitive j ji x xj,xy⟩
  · intro y
    refine ⟨fun yt => ?_,fun ⟨i,A,iA,ya⟩ => (read iA |>.mp ya).1⟩
    obtain_dep ⟨x,xy⟩ := onto y yt
    obtain_dep ⟨i,iκ,xi⟩ := lim.2.2 x (fn.bound_l xy).1
    obtain_dep ⟨A,_,iA⟩ := f.2.1 i iκ
    exact ⟨i,A,iA,read iA |>.mpr ⟨yt,x,xi,xy⟩⟩

private set_predicate Cl_stage_contains_d / cl_stage_contains_m (U T y j) in M :=
  ⟪∃ B ∈ U, rd_entry0_sat_l(j,B,T) ∧ y ∈ B⟫

private theorem cl_stage_contains_delta_l {n} (U T y j : Term n) :
    (cl_stage_contains_m U T y j).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))

/-- 对一行的每个元素取另一张表中的首个出现位置，再严格界住这份可数索引图。 -/
private theorem cl_filtration_capture_l (K : M.Models KP) {ω κ θ U T A : M.Domain}
    (ord : M.IsOrdinal κ) (wκ : M.mem ω κ)
    (bounded : ∀ {f}, Fn0_d ω κ f → ∃ β, M.mem β κ ∧ ∀ i y, Rd_entry_d i y f → M.mem y β)
    (d : Cl_filtration_d K ω κ θ U T) (sub : M.MemberSubset A θ)
    (count : M.CardinalLessOrEqual (kp_pair_l K) A ω) :
    ∃ j B, Rd_entry_d j B T ∧ M.MemberSubset A B := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ cl_stage_contains_m (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ cl_stage_contains_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => T),fun _ => T⟩
  have sat y j : φ.toBinarySchema.denote ρ y j ↔ Cl_stage_contains_d U T y j :=
    readₛ cl_stage_contains_sat_l (hE := K.1) ..
  obtain_dep ⟨F,fn,read⟩ := cl_least_ordinal_l K φ ρ (X := A) ord (fun y ya => by
    obtain_dep ⟨i,B,ib,yb⟩ := (d.cover y).mp (sub y ya)
    have ⟨iκ,bU⟩ := d.fn.bound_l ib
    exact ⟨i,iκ,(sat y i).mpr ⟨B,bU,ib,yb⟩⟩)
  obtain_dep ⟨j,jκ,cap⟩ := cl_countable_domain_bound_l K wκ (fun fn => bounded fn) count fn
  obtain_dep ⟨B,_,jb⟩ := d.fn.2.1 j jκ
  refine ⟨j,B,jb,fun y ya => ?_⟩
  obtain_dep ⟨i,_,yi⟩ := fn.2.1 y ya
  obtain_dep ⟨C,_,ic,yc⟩ := (sat y i).mp (read y i yi)
  exact d.inc i j C B (cap y i yi) ic jb y yc

private set_predicate Cl_stage_compare_d / cl_stage_compare_m (U V F G D κ i j) in M :=
  ⟪i ∈ j ∧ (∀ δ ∈ κ, rd_entry0_sat_l(i,δ,D) → δ ∈ j) ∧
    ∃ A ∈ U, ∃ B ∈ V, ∃ C ∈ U, ∃ E ∈ V,
      rd_entry0_sat_l(i,A,F) ∧ rd_entry0_sat_l(i,B,G) ∧ rd_entry0_sat_l(j,C,F) ∧
      rd_entry0_sat_l(j,E,G) ∧ A ⊆ E ∧ B ⊆ C⟫

private theorem cl_stage_compare_delta_l {n} (U V F G D κ i j : Term n) :
    (cl_stage_compare_m U V F G D κ i j).IsDelta0 :=
  .conj (.mem ..) <| .conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (.conj (.atom ..) (.atom ..))

/-- 同时压住两张表的互相捕获索引和指定的序数值表。
    在所得实际 club 上，两套滤过逐行相等，序数值表也封闭于该点。 -/
theorem cl_filtration_club_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω κ θ U V F G D : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal κ)
    (bounded : ∀ {α f}, M.mem α κ → Fn0_d α κ f →
      ∃ β, M.mem β κ ∧ ∀ i y, Rd_entry_d i y f → M.mem y β)
    (a : Cl_filtration_d K ω κ θ U F) (b : Cl_filtration_d K ω κ θ V G) (d : Fn0_d κ κ D) :
    ∃ C, Oc_club_d κ C ∧ ∀ i, M.mem i C → M.IsLimitOrdinal i ∧
      (∀ j δ, M.mem j i → Rd_entry_d j δ D → M.mem δ i) ∧
      ∀ A B, Rd_entry_d i A F → Rd_entry_d i B G → A = B := by
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ cl_stage_compare_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ cl_stage_compare_delta_l .. }
  let ρ : Env M 6 := ⟨fun i => [U,V,F,G,D,κ].get i,fun _ => κ⟩
  have sat i j : φ.toBinarySchema.denote ρ i j ↔ Cl_stage_compare_d U V F G D κ i j :=
    readₛ cl_stage_compare_sat_l (hE := K.1) ..
  have above {x y : M.Domain} (xκ : M.mem x κ) (yκ : M.mem y κ) :
      ∃ j, M.mem j κ ∧ M.mem x j ∧ M.mem y j := by
    rcases lim.1.wellOrder.linear.compare x xκ y yκ with eq | xy | yx
    · obtain_dep ⟨j,jκ,yj⟩ := lim.2.2 y yκ
      exact ⟨j,jκ,(K.1.eq_of_same_members x y eq).symm ▸ yj,yj⟩
    · obtain_dep ⟨j,jκ,yj⟩ := lim.2.2 y yκ
      exact ⟨j,jκ,(lim.1.mem jκ).transitive y yj x xy,yj⟩
    · obtain_dep ⟨j,jκ,xj⟩ := lim.2.2 x xκ
      exact ⟨j,jκ,xj,(lim.1.mem jκ).transitive x xj y yx⟩
  obtain_dep ⟨J,jfn,read⟩ := cl_least_ordinal_l K φ ρ (X := κ) lim.1 (fun i iκ => by
    obtain_dep ⟨A,aU,iA⟩ := a.fn.2.1 i iκ
    obtain_dep ⟨B,bV,iB⟩ := b.fn.2.1 i iκ
    obtain_dep ⟨δ,δκ,iδ⟩ := d.2.1 i iκ
    obtain_dep ⟨s,E,sE,ae⟩ := cl_filtration_capture_l K lim.1 wκ (fun f => bounded wκ f) b
      (fun y yA => (a.cover y).mpr ⟨i,A,iA,yA⟩) (a.count i A iA)
    obtain_dep ⟨t,C,tC,bc⟩ := cl_filtration_capture_l K lim.1 wκ (fun f => bounded wκ f) a
      (fun y yB => (b.cover y).mpr ⟨i,B,iB,yB⟩) (b.count i B iB)
    obtain_dep ⟨u,uκ,su,tu⟩ := above (b.fn.bound_l sE).1 (a.fn.bound_l tC).1
    obtain_dep ⟨v,vκ,iv,δv⟩ := above iκ δκ
    obtain_dep ⟨j,jκ,uj,vj⟩ := above uκ vκ
    have oj := lim.1.mem jκ
    obtain_dep ⟨C',cU,jC⟩ := a.fn.2.1 j jκ
    obtain_dep ⟨E',eV,jE⟩ := b.fn.2.1 j jκ
    refine ⟨j,jκ,(sat i j).mpr ⟨oj.transitive v vj i iv,fun x _ ix => ?_,A,aU,B,bV,C',cU,E',eV,iA,iB,jC,jE,?_,?_⟩⟩
    · exact ((fn0_function_l K d).1.2 i δ x iδ ix) ▸ oj.transitive v vj δ δv
    · exact fun y yA => b.inc s j E E' (oj.transitive u uj s su) sE jE y (ae y yA)
    · exact fun y yB => a.inc t j C C' (oj.transitive u uj t tu) tC jC y (bc y yB))
  obtain_dep ⟨C,club,closed⟩ := cl_function_club_l K sep hw wκ lim (fun h f => bounded h f) jfn
  refine ⟨C,club,fun i iC => ?_⟩
  obtain_dep ⟨iκ,li,atI⟩ := (closed i).mp iC
  have small {j} (ji : M.mem j i) : ∃ t, M.mem t i ∧ Cl_stage_compare_d U V F G D κ j t := by
    obtain_dep ⟨t,_,jt⟩ := jfn.2.1 j (lim.1.transitive i iκ j ji)
    exact ⟨t,atI j t ji jt,(sat j t).mp (read j t jt)⟩
  refine ⟨li,fun j δ ji jδ => ?_,fun A B iA iB => ?_⟩
  · obtain_dep ⟨t,ti,h⟩ := small ji
    exact li.1.transitive t ti δ (h.2.1 δ (d.bound_l jδ).2 jδ)
  apply K.1.eq_of_same_members A B
  intro y
  constructor
  · intro yA
    obtain_dep ⟨j,A',ji,ja,ya⟩ := (a.continuous i A li iA y).mp yA
    obtain_dep ⟨t,ti,h⟩ := small ji
    obtain_dep ⟨A₀,_,B₀,_,C₀,_,E₀,_,jA,_,_,tE,ae,_⟩ := h.2.2
    have eq := (fn0_function_l K a.fn).1.2 j A' A₀ ja jA
    exact b.inc t i E₀ B ti tE iB y (ae y (eq ▸ ya))
  · intro yB
    obtain_dep ⟨j,B',ji,jb,yb⟩ := (b.continuous i B li iB y).mp yB
    obtain_dep ⟨t,ti,h⟩ := small ji
    obtain_dep ⟨A₀,_,B₀,_,C₀,_,E₀,_,_,jB,tC,_,_,bc⟩ := h.2.2
    have eq := (fn0_function_l K b.fn).1.2 j B' B₀ jb jB
    exact a.inc t i C₀ A ti tC iA y (bc y (eq ▸ yb))

end YesMetaZFC.SetTheory.Pmax
end _merged_1_FiltrationClub
