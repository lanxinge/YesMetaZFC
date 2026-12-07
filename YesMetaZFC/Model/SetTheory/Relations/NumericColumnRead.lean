import YesMetaZFC.Model.SetTheory.Relations.NumericProgram
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 从共有编号上的实数分离实际列 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Nr_bit_d / nr_bit_m (E A k f t one p) in M :=
  ⟪∃ i ∈ E, Nr_tag_coord_d(A,k,t,p,i) ∧ rd_entry0_sat_l(i,one,f)⟫

/-- 在旧键域上分离取真的那些键。编号由同一个回译图决定。 -/
theorem nr_bit_column_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {E S A k f t one C : M.Domain} (ref : Wc_iso_d E S A k) :
    ∃ T, ∀ p, M.mem p T ↔ M.mem p C ∧ Nr_tag_value_d A k f t p one := by
  let ρ : Env M 6 := ⟨fun i => [E,A,k,f,t,one].get i,fun _ => C⟩
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ nr_bit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ .existsMem _ (.conj (nr_tag_coord_delta_l ..) (rd_entry0_delta_l ..)) }
  obtain_dep ⟨T,hT⟩ := sep φ ρ C
  refine ⟨T,fun p => (hT p).trans (and_congr_right fun _ => ?_)⟩
  refine (nr_bit_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest).trans ?_
  refine ⟨fun ⟨i,_,c,h⟩ => ⟨i,c,h⟩,fun ⟨i,c,h⟩ => ?_⟩
  exact ⟨i,c.elim (fun _ h => (ref.function.bound_l h.2.2).1),c,h⟩

private set_predicate Nr_function_pair_d / nr_function_pair_m (ω E A k f t C p) in M :=
  ⟪∃ q ∈ C, ∃ v ∈ ω, kpair0_sat_l(p,q,v) ∧ Nr_bit_d(E,A,k,f,t,v,q)⟫

/-- 给定共同编号，一个标签下的所有数字读数形成实际函数图。 -/
theorem nr_function_column_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω E S A k f t C P : M.Domain} (ew : M.MemberSubset E ω)
    (ref : Wc_iso_d E S A k) (ff : Fn0_d ω ω f)
    (keys : ∀ q p, M.mem q C → KPair_d M p t q → M.mem p A)
    (prod : ∀ p, M.mem p P ↔ ∃ q, M.mem q C ∧ ∃ v, M.mem v ω ∧ KPair_d M p q v) :
    ∃ W, Fn0_d C ω W ∧ ∀ q, M.mem q C → ∀ v,
      (Rd_entry_d q v W ↔ Nr_tag_value_d A k f t q v) := by
  let ρ : Env M 7 := ⟨fun i => [ω,E,A,k,f,t,C].get i,fun _ => C⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ nr_function_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (nr_tag_coord_delta_l ..) (rd_entry0_delta_l ..))))) }
  obtain_dep ⟨W,hW⟩ := sep φ ρ P
  have row p : M.mem p W ↔ Nr_function_pair_d ω E A k f t C p := by
    refine (hW p).trans ((and_congr_right fun _ =>
      nr_function_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 5) (.bound 6) (.bound 7) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(prod p).mpr (h.elim fun q ⟨qC,x,xw,c,_⟩ => ⟨q,qC,x,xw,c⟩),h⟩⟩
  have entry q (qC : M.mem q C) v : Rd_entry_d q v W ↔ Nr_tag_value_d A k f t q v := by
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨r,_,x,_,d,i,_,ci,h⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
      exact ⟨i,ci,h⟩
    · rintro ⟨i,ci,h⟩
      obtain_dep ⟨p,c⟩ := pair q v
      exact ⟨p,c,(row p).mpr ⟨q,qC,v,(ff.bound_l h).2,c,i,
        ci.elim (fun _ h => (ref.function.bound_l h.2.2).1),ci,h⟩⟩
  refine ⟨W,⟨fun p hp => (prod p).mp ((hW p).mp hp).1,?_,?_⟩,entry⟩
  · intro q qC
    obtain_dep ⟨v,h⟩ := nr_tag_value_exists_l pair ew ref ff (fun p c => keys q p qC c)
    exact ⟨v,h.elim (fun _ h => (ff.bound_l h.2).2),(entry q qC v).mpr h⟩
  · intro q qC v _ w _ qv qw
    exact nr_tag_value_unique_l ext ref ff ((entry q qC v).mp qv) ((entry q qC w).mp qw)

/-- 保留同一数字表里的实际载体列与边列。 -/
theorem nr_program_atoms_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω A E S k f one dt rt : M.Domain} {X Y : Nat → M.Domain}
    (ref : Wc_iso_d E S A k) (grid : Nr_grid_d ω X Y) :
    ∃ D R, M.MemberSubset D ω ∧
      (∀ x, M.mem x D ↔ M.mem x ω ∧ Nr_tag_value_d A k f dt x one) ∧
      (∀ p, M.mem p R ↔ M.mem p (X 1) ∧ Nr_tag_value_d A k f rt p one) ∧
      ∀ x y, M.mem x ω → M.mem y ω → (Rd_entry_d x y R ↔ Nr_edge_bit_d A k f rt one x y) := by
  obtain_dep ⟨D,hD⟩ := nr_bit_column_l (f := f) (t := dt) (one := one) (C := ω) ext sep ref
  obtain_dep ⟨R,hR⟩ := nr_bit_column_l (f := f) (t := rt) (one := one) (C := X 1) ext sep ref
  refine_pack ⟨D,R,fun x hx => ((hD x).mp hx).1,hD,hR,fun x y xw yw => ?_⟩
  exact ⟨fun ⟨q,c,qr⟩ => ⟨q,c,((hR q).mp qr).2⟩,fun ⟨q,c,qt⟩ =>
    ⟨q,c,(hR q).mpr ⟨(grid.step 0 q).mpr ⟨x,xw,y,grid.start.symm ▸ yw,c⟩,qt⟩⟩⟩

end YesMetaZFC.SetTheory.Internal
