import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.Descriptive.Analytic.NumericWitness

/-! # 按共同传递参数副本打包及恢复全长数字表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

private set_predicate Nr_pack_pair_d / nr_pack_pair_m (ω E C k V p) in M :=
  ⟪∃ i ∈ E, ∃ x ∈ ω, kpair0_sat_l(p,i,x) ∧ ∃ c ∈ C,
    rd_entry0_sat_l(i,c,k) ∧ rd_entry0_sat_l(c,x,V)⟫

/-- 利用实际参数回译图，把键上的数字列打包成一个实数。
    副本外的数字坐标取统一缺省值。 -/
theorem nr_pack_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z E S A k C V P : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (table : Fn0_d C ω V)
    (product : ∀ p, M.mem p P ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x) :
    ∃ f, Fn0_d ω ω f ∧ ∀ i c x, M.mem c C → Rd_entry_d i c k →
      (Rd_entry_d c x V ↔ Rd_entry_d i x f) := by
  let ρ : Env M 5 := ⟨fun i => [ω,E,C,k,V].get i,fun _ => V⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ nr_pack_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  obtain ⟨T,hT⟩ := sep φ ρ P
  have row p : M.mem p T ↔ Nr_pack_pair_d ω E C k V p := by
    refine (hT p).trans ((and_congr_right fun _ =>
      nr_pack_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(product p).mpr
      (h.elim fun i ⟨iE,x,xw,k,_⟩ => ⟨i,ew i iE,x,xw,k⟩),h⟩⟩
  obtain ⟨f,fn,select⟩ := an_witness_l ext sep pair ord zw product (R := T)
  have value i c x (cC : M.mem c C) (ic : Rd_entry_d i c k) (ix : Rd_entry_d i x f) :
      Rd_entry_d c x V := by
    have iE := (ref.function.bound_l ic).1
    obtain ⟨y,yw,cy⟩ := table.2.1 c cC
    obtain ⟨p,cp⟩ := pair i y
    have iy : Rd_entry_d i y T := ⟨p,cp,(row p).mpr ⟨i,iE,y,yw,cp,c,cC,ic,cy⟩⟩
    obtain ⟨q,cq,hq⟩ := select i x ix ⟨y,yw,iy⟩
    obtain ⟨j,_,x',_,d,b,_,jb,bx⟩ := (row q).mp hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq d
    have eq := ref.function.2.2 i iE b (ref.function.bound_l jb).2 c (ref.function.bound_l ic).2 jb ic
    exact eq ▸ bx
  refine ⟨f,fn,fun i c x cC ic => ⟨?_,value i c x cC ic⟩⟩
  intro cx
  obtain ⟨y,yw,iy⟩ := fn.2.1 i (ew i (ref.function.bound_l ic).1)
  have cy := value i c y cC ic iy
  exact table.2.2 c cC y yw x (table.bound_l cx).2 cy cx ▸ iy

private set_predicate Nr_unpack_pair_d / nr_unpack_pair_m (ω E C k f p) in M :=
  ⟪∃ c ∈ C, ∃ x ∈ ω, kpair0_sat_l(p,c,x) ∧ ∃ i ∈ E,
    rd_entry0_sat_l(i,c,k) ∧ rd_entry0_sat_l(i,x,f)⟫

/-- 在另一侧用同一副本和旧矩形逐键回收实际函数图。 -/
theorem nr_unpack_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω E S A k C f P : M.Domain} (ew : M.MemberSubset E ω)
    (ref : Wc_iso_d E S A k) (sub : M.MemberSubset C A) (fn : Fn0_d ω ω f)
    (product : ∀ p, M.mem p P ↔ ∃ c, M.mem c C ∧ ∃ x, M.mem x ω ∧ KPair_d M p c x) :
    ∃ V, Fn0_d C ω V ∧ ∀ i c x, M.mem c C → Rd_entry_d i c k →
      (Rd_entry_d c x V ↔ Rd_entry_d i x f) := by
  let ρ : Env M 5 := ⟨fun i => [ω,E,C,k,f].get i,fun _ => f⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ nr_unpack_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  obtain ⟨V,hV⟩ := sep φ ρ P
  have row p : M.mem p V ↔ Nr_unpack_pair_d ω E C k f p := by
    refine (hV p).trans ((and_congr_right fun _ =>
      nr_unpack_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(product p).mpr
      (h.elim fun c ⟨cC,x,xw,k,_⟩ => ⟨c,cC,x,xw,k⟩),h⟩⟩
  have value c x : Rd_entry_d c x V ↔
      M.mem c C ∧ ∃ i, M.mem i E ∧ Rd_entry_d i c k ∧ Rd_entry_d i x f := by
    constructor
    · rintro ⟨p,cp,hp⟩
      obtain ⟨a,aC,y,_,d,i,iE,ia,iy⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp d
      exact ⟨aC,i,iE,ia,iy⟩
    · rintro ⟨cC,i,iE,ic,ix⟩
      obtain ⟨p,cp⟩ := pair c x
      exact ⟨p,cp,(row p).mpr ⟨c,cC,x,(fn.bound_l ix).2,cp,i,iE,ic,ix⟩⟩
  have read i c x (cC : M.mem c C) (ic : Rd_entry_d i c k) :
      Rd_entry_d c x V ↔ Rd_entry_d i x f := by
    have iE := (ref.function.bound_l ic).1
    refine ⟨fun h => ?_,fun h => (value c x).mpr ⟨cC,i,iE,ic,h⟩⟩
    obtain ⟨_,j,jE,jc,jx⟩ := (value c x).mp h
    have eq := ref.injective j jE i iE c (ref.function.bound_l ic).2 jc ic
    exact eq ▸ jx
  refine ⟨V,⟨fun p hp => (product p).mp ((hV p).mp hp).1,?_,?_⟩,read⟩
  · intro c cC
    obtain ⟨i,iE,ic⟩ := ref.onto c (sub c cC)
    obtain ⟨x,xw,ix⟩ := fn.2.1 i (ew i iE)
    exact ⟨x,xw,(read i c x cC ic).mpr ix⟩
  · intro c cC x xw y yw cx cy
    obtain ⟨i,iE,ic⟩ := ref.onto c (sub c cC)
    exact fn.2.2 i (ew i iE) x xw y yw ((read i c x cC ic).mp cx) ((read i c y cC ic).mp cy)

end YesMetaZFC.SetTheory.Internal
