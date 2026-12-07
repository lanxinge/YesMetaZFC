import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.Descriptive.Analytic.NumericWitness
import YesMetaZFC.SetTheory.Descriptive.Analytic.FiniteQueries
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_NumericPacking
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
  obtain_dep ⟨T,hT⟩ := sep φ ρ P
  have row p : M.mem p T ↔ Nr_pack_pair_d ω E C k V p := by
    refine (hT p).trans ((and_congr_right fun _ =>
      nr_pack_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(product p).mpr
      (h.elim fun i ⟨iE,x,xw,k,_⟩ => ⟨i,ew i iE,x,xw,k⟩),h⟩⟩
  obtain_dep ⟨f,fn,select⟩ := an_witness_l ext sep pair ord zw product (R := T)
  have value i c x (cC : M.mem c C) (ic : Rd_entry_d i c k) (ix : Rd_entry_d i x f) :
      Rd_entry_d c x V := by
    have iE := (ref.function.bound_l ic).1
    obtain_dep ⟨y,yw,cy⟩ := table.2.1 c cC
    obtain_dep ⟨p,cp⟩ := pair i y
    have iy : Rd_entry_d i y T := ⟨p,cp,(row p).mpr ⟨i,iE,y,yw,cp,c,cC,ic,cy⟩⟩
    obtain_dep ⟨q,cq,hq⟩ := select i x ix ⟨y,yw,iy⟩
    obtain_dep ⟨j,_,x',_,d,b,_,jb,bx⟩ := (row q).mp hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq d
    have eq := ref.function.2.2 i iE b (ref.function.bound_l jb).2 c (ref.function.bound_l ic).2 jb ic
    exact eq ▸ bx
  refine ⟨f,fn,fun i c x cC ic => ⟨?_,value i c x cC ic⟩⟩
  intro cx
  obtain_dep ⟨y,yw,iy⟩ := fn.2.1 i (ew i (ref.function.bound_l ic).1)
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
  obtain_dep ⟨V,hV⟩ := sep φ ρ P
  have row p : M.mem p V ↔ Nr_unpack_pair_d ω E C k f p := by
    refine (hV p).trans ((and_congr_right fun _ =>
      nr_unpack_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(product p).mpr
      (h.elim fun c ⟨cC,x,xw,k,_⟩ => ⟨c,cC,x,xw,k⟩),h⟩⟩
  have value c x : Rd_entry_d c x V ↔
      M.mem c C ∧ ∃ i, M.mem i E ∧ Rd_entry_d i c k ∧ Rd_entry_d i x f := by
    constructor
    · rintro ⟨p,cp,hp⟩
      obtain_dep ⟨a,aC,y,_,d,i,iE,ia,iy⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp d
      exact ⟨aC,i,iE,ia,iy⟩
    · rintro ⟨cC,i,iE,ic,ix⟩
      obtain_dep ⟨p,cp⟩ := pair c x
      exact ⟨p,cp,(row p).mpr ⟨c,cC,x,(fn.bound_l ix).2,cp,i,iE,ic,ix⟩⟩
  have read i c x (cC : M.mem c C) (ic : Rd_entry_d i c k) :
      Rd_entry_d c x V ↔ Rd_entry_d i x f := by
    have iE := (ref.function.bound_l ic).1
    refine ⟨fun h => ?_,fun h => (value c x).mpr ⟨cC,i,iE,ic,h⟩⟩
    obtain_dep ⟨_,j,jE,jc,jx⟩ := (value c x).mp h
    have eq := ref.injective j jE i iE c (ref.function.bound_l ic).2 jc ic
    exact eq ▸ jx
  refine ⟨V,⟨fun p hp => (product p).mp ((hV p).mp hp).1,?_,?_⟩,read⟩
  · intro c cC
    obtain_dep ⟨i,iE,ic⟩ := ref.onto c (sub c cC)
    obtain_dep ⟨x,xw,ix⟩ := fn.2.1 i (ew i iE)
    exact ⟨x,xw,(read i c x cC ic).mpr ix⟩
  · intro c cC x xw y yw cx cy
    obtain_dep ⟨i,iE,ic⟩ := ref.onto c (sub c cC)
    exact fn.2.2 i (ew i iE) x xw y yw ((read i c x cC ic).mp cx) ((read i c y cC ic).mp cy)

end YesMetaZFC.SetTheory.Internal
end _merged_0_NumericPacking

section _merged_1_NumericExistentialRule
/-! # 实际存在节点的三次查读及禁止词 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Nr_tag_coord_d / nr_tag_coord_m (A k t p i) in M :=
  ⟪∃ r ∈ A, kpair0_sat_l(r,t,p) ∧ rd_entry0_sat_l(i,r,k)⟫

theorem nr_tag_coord_delta_l {d} (A k t p i : Term d) : (nr_tag_coord_m A k t p i).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

noncomputable def Nr_tag_value_d (A k f t p v : M.Domain) : Prop :=
  ∃ i, Nr_tag_coord_d A k t p i ∧ Rd_entry_d i v f

theorem nr_tag_value_unique_l (ext : Extensional M)
    {ω E S A k f t p v w : M.Domain} (ref : Wc_iso_d E S A k) (fn : Fn0_d ω ω f)
    (hv : Nr_tag_value_d A k f t p v) (hw : Nr_tag_value_d A k f t p w) : v = w := by
  obtain_dep ⟨i,⟨r,rA,c,ir⟩,iv⟩ := hv
  obtain_dep ⟨j,⟨q,_,d,jq⟩,jw⟩ := hw
  have eq := kpair_unique_l M ext c d
  subst q
  have ij := ref.injective i (ref.function.bound_l ir).1 j (ref.function.bound_l jq).1 r rA ir jq
  subst j
  have iv' := fn.bound_l iv
  exact fn.2.2 i iv'.1 v iv'.2 w (fn.bound_l jw).2 iv jw

theorem nr_tag_value_exists_l (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω E S A k f t p : M.Domain} (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (fn : Fn0_d ω ω f)
    (bound : ∀ r, KPair_d M r t p → M.mem r A) : ∃ v, Nr_tag_value_d A k f t p v := by
  obtain_dep ⟨r,c⟩ := pair t p
  have rA := bound r c
  obtain_dep ⟨i,iE,ir⟩ := ref.onto r rA
  obtain_dep ⟨v,_,iv⟩ := fn.2.1 i (ew i iE)
  exact ⟨v,i,⟨r,rA,c,ir⟩,iv⟩

noncomputable def Nr_exists_pass_d (ω A X Y k t w s one f : M.Domain) : Prop :=
  ∀ p, M.mem p X → ∀ x, M.mem x ω → ∀ q, M.mem q Y → KPair_d M q x p →
    (Nr_tag_value_d A k f s q one → Nr_tag_value_d A k f t p one) ∧
    (Nr_tag_value_d A k f t p one → Nr_tag_value_d A k f w p x → Nr_tag_value_d A k f s q one)

variable (ext : Extensional M) in
private set_predicate Nr_ex_bad_d / nr_ex_bad_m (ω A X Y k t w s one v:9) in M using ext :=
  ⟪v[0] ∈ X ∧ v[1] ∈ ω ∧ v[2] ∈ Y ∧ kpair0_sat_l(v[2],v[1],v[0]) ∧
    Nr_tag_coord_d(A,k,t,v[0],v[3]) ∧ Nr_tag_coord_d(A,k,w,v[0],v[4]) ∧ Nr_tag_coord_d(A,k,s,v[2],v[5]) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(v[8],one) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(v[6],one)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(v[6],one) ∧ Formula.satisfies_extensionalEq_iff_eq(v[7],v[1]) ∧
        ¬ Formula.satisfies_extensionalEq_iff_eq(v[8],one)))⟫

private theorem nr_ex_bad_delta_l {d} (ω A X Y k t w s one : Term d) (v : Fin 9 → Term d) :
    (nr_ex_bad_m ω A X Y k t w s one v).IsDelta0 := by
  refine .conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (kpair0_delta_l ..) ?_)))
  refine .conj (nr_tag_coord_delta_l ..) (.conj (nr_tag_coord_delta_l ..) (.conj (nr_tag_coord_delta_l ..) ?_))
  exact .disj (.conj (.atom ..) (.neg (.atom ..))) (.conj (.atom ..) (.conj (.atom ..) (.neg (.atom ..))))

/-- 存在节点的两条检查共用三次查读，证人的值决定被查的子行。 -/
noncomputable def nr_exists_rule_m (ω A X Y k t w s one : M.Domain) : Af_rule M :=
  let p : Fin 9 → Term 18 := fun i => .bound (i.natAdd 9)
  let b : Fin 9 → Term 18 := fun i => .bound (i.castAdd 9)
  { arity := 9
    parameters := 9
    carrier := A
    args := fun i => [ω,A,X,Y,k,t,w,s,one].get i
    guard := nr_ex_bad_m (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) b
    closed := nr_ex_bad_m_freeClosed _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    bounded := nr_ex_bad_delta_l ..
    queries := [(3,6),(4,7),(5,8)] }

theorem nr_exists_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k X Y t w s one f : M.Domain}
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (ωA : M.MemberSubset ω A) (XA : M.MemberSubset X A) (YA : M.MemberSubset Y A)
    (key_t : ∀ p r, M.mem p X → KPair_d M r t p → M.mem r A)
    (key_w : ∀ p r, M.mem p X → KPair_d M r w p → M.mem r A)
    (key_s : ∀ q r, M.mem q Y → KPair_d M r s q → M.mem r A) (fn : Fn0_d ω ω f) :
    ¬ (nr_exists_rule_m ω A X Y k t w s one).reject_d f ↔ Nr_exists_pass_d ω A X Y k t w s one f := by
  let a : Fin 9 → M.Domain := fun i => [ω,A,X,Y,k,t,w,s,one].get i
  let b : Fin 9 → Term 18 := fun i => .bound (i.castAdd 9)
  let p : Fin 9 → Term 18 := fun i => .bound (i.natAdd 9)
  let φ := nr_ex_bad_m (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) b
  have guard (v : Fin 9 → M.Domain) : Formula.satisfies
      (⟨@Fin.addCases 9 9 (fun _ => M.Domain) v a,fun _ => A⟩ : Env M 18) φ ↔
      Nr_ex_bad_d ω A X Y k t w s one v := by
    have h := nr_ex_bad_sat_l ext
      (⟨@Fin.addCases 9 9 (fun _ => M.Domain) v a,fun _ => A⟩ : Env M 18)
      (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) b
    simpa only [φ,p,b,a,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right] using! h
  change (¬ Af_reject_d A a φ [(3,6),(4,7),(5,8)] f) ↔ _
  constructor
  · intro pass p hp x hx q hq c
    have failure (y z u : M.Domain) (tp : Nr_tag_value_d A k f t p y)
        (wp : Nr_tag_value_d A k f w p z) (sq : Nr_tag_value_d A k f s q u)
        (bad : (u = one ∧ y ≠ one) ∨ (y = one ∧ z = x ∧ u ≠ one)) : False := by
      obtain_dep ⟨i,it,iy⟩ := tp
      obtain_dep ⟨j,jw,jz⟩ := wp
      obtain_dep ⟨l,ls,lu⟩ := sq
      let v : Fin 9 → M.Domain := fun r => [p,x,q,i,j,l,y,z,u].get r
      have typed : ∀ r, M.mem (v r) A := by
        have iω := (fn.bound_l iy).1
        have jω := (fn.bound_l jz).1
        have lω := (fn.bound_l lu).1
        intro r
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
          (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
            (fun i => (Nat.not_lt_zero i.val i.isLt).elim))))))))) r
        · exact XA p hp
        · exact ωA x hx
        · exact YA q hq
        · exact ωA i iω
        · exact ωA j jω
        · exact ωA l lω
        · exact ωA y (fn.bound_l iy).2
        · exact ωA z (fn.bound_l jz).2
        · exact ωA u (fn.bound_l lu).2
      refine pass ⟨v,typed,(guard v).mpr ⟨hp,hx,hq,c,it,jw,ls,bad⟩,?_⟩
      intro r hr
      rcases (List.mem_cons.mp hr) with rfl | hr
      · exact iy
      rcases (List.mem_cons.mp hr) with rfl | hr
      · exact jz
      rcases (List.mem_cons.mp hr) with rfl | hr
      · exact lu
      exact (List.not_mem_nil hr).elim
    constructor
    · intro sq
      obtain_dep ⟨y,yp⟩ := nr_tag_value_exists_l pair ew ref fn (key_t p · hp)
      by_cases h : y = one
      · exact h ▸ yp
      · obtain_dep ⟨z,zp⟩ := nr_tag_value_exists_l pair ew ref fn (key_w p · hp)
        exact (failure y z one yp zp sq (.inl ⟨rfl,h⟩)).elim
    · intro tp wp
      obtain_dep ⟨u,uq⟩ := nr_tag_value_exists_l pair ew ref fn (key_s q · hq)
      by_cases h : u = one
      · exact h ▸ uq
      · exact (failure one x u tp wp uq (.inr ⟨rfl,rfl,h⟩)).elim
  · rintro pass ⟨v,_,g,h⟩
    obtain_dep ⟨hp,hx,hq,c,it,jw,ls,bad⟩ := (guard v).mp g
    have tp : Nr_tag_value_d A k f t (v 0) (v 6) := ⟨v 3,it,h (3,6) (.head _)⟩
    have wp : Nr_tag_value_d A k f w (v 0) (v 7) := ⟨v 4,jw,h (4,7) (.tail _ (.head _))⟩
    have sq : Nr_tag_value_d A k f s (v 2) (v 8) := ⟨v 5,ls,h (5,8) (.tail _ (.tail _ (.head _)))⟩
    have ok := pass (v 0) hp (v 1) hx (v 2) hq c
    rcases bad with ⟨eq,ne⟩ | ⟨eq,eq',ne⟩
    · exact ne (nr_tag_value_unique_l ext ref fn tp (ok.1 (eq ▸ sq)))
    · exact ne (nr_tag_value_unique_l ext ref fn sq (ok.2 (eq ▸ tp) (eq' ▸ wp)))

/-- 在同一公共词空间上分离真实存在节点的禁止词。 -/
theorem nr_exists_forbidden_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k L X Y t w s one : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (ωA : M.MemberSubset ω A) (XA : M.MemberSubset X A) (YA : M.MemberSubset Y A)
    (key_t : ∀ p r, M.mem p X → KPair_d M r t p → M.mem r A)
    (key_w : ∀ p r, M.mem p X → KPair_d M r w p → M.mem r A)
    (key_s : ∀ q r, M.mem q Y → KPair_d M r s q → M.mem r A) :
    ∃ B, M.MemberSubset B L ∧ ∀ f, Fn0_d ω ω f →
      (Af_avoid_d B f ↔ Nr_exists_pass_d ω A X Y k t w s one f) := by
  let r := nr_exists_rule_m ω A X Y k t w s one
  obtain_dep ⟨B,sub,read⟩ := af_rules_forbidden_l ext sep hw ord words [r]
  refine ⟨B,sub,fun f fn => ?_⟩
  have single : (∀ q ∈ [r], ¬ q.reject_d f) ↔ ¬ r.reject_d f := by
    simp only [List.mem_singleton]
    exact ⟨fun h => h r rfl,fun h _ he => he.symm ▸ h⟩
  exact (read f fn).trans (single.trans (nr_exists_rule_l ext pair ew ref ωA XA YA key_t key_w key_s fn))

end YesMetaZFC.SetTheory.Internal
end _merged_1_NumericExistentialRule
