import YesMetaZFC.Model.SetTheory.Relations.NumericPacking
import YesMetaZFC.SetTheory.Descriptive.Analytic.FiniteQueries
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 实际存在节点的三次查读及禁止词 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Nr_tag_coord_d / nr_tag_coord_m (A k t p i) in M :=
  ⟪∃ r ∈ A, kpair0_sat_l(r,t,p) ∧ rd_entry0_sat_l(i,r,k)⟫

theorem nr_tag_coord_delta_l {d} (A k t p i : Term d) : (nr_tag_coord_m A k t p i).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

def Nr_tag_value_d (A k f t p v : M.Domain) : Prop :=
  ∃ i, Nr_tag_coord_d A k t p i ∧ Rd_entry_d i v f

theorem nr_tag_value_unique_l (ext : Extensional M)
    {ω E S A k f t p v w : M.Domain} (ref : Wc_iso_d E S A k) (fn : Fn0_d ω ω f)
    (hv : Nr_tag_value_d A k f t p v) (hw : Nr_tag_value_d A k f t p w) : v = w := by
  obtain ⟨i,⟨r,rA,c,ir⟩,iv⟩ := hv
  obtain ⟨j,⟨q,_,d,jq⟩,jw⟩ := hw
  have eq := kpair_unique_l M ext c d
  subst q
  have ij := ref.injective i (ref.function.bound_l ir).1 j (ref.function.bound_l jq).1 r rA ir jq
  subst j
  have iv' := fn.bound_l iv
  exact fn.2.2 i iv'.1 v iv'.2 w (fn.bound_l jw).2 iv jw

theorem nr_tag_value_exists_l (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω E S A k f t p : M.Domain} (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (fn : Fn0_d ω ω f)
    (bound : ∀ r, KPair_d M r t p → M.mem r A) : ∃ v, Nr_tag_value_d A k f t p v := by
  obtain ⟨r,c⟩ := pair t p
  have rA := bound r c
  obtain ⟨i,iE,ir⟩ := ref.onto r rA
  obtain ⟨v,_,iv⟩ := fn.2.1 i (ew i iE)
  exact ⟨v,i,⟨r,rA,c,ir⟩,iv⟩

def Nr_exists_pass_d (ω A X Y k t w s one f : M.Domain) : Prop :=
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
def nr_exists_rule_m (ω A X Y k t w s one : M.Domain) : Af_rule M :=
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
      obtain ⟨i,it,iy⟩ := tp
      obtain ⟨j,jw,jz⟩ := wp
      obtain ⟨l,ls,lu⟩ := sq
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
      obtain ⟨y,yp⟩ := nr_tag_value_exists_l pair ew ref fn (key_t p · hp)
      by_cases h : y = one
      · exact h ▸ yp
      · obtain ⟨z,zp⟩ := nr_tag_value_exists_l pair ew ref fn (key_w p · hp)
        exact (failure y z one yp zp sq (.inl ⟨rfl,h⟩)).elim
    · intro tp wp
      obtain ⟨u,uq⟩ := nr_tag_value_exists_l pair ew ref fn (key_s q · hq)
      by_cases h : u = one
      · exact h ▸ uq
      · exact (failure one x u tp wp uq (.inr ⟨rfl,rfl,h⟩)).elim
  · rintro pass ⟨v,_,g,h⟩
    obtain ⟨hp,hx,hq,c,it,jw,ls,bad⟩ := (guard v).mp g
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
  obtain ⟨B,sub,read⟩ := af_rules_forbidden_l ext sep hw ord words [r]
  refine ⟨B,sub,fun f fn => ?_⟩
  have single : (∀ q ∈ [r], ¬ q.reject_d f) ↔ ¬ r.reject_d f := by
    simp only [List.mem_singleton]
    exact ⟨fun h => h r rfl,fun h _ he => he.symm ▸ h⟩
  exact (read f fn).trans (single.trans (nr_exists_rule_l ext pair ew ref ωA XA YA key_t key_w key_s fn))

end YesMetaZFC.SetTheory.Internal
