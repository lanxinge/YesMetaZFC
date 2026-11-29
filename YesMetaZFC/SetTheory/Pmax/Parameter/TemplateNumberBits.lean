import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberProgram

/-! # 数字证书的载体列及根位核验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

set_predicate Kq_domain_fail_d / kq_domain_fail_m (A H t D one a j b) in M using (Extensional M) :=
  ⟪Nr_tag_coord_d(A,H,t,a,j) ∧ ¬ (Formula.satisfies_extensionalEq_iff_eq(b,one) ↔ a ∈ D)⟫

set_predicate Kq_root_fail_d / kq_root_fail_m (A H t q one j b) in M using (Extensional M) :=
  ⟪Nr_tag_coord_d(A,H,t,q,j) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(b,one)⟫

def kq_domain_rule_m (ω A H t D one : M.Domain) : Af_rule M where
  arity := 3
  parameters := 5
  carrier := ω
  args := fun i => [A,H,t,D,one].get i
  guard := kq_domain_fail_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
    (.bound 0) (.bound 1) (.bound 2)
  closed := by apply kq_domain_fail_m_freeClosed <;> rfl
  bounded := .conj (nr_tag_coord_delta_l ..) (.neg (.iff (.atom ..) (.mem ..)))
  queries := [(1,2)]

def kq_root_rule_m (ω A H t q one : M.Domain) : Af_rule M where
  arity := 2
  parameters := 5
  carrier := ω
  args := fun i => [A,H,t,q,one].get i
  guard := kq_root_fail_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 0) (.bound 1)
  closed := by apply kq_root_fail_m_freeClosed <;> rfl
  bounded := .conj (nr_tag_coord_delta_l ..) (.neg (.atom ..))
  queries := [(0,1)]

theorem kq_domain_rule_image_l {N : Structure.{v}} (e : M.Domain → N.Domain) (ω A H t D one : M.Domain) :
    (kq_domain_rule_m ω A H t D one).image_m e = kq_domain_rule_m (e ω) (e A) (e H) (e t) (e D) (e one) := by
  have args : e ∘ (fun i : Fin 5 => [A,H,t,D,one].get i) = fun i => [e A,e H,e t,e D,e one].get i :=
    funext fun i => nr_list_arg_image_l e [A,H,t,D,one] i
  simp only [Af_rule.image_m,kq_domain_rule_m,args]
  rfl

theorem kq_root_rule_image_l {N : Structure.{v}} (e : M.Domain → N.Domain) (ω A H t q one : M.Domain) :
    (kq_root_rule_m ω A H t q one).image_m e = kq_root_rule_m (e ω) (e A) (e H) (e t) (e q) (e one) := by
  have args : e ∘ (fun i : Fin 5 => [A,H,t,q,one].get i) = fun i => [e A,e H,e t,e q,e one].get i :=
    funext fun i => nr_list_arg_image_l e [A,H,t,q,one] i
  simp only [Af_rule.image_m,kq_root_rule_m,args]
  rfl

include Z in
/-- 固定标签的每个合法键都有真实读数；它与一号值的等式等价于真值位。 -/
theorem kq_tag_read_l {ω A H E S t q f one : M.Domain}
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S A H) (ff : Fn0_d ω ω f)
    (key : ∀ r, KPair_d M r t q → M.mem r A) :
    ∃ j b, M.mem j ω ∧ M.mem b ω ∧ Nr_tag_coord_d A H t q j ∧ Rd_entry_d j b f ∧
      (b = one ↔ Nr_tag_value_d A H f t q one) := by
  obtain ⟨b,j,c,jb⟩ := nr_tag_value_exists_l (I).total num iso ff key
  obtain ⟨jw,bw⟩ := ff.bound_l jb
  exact ⟨j,b,jw,bw,c,jb,⟨fun h => ⟨j,c,h ▸ jb⟩,fun h => nr_tag_value_unique_l Z.1 iso ff ⟨j,c,jb⟩ h⟩⟩

include Z in
theorem kq_domain_rule_test_l {ω A H t D f one E S : M.Domain}
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S A H) (ff : Fn0_d ω ω f)
    (keys : ∀ a r, M.mem a ω → KPair_d M r t a → M.mem r A) :
    ¬ (kq_domain_rule_m ω A H t D one).reject_d f ↔ Nr_bits_read_d A H f one ω t D := by
  have read (v : Fin 3 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases v (fun i : Fin 5 => [A,H,t,D,one].get i),fun _ => ω⟩ : Env M (3+5))
        (kq_domain_rule_m ω A H t D one).guard ↔ Kq_domain_fail_d A H t D one (v 0) (v 1) (v 2) :=
    kq_domain_fail_sat_l Z.1 ..
  constructor
  · intro no a aw
    obtain ⟨j,b,jw,bw,c,jb,e⟩ := kq_tag_read_l Z num iso ff (keys a · aw)
    have pass : b = one ↔ M.mem a D := Classical.byContradiction fun h =>
      no ⟨fun i : Fin 3 => [a,j,b].get i,Fin.cases aw (Fin.cases jw (Fin.cases bw (fun i => Fin.elim0 i))),
        (read _).mpr ⟨c,h⟩,fun p hp => by
          obtain rfl := List.mem_singleton.mp hp
          exact jb⟩
    exact e.symm.trans pass
  · intro pass
    rintro ⟨v,hv,h,entries⟩
    obtain ⟨c,no⟩ := (read v).mp h
    have hit : Nr_tag_value_d A H f t (v (0 : Fin 3)) (v (2 : Fin 3)) :=
      ⟨v (1 : Fin 3),c,entries _ (.head _)⟩
    exact no ((Iff.intro (fun e => e ▸ hit) (fun h => nr_tag_value_unique_l Z.1 iso ff hit h)).trans
      (pass _ (hv (0 : Fin 3))))

include Z in
theorem kq_root_rule_test_l {ω A H t q f one E S : M.Domain}
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S A H) (ff : Fn0_d ω ω f)
    (key : ∀ r, KPair_d M r t q → M.mem r A) :
    ¬ (kq_root_rule_m ω A H t q one).reject_d f ↔ Nr_tag_value_d A H f t q one := by
  have read (v : Fin 2 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases v (fun i : Fin 5 => [A,H,t,q,one].get i),fun _ => ω⟩ : Env M (2+5))
        (kq_root_rule_m ω A H t q one).guard ↔ Kq_root_fail_d A H t q one (v 0) (v 1) :=
    kq_root_fail_sat_l Z.1 ..
  constructor
  · intro no
    obtain ⟨j,b,jw,bw,c,jb,e⟩ := kq_tag_read_l Z num iso ff key
    refine e.mp (Classical.byContradiction fun h => no ⟨fun i : Fin 2 => [j,b].get i,
      Fin.cases jw (Fin.cases bw (fun i => Fin.elim0 i)),(read _).mpr ⟨c,h⟩,fun p hp => ?_⟩)
    obtain rfl := List.mem_singleton.mp hp
    exact jb
  · intro yes
    rintro ⟨v,_,h,entries⟩
    obtain ⟨c,no⟩ := (read v).mp h
    exact no (nr_tag_value_unique_l Z.1 iso ff ⟨v (0 : Fin 2),c,entries _ (.head _)⟩ yes)

end YesMetaZFC.SetTheory.Pmax
