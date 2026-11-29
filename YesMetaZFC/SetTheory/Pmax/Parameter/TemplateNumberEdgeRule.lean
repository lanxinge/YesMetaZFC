import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberBits
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberQuery

/-! # 同一边检查分别读取输入字母与实际证书字母 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

set_predicate Kq_edge_key_d / kq_edge_key_m (V H t a b j) in M :=
  ⟪∃ q ∈ V, kpair0_sat_l(q,a,b) ∧ Nr_tag_coord_d(V,H,t,q,j)⟫

set_predicate Kq_edge_fail_d / kq_edge_fail_m (ω D V H G F L N t o one a b i u j v) in M using (Extensional M) :=
  ⟪a ∈ D ∧ b ∈ D ∧ Kq_sample_d(ω,V,H,o,a,i) ∧ Kq_edge_key_d(V,H,t,a,b,j) ∧
    ∃ d ∈ ω, ∃ x ∈ ω, ∃ y ∈ ω, ∃ s ∈ ω,
      Kq_pair_d(L,N,d,x,u) ∧ Kq_pair_d(L,N,y,s,v) ∧
        ¬ (Formula.satisfies_extensionalEq_iff_eq(s,one) ↔ Kq_expected_d(ω,V,H,G,F,a,b,d))⟫

/-- 一个失败只读两个配对字母。第一个读取输入，第二个读取证书的边位。 -/
def kq_edge_rule_m (ω D V H G F L N t o one : M.Domain) : Af_rule M where
  arity := 6
  parameters := 11
  carrier := ω
  args := fun i => [ω,D,V,H,G,F,L,N,t,o,one].get i
  guard := kq_edge_fail_m (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  closed := by apply kq_edge_fail_m_freeClosed <;> rfl
  bounded := by
    refine .conj (.mem ..) (.conj (.mem ..) (.conj (kq_sample_delta_l ..)
      (.conj (.existsMem _ (.conj (kpair0_delta_l ..) (nr_tag_coord_delta_l ..))) ?_)))
    exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kq_pair_delta_l ..)
      (.conj (kq_pair_delta_l ..) (.neg (.iff (.atom ..) (kq_expected_delta_l ..))))))))
  queries := [(2,3),(4,5)]

theorem kq_edge_rule_image_l {E : Structure.{v}} (e : M.Domain → E.Domain) (ω D V H G F L N t o one : M.Domain) :
    (kq_edge_rule_m ω D V H G F L N t o one).image_m e =
      kq_edge_rule_m (e ω) (e D) (e V) (e H) (e G) (e F) (e L) (e N) (e t) (e o) (e one) := by
  have args : e ∘ (fun i : Fin 11 => [ω,D,V,H,G,F,L,N,t,o,one].get i) =
      fun i => [e ω,e D,e V,e H,e G,e F,e L,e N,e t,e o,e one].get i :=
    funext fun i => nr_list_arg_image_l e [ω,D,V,H,G,F,L,N,t,o,one] i
  simp only [Af_rule.image_m,kq_edge_rule_m,args]
  rfl

theorem kq_edge_rule_test_l {ω D V H G F L N t o one E S x f p : M.Domain}
    (sub : M.MemberSubset D ω)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S V H)
    (keys : ∀ a b q r, M.mem a ω → M.mem b ω → KPair_d M q a b → KPair_d M r t q → M.mem q V ∧ M.mem r V)
    (fx : Fn0_d ω ω x) (ff : Fn0_d ω ω f) (rp : Rp_d I N x f p) :
    ¬ (kq_edge_rule_m ω D V H G F L N t o one).reject_d p ↔
      ∀ a b, M.mem a D → M.mem b D → ∀ q, KPair_d M q a b →
        ∀ i d, Kq_sample_d ω V H o a i → Rd_entry_d i d x →
          (Nr_tag_value_d V H f t q one ↔ Kq_expected_d ω V H G F a b d) := by
  have read (w : Fin 6 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases w (fun i : Fin 11 => [ω,D,V,H,G,F,L,N,t,o,one].get i),fun _ => ω⟩ : Env M (6+11))
        (kq_edge_rule_m ω D V H G F L N t o one).guard ↔
      Kq_edge_fail_d ω D V H G F L N t o one (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) :=
    kq_edge_fail_sat_l Z.1 ..
  have digit a b d := kq_digit_iff_l Z (a := a) (b := b) (d := d) prod digits
  constructor
  · intro no a b aD bD q qab i d ai id
    have iw := (fx.bound_l id).1
    obtain ⟨v,vw,iv⟩ := ff.2.1 i iw
    obtain ⟨u,uw,du⟩ := np_total_l I digits (fx.bound_l id).2 vw
    have iu := (rp.2 i u).mpr ⟨d,v,id,iv,du⟩
    obtain ⟨r,tr⟩ := (I).total t q
    have qV := (keys a b q r (sub a aD) (sub b bD) qab tr).1
    obtain ⟨j,s,jw,sw,c,js,se⟩ := kq_tag_read_l Z num iso ff (fun r h =>
      (keys a b q r (sub a aD) (sub b bD) qab h).2)
    obtain ⟨y,yw,jy⟩ := fx.2.1 j jw
    obtain ⟨w,ww,yws⟩ := np_total_l I digits yw sw
    have jw₀ := (rp.2 j w).mpr ⟨y,s,jy,js,yws⟩
    refine se.symm.trans (Classical.byContradiction fun bad => no ?_)
    let a₀ : Fin 6 → M.Domain := fun k => [a,b,i,u,j,w].get k
    have live : ∀ k, M.mem (a₀ k) ω :=
      Fin.cases (sub a aD) (Fin.cases (sub b bD) (Fin.cases iw (Fin.cases uw (Fin.cases jw
        (Fin.cases ww (fun k => Fin.elim0 k))))))
    refine ⟨a₀,live,(read a₀).mpr ⟨aD,bD,ai,⟨q,qV,qab,c⟩,d,(fx.bound_l id).2,v,vw,y,yw,s,sw,
      (digit d v u).mpr du,(digit y s w).mpr yws,bad⟩,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact iu
    · obtain rfl := List.mem_singleton.mp hp
      exact jw₀
  · intro agree
    rintro ⟨a₀,_,bad,entries⟩
    let w : Fin 6 → M.Domain := a₀
    obtain ⟨aD,bD,ai,⟨q,_,qab,c⟩,d,_,v,_,y,_,s,_,du,ys,no⟩ := (read w).mp bad
    have iu := entries (show Fin 6 × Fin 6 from (2,3)) (.head _)
    have jw := entries (show Fin 6 × Fin 6 from (4,5)) (.tail _ (.head _))
    obtain ⟨d₀,v₀,id,iv,pair⟩ := (rp.2 (w 2) (w 3)).mp iu
    have ed := (np_injective_l I digits pair ((digit d v (w 3)).mp du)).1
    obtain ⟨y₀,s₀,jy,js,pair⟩ := (rp.2 (w 4) (w 5)).mp jw
    have es := (np_injective_l I digits pair ((digit y s (w 5)).mp ys)).2
    have hit : Nr_tag_value_d V H f t q s := ⟨w 4,c,es ▸ js⟩
    have one : s = one ↔ Nr_tag_value_d V H f t q one :=
      ⟨fun e => e ▸ hit,fun h => nr_tag_value_unique_l Z.1 iso ff hit h⟩
    exact no (one.trans (agree (w 0) (w 1) aD bD q qab (w 2) d ai (ed ▸ id)))

end YesMetaZFC.SetTheory.Pmax
