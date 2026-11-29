import YesMetaZFC.Model.Forcing.Distributive.NoNewReals
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 实际序数子集名称的双侧决定关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (s : Bool) (hE : Extensional M) in
private set_predicate Co_name_bit_d / co_name_bit_m (B R z t α p) in M using s, hE :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧ ∃ a, check_sat_l(p,α,a) ∧
    (if s then mem_force_sat_l(B,R,z,p,a,t)
      else ∀ r, below_sat_l(B,R,z,r,p) → ¬ mem_force_sat_l(B,R,z,r,a,t))⟫

/-- 两张实际名称决定图在每个旧序数上的稠密性及真值。 -/
structure Co_name_tables_d (Z : M.Models ZF) (B R z t κ V W : M.Domain) : Prop where
  yes_bound : ∀ p α, Rd_entry_d p α V → M.mem p B ∧ M.mem α κ
  no_bound : ∀ p α, Rd_entry_d p α W → M.mem p B ∧ M.mem α κ
  dense : ∀ α, M.mem α κ → ∀ p, Dense_d M B R z (fun q => Rd_entry_d q α V ∨ Rd_entry_d q α W) p
  lower : ∀ α p q, Below_d M B R z q p →
    (Rd_entry_d p α V → Rd_entry_d q α V) ∧ (Rd_entry_d p α W → Rd_entry_d q α W)
  disjoint : ∀ p α, Rd_entry_d p α V → ¬ Rd_entry_d p α W
  value : ∀ (G : M.Domain → Prop), Generic_d M B R z G →
    ∀ (x a : (extension_l M Z B R z G).Domain) α,
      Qval_d M B R z G t x → Gval_d M B R z G α a → M.mem α κ →
      ((extension_l M Z B R z G).mem a x ↔ ∃ p, G p ∧ Rd_entry_d p α V) ∧
      (¬ (extension_l M Z B R z G).mem a x ↔ ∃ p, G p ∧ Rd_entry_d p α W)

/-- 两张地面图同时刻画正、负决定。规范名用当前条件作系数，故任意原偏序均可直接读取。 -/
theorem co_name_decisions_l (Z : M.Models ZF) {B R z t κ : M.Domain}
    (ord : Cond_order_d M B R z) (name : Name_d M B t) :
    ∃ V W, Co_name_tables_d Z B R z t κ V W := by
  classical
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have table (s : Bool) : ∃ U, ∀ p α, Rd_entry_d p α U ↔
      M.mem p B ∧ M.mem α κ ∧ Co_name_bit_d s B R z t α p := by
    obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I B κ
    let ρ : Env M 4 := ⟨fun i => [t,z,R,B].get i,fun _ => B⟩
    let φ : UnarySchema 4 := {
      body := .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (co_name_bit_m s (.bound 6) (.bound 5) (.bound 4) (.bound 3) .newest (.bound 1)))) }
    have sat a : φ.denote ρ a ↔ ∃ p α, KPair_d M a p α ∧ Co_name_bit_d s B R z t α p := by
      simp only [φ,UnarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l Z.1,co_name_bit_sat_l s Z.1]
      rfl
    obtain ⟨U,read⟩ := ZF.separation_exists_d Z φ ρ D
    refine ⟨U,fun p α => ⟨?_,?_⟩⟩
    · rintro ⟨a,code,aU⟩
      obtain ⟨aD,ok⟩ := (read a).mp aU
      obtain ⟨p',pB,α',ακ,code'⟩ := (prod a).mp aD
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
      obtain ⟨p',α',code',ok⟩ := (sat a).mp ok
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
      exact ⟨pB,ακ,ok⟩
    · rintro ⟨pB,ακ,ok⟩
      obtain ⟨a,code⟩ := I.total p α
      exact ⟨a,code,(read a).mpr ⟨(prod a).mpr ⟨p,pB,α,ακ,code⟩,(sat a).mpr ⟨p,α,code,ok⟩⟩⟩
  obtain ⟨V,readV⟩ := table true
  obtain ⟨W,readW⟩ := table false
  have rebase {p q a s u : M.Domain} (pB : M.mem p B) (qB : M.mem q B)
      (cs : Check_d M p a s) (cu : Check_d M q a u) {r : M.Domain} (rB : M.mem r B)
      (rp : Entry_d M r p R) (rq : Entry_d M r q R) :
      Mem_force_d M B R z r s t ↔ Mem_force_d M B R z r u t := by
    have sN := check_name_l M (check_range_l M Z) pB cs
    have uN := check_name_l M (check_range_l M Z) qB cu
    have e := check_force_bases_l ord Z pB qB cs cu rB rp rq
    exact ⟨mem_force_left_l ord Z sN uN name e,
      mem_force_left_l ord Z uN sN name (eq_force_symm_l Z sN uN e)⟩
  have positive {p α} (h : Rd_entry_d p α V) :
      ∃ a, Check_d M p α a ∧ Mem_force_d M B R z p a t := ((readV p α).mp h).2.2.2
  have negative {p α} (h : Rd_entry_d p α W) :
      ∃ a, Check_d M p α a ∧ Neg_d M B R z (fun r => Mem_force_d M B R z r a t) p :=
    ((readW p α).mp h).2.2.2
  have dense α (aκ : M.mem α κ) p : Dense_d M B R z (fun q => Rd_entry_d q α V ∨ Rd_entry_d q α W) p := by
    intro q qp
    obtain ⟨a,ca,_,_⟩ := zf_check_l M Z qp.1 α
    by_cases hit : ∃ r, Below_d M B R z r q ∧ Mem_force_d M B R z r a t
    · obtain ⟨r,rq,ra⟩ := hit
      obtain ⟨b,cb,_,_⟩ := zf_check_l M Z rq.1 α
      have rb := (rebase qp.1 rq.1 ca cb rq.1 rq.2.2 (ord.refl r rq.1)).mp ra
      exact ⟨r,rq,.inl ((readV r α).mpr ⟨rq.1,aκ,rq.2.1,b,cb,rb⟩)⟩
    · exact ⟨q,below_refl_l ord qp.1 qp.2.1,.inr ((readW q α).mpr
        ⟨qp.1,aκ,qp.2.1,a,ca,fun r rq yes => hit ⟨r,rq,yes⟩⟩)⟩
  refine ⟨V,W,fun p α h => ⟨((readV p α).mp h).1,((readV p α).mp h).2.1⟩,
    fun p α h => ⟨((readW p α).mp h).1,((readW p α).mp h).2.1⟩,dense,?_,?_,?_⟩
  · intro α p q qp
    obtain ⟨b,cb,_,_⟩ := zf_check_l M Z qp.1 α
    constructor
    · intro hp
      obtain ⟨a,ca,pa⟩ := positive hp
      have pB := ((readV p α).mp hp).1
      have qa := (regular_mem_l ord a t).1 p q pB qp pa
      exact (readV q α).mpr ⟨qp.1,((readV p α).mp hp).2.1,qp.2.1,b,cb,
        (rebase pB qp.1 ca cb qp.1 qp.2.2 (ord.refl q qp.1)).mp qa⟩
    · intro hp
      obtain ⟨a,ca,na⟩ := negative hp
      have pB := ((readW p α).mp hp).1
      refine (readW q α).mpr ⟨qp.1,((readW p α).mp hp).2.1,qp.2.1,b,cb,?_⟩
      intro r rq rb
      have rp := below_trans_l ord pB rq qp
      exact na r rp ((rebase pB qp.1 ca cb rq.1 rp.2.2 rq.2.2).mpr rb)
  · intro p α pv pw
    obtain ⟨a,ca,yes⟩ := positive pv
    obtain ⟨b,cb,no⟩ := negative pw
    have pB := ((readV p α).mp pv).1
    have e := check_unique_l M Z.1 (check_ind_l M Z) p α a b ca cb
    exact no p (below_refl_l ord pB ((readV p α).mp pv).2.2.1) (e ▸ yes)
  · intro G generic x a α tx ground aκ
    have value {p s} (gp : G p) (cs : Check_d M p α s) : Qval_d M B R z G s a := by
      obtain ⟨b,sb⟩ := name_value_l (R := R) (z := z) (U := G)
        (check_name_l M (check_range_l M Z) (generic.proper p gp).1 cs)
      exact (Gval_d.unique_l ord Z generic ⟨p,s,gp,cs,sb⟩ ground) ▸ sb
    have yes {p} (gp : G p) (pv : Rd_entry_d p α V) :
        (extension_l M Z B R z G).mem a x := by
      obtain ⟨s,cs,force⟩ := positive pv
      exact (qval_mem_forcing_l ord Z generic (value gp cs) tx).mp ⟨p,gp,force⟩
    have no {p} (gp : G p) (pw : Rd_entry_d p α W) :
        ¬ (extension_l M Z B R z G).mem a x := by
      obtain ⟨s,cs,force⟩ := negative pw
      have n := (generic_neg_l ord Z generic (mem_force_defined_l M Z.1 B R z s t)
        (regular_mem_l ord s t).1).mp ⟨p,gp,force⟩
      exact fun h => n ((qval_mem_forcing_l ord Z generic (value gp cs) tx).mpr h)
    obtain ⟨p,gp⟩ := generic.inhabited
    obtain ⟨r,gr,dec⟩ := generic_pick_l Z generic
      (show Defined_d M (fun q => Rd_entry_d q α V ∨ Rd_entry_d q α W) from by
        let ρ : Env M 3 := ⟨fun i => [α,W,V].get i,fun _ => V⟩
        let φ : UnarySchema 3 := {
          body := .disj (rd_entry0_m .newest (.bound 1) (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
        exact ⟨3,φ,ρ,fun q => (Formula.satisfies_disj_iff ..).trans
          (or_congr (rd_entry0_sat_l Z.1 (ρ.push q) ..) (rd_entry0_sat_l Z.1 (ρ.push q) ..))⟩)
      gp (dense α aκ p)
    refine ⟨⟨fun h => ⟨r,gr,dec.resolve_right (fun rw => no gr rw h)⟩,?_⟩,
      ⟨fun h => ⟨r,gr,dec.resolve_left (fun rv => h (yes gr rv))⟩,?_⟩⟩
    · rintro ⟨p,gp,pv⟩
      exact yes gp pv
    · rintro ⟨p,gp,pw⟩
      exact no gp pw

end YesMetaZFC.SetTheory.Pmax
