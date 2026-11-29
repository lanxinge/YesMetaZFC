import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryExtWitness
import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead

/-! # 同一数字表上的外延性鉴别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Il_ext_fail_d / il_ext_fail_m (ω one v:10) in M using ext :=
  ⟪v[0] ∈ ω ∧ v[1] ∈ ω ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(v[0] ,v[1] ) ∧
    kpair0_sat_l(v[2] ,v[0] ,v[1] ) ∧ kpair0_sat_l(v[4] ,v[3] ,v[0] ) ∧
    kpair0_sat_l(v[5] ,v[3] ,v[1] ) ∧ Formula.satisfies_extensionalEq_iff_eq(v[6] ,one) ∧
    ¬ (Formula.satisfies_extensionalEq_iff_eq(v[7] ,one) ∧
      ¬ (Formula.satisfies_extensionalEq_iff_eq(v[8] ,one) ↔ Formula.satisfies_extensionalEq_iff_eq(v[9] ,one)))⟫

private def il_ext_tpl_m : Nr_tpl 10 5 6 where
  guard := il_ext_fail_m (.bound 10) (.bound 14) (fun i => .bound (i.castAdd 5))
  closed := il_ext_fail_m_freeClosed _ _ _ rfl rfl (fun _ => rfl)
  bounded := .conj (.mem ..) (.conj (.mem ..) (.conj (.neg (.atom ..)) (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (.atom ..)
      (.neg (.conj (.atom ..) (.neg (.iff (.atom ..) (.atom ..)))))))))))
  tag := fun i => ([11,11,13,11,12,12] : List (Fin 15)).get i
  key := fun i => ([0,1,2,3,4,5] : List (Fin 15)).get i
  value := fun i => ([6,6,3,7,8,9] : List (Fin 10)).get i

def il_ext_rule_m (ω A k dt rt t one : M.Domain) : Af_rule M :=
  il_ext_tpl_m.rule_m A k (fun i => [ω,dt,rt,t,one].get i)

/-- 区别证人须在载体中，且它到两个编号的边读数一真一假。 -/
theorem il_ext_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A k I J dt rt t one D R G f : M.Domain} {X Y : Nat → M.Domain}
    (ref : Wc_iso_d I J A k) (iw : M.MemberSubset I ω) (ωA : M.MemberSubset ω A)
    (box : M.MemberSubset (X 1) A) (grid : Nr_grid_d ω X Y)
    (dw : M.MemberSubset D ω) (ff : Fn0_d ω ω f) (wit : Fn0_d (X 1) ω G) (ow : M.mem one ω)
    (dom : Nr_bits_read_d A k f one ω dt D) (edge : Nr_bits_read_d A k f one (X 1) rt R)
    (col : ∀ p, M.mem p (X 1) → ∀ j, (Nr_tag_value_d A k f t p j ↔ Rd_entry_d p j G))
    (keyD : ∀ x p, M.mem x ω → KPair_d M p dt x → M.mem p A)
    (keyR : ∀ x p, M.mem x (X 1) → KPair_d M p rt x → M.mem p A) :
    ¬ (il_ext_rule_m ω A k dt rt t one).reject_d f ↔
      ∀ x y p j, M.mem x D → M.mem y D → x ≠ y → KPair_d M p x y →
        Rd_entry_d p j G → M.mem j D ∧ Il_diff_d R x y j := by
  classical
  let a (i : Fin 5) : M.Domain := [ω,dt,rt,t,one].get i
  have guard (v : Fin 10 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 10 5 (fun _ => M.Domain) v a,fun _ => A⟩ : Env M 15)
        il_ext_tpl_m.guard ↔ Il_ext_fail_d ω one v := by
    have h := il_ext_fail_sat_l ext
      (⟨@Fin.addCases 10 5 (fun _ => M.Domain) v a,fun _ => A⟩ : Env M 15)
      (.bound 10) (.bound 14) (fun i => .bound (i.castAdd 5))
    simpa only [il_ext_tpl_m,Definitional.Term.eval,Fin.addCases_left] using! h
  have rule := il_ext_tpl_m.rule_l (k := k) ext ωA ff a
  have check {x y j p q b d₁ d₂ : M.Domain} (xw : M.mem x ω) (yw : M.mem y ω) (jw : M.mem j ω)
      (cp : KPair_d M p j x) (cq : KPair_d M q j y) (rb : Nr_tag_value_d A k f dt j b)
      (r₁ : Nr_tag_value_d A k f rt p d₁) (r₂ : Nr_tag_value_d A k f rt q d₂) :
      (b = one ∧ ¬ (d₁ = one ↔ d₂ = one)) ↔ M.mem j D ∧ Il_diff_d R x y j := by
    rw [nr_bit_eq_l ext ref ff dom jw rb,
      nr_edge_eq_l ext ref ff grid edge jw xw cp r₁,nr_edge_eq_l ext ref ff grid edge jw yw cq r₂]
    apply and_congr_right
    intro _
    refine ⟨fun no => ?_,fun diff eq => ?_⟩
    · by_cases h : Rd_entry_d j x R
      · exact .inl ⟨h,fun k => no ⟨fun _ => k,fun _ => h⟩⟩
      · exact .inr ⟨Classical.byContradiction (fun k => no ⟨fun hx => (h hx).elim,fun hy => (k hy).elim⟩),h⟩
    · exact diff.elim (fun ⟨h,k⟩ => k (eq.mp h)) (fun ⟨h,k⟩ => k (eq.mpr h))
  refine ⟨fun ok x y p j xD yD ne cp pj => ?_,fun ok => ?_⟩
  · apply Classical.byContradiction
    intro no
    have xw := dw x xD
    have yw := dw y yD
    have jw := (wit.bound_l pj).2
    have pX := (grid.square_l p).mpr ⟨x,xw,y,yw,cp⟩
    obtain ⟨q,cq⟩ := pair j x
    obtain ⟨s,cs⟩ := pair j y
    have qX := (grid.square_l q).mpr ⟨j,jw,x,xw,cq⟩
    have sX := (grid.square_l s).mpr ⟨j,jw,y,yw,cs⟩
    obtain ⟨b,i,ci,ib⟩ := nr_tag_value_exists_l pair iw ref ff (keyD j · jw)
    obtain ⟨e,l,cl,le⟩ := nr_tag_value_exists_l pair iw ref ff (keyR q · qX)
    obtain ⟨g,n,cn,ng⟩ := nr_tag_value_exists_l pair iw ref ff (keyR s · sX)
    have rb : Nr_tag_value_d A k f dt j b := ⟨i,ci,ib⟩
    have re : Nr_tag_value_d A k f rt q e := ⟨l,cl,le⟩
    have rg : Nr_tag_value_d A k f rt s g := ⟨n,cn,ng⟩
    let vals : List {u : M.Domain // M.mem u A} :=
      [⟨x,ωA x xw⟩,⟨y,ωA y yw⟩,⟨p,box p pX⟩,⟨j,ωA j jw⟩,⟨q,box q qX⟩,⟨s,box s sX⟩,
        ⟨one,ωA one ow⟩,⟨b,ωA b (ff.bound_l ib).2⟩,⟨e,ωA e (ff.bound_l le).2⟩,⟨g,ωA g (ff.bound_l ng).2⟩]
    let w : Fin 10 → M.Domain := fun m => (vals.get m).val
    exact (not_congr rule).mp ok ⟨w,fun m => (vals.get m).property,
      (guard w).mpr ⟨xw,yw,ne,cp,cq,cs,rfl,fun h => no ((check xw yw jw cq cs rb re rg).mp h)⟩,
      fun m => Fin.cases ((dom x xw).mpr xD) (Fin.cases ((dom y yw).mpr yD) (Fin.cases ((col p pX j).mpr pj)
        (Fin.cases rb (Fin.cases re (Fin.cases rg (fun m => Fin.elim0 m)))))) m⟩
  · apply (not_congr rule).mpr
    rintro ⟨w,_,h,read⟩
    obtain ⟨xw,yw,ne,cp,cq,cs,yes,no⟩ := (guard w).mp h
    have dx : Nr_tag_value_d A k f dt (w 0) (w 6) := read 0
    have dy : Nr_tag_value_d A k f dt (w 1) (w 6) := read 1
    have pX := (grid.square_l (w 2)).mpr ⟨w 0,xw,w 1,yw,cp⟩
    have pj := (col (w 2) pX (w 3)).mp (read 2)
    have rb : Nr_tag_value_d A k f dt (w 3) (w 7) := read 3
    have re : Nr_tag_value_d A k f rt (w 4) (w 8) := read 4
    have rg : Nr_tag_value_d A k f rt (w 5) (w 9) := read 5
    exact no ((check xw yw (wit.bound_l pj).2 cq cs rb re rg).mpr
      (ok _ _ _ _ ((nr_bit_eq_l ext ref ff dom xw dx).mp yes) ((nr_bit_eq_l ext ref ff dom yw dy).mp yes) ne cp pj))

end YesMetaZFC.SetTheory.Pmax
