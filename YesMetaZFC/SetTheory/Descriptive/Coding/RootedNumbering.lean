import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound

/-! # 为带根成员图预留编号并延迟实数读位 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Rc_clock_d / rc_clock_m (ω o a k) in M using (Extensional M) :=
  ⟪(k ∈ ω ∧ ∃ v ∈ ω, kpair0_sat_l(a,k,v)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,o) ∧ ¬ (∃ i ∈ ω, ∃ v ∈ ω, kpair0_sat_l(a,i,v)))⟫

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Rc_number_d / rc_number_m (ω o s f a y) in M using I, (Extensional M) :=
  ⟪∃ k v p, Rc_clock_d(ω,o,a,k) ∧ rd_entry0_sat_l(a,v,f) ∧ oc_pair_sat_l(k,v,p) ∧ oc_pair_sat_l(s,p,y)⟫

/-- 自然数有序对的第一坐标不超过其新编号，且所有新编号都避开预留初段。 -/
theorem rc_delayed_number_l (z : M.Models ZF) {ω V o s : M.Domain} (hw : M.IsOmega ω)
    (ow : M.mem o ω) (sw : M.mem s ω)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) V ω) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ e, M.IsSetInjectionFromTo I e V ω ∧
      (∀ a y, Rd_entry_d a y e → M.MemberSubset s y) ∧
      ∀ a y k v, Rd_entry_d a y e → M.mem k ω → M.mem v ω → KPair_d M a k v → M.MemberSubset k y := by
  let I := kp_pair_l (ZF.modelsKP z)
  let kp := ZF.modelsKP z
  let ord := hw.isOrdinal kp
  obtain ⟨f,inj⟩ := small
  let ρ : Env M 4 := ⟨fun i => [ω,o,s,f].get i,fun _ => o⟩
  let φ : BinarySchema 4 := {code := closedₛ rc_number_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat a y : φ.denote ρ a y ↔ Rc_number_d I ω o s f a y := readₛ rc_number_sat_l I z.1 ..
  have ckω {a k} (h : Rc_clock_d ω o a k) : M.mem k ω := h.elim And.left (fun h => h.1.symm ▸ ow)
  have clock a : ∃ k, Rc_clock_d ω o a k := by
    classical
    by_cases h : ∃ k, M.mem k ω ∧ ∃ v, M.mem v ω ∧ KPair_d M a k v
    · obtain ⟨k,kw,v,vw,kv⟩ := h
      exact ⟨k,.inl ⟨kw,v,vw,kv⟩⟩
    · exact ⟨o,.inr ⟨rfl,h⟩⟩
  have ck_eq {a k l} (h : Rc_clock_d ω o a k) (g : Rc_clock_d ω o a l) : k = l := by
    rcases h with ⟨kw,u,uw,ku⟩ | ⟨rfl,none⟩ <;> rcases g with ⟨lw,v,vw,lv⟩ | ⟨rfl,none'⟩
    · exact (kpair_injective_l M ku lv).1
    · exact (none' ⟨k,kw,u,uw,ku⟩).elim
    · exact (none ⟨l,lw,v,vw,lv⟩).elim
    · rfl
  have total a (aV : M.mem a V) : ∃ y, φ.denote ρ a y := by
    obtain ⟨k,ck⟩ := clock a
    obtain ⟨v,vw,av⟩ := inj.1.2.2 a aV
    have kw := ckω ck
    obtain ⟨p,hp⟩ := oc_pair_exists_l I z (ord.mem kw) (ord.mem vw)
    obtain ⟨y,hy⟩ := oc_pair_exists_l I z (ord.mem sw) (ord.mem (oc_pair_natural_l I z hw kw vw hp))
    exact ⟨y,(sat a y).mpr ⟨k,v,p,ck,av,hp,hy⟩⟩
  have unique a (_ : M.mem a V) y y' (h : φ.denote ρ a y) (g : φ.denote ρ a y') : y = y' := by
    obtain ⟨k,v,p,ck,av,hp,hy⟩ := (sat a y).mp h
    obtain ⟨l,w,q,cl,aw,hq,hy'⟩ := (sat a y').mp g
    have el := ck_eq ck cl
    have ew := inj.1.1.2 a v w av aw
    subst l w
    have eq := oc_pair_unique_l I z hp hq
    subst q
    exact oc_pair_unique_l I z hy hy'
  have typed a y (_ : M.mem a V) (h : φ.denote ρ a y) : M.mem y ω := by
    obtain ⟨k,v,p,ck,av,hp,hy⟩ := (sat a y).mp h
    exact oc_pair_natural_l I z hw sw (oc_pair_natural_l I z hw (ckω ck) (inj.1.output_mem_of_pairMember av) hp) hy
  have inject a b y (_ : M.mem a V) (_ : M.mem b V) (h : φ.denote ρ a y) (g : φ.denote ρ b y) : a = b := by
    obtain ⟨k,v,p,_,av,hp,hy⟩ := (sat a y).mp h
    obtain ⟨l,w,q,_,bw,hq,hy'⟩ := (sat b y).mp g
    have eq := (oc_pair_injective_l I z hy hy').2
    subst q
    exact inj.2 a b v av ((oc_pair_injective_l I z hp hq).2.symm ▸ bw)
  obtain ⟨e,ef,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ total unique typed
  have ei a b y (ay : Rd_entry_d a y e) (by₀ : Rd_entry_d b y e) : a = b := by
    obtain ⟨aV,h⟩ := (graph a y).mp ay
    obtain ⟨bV,g⟩ := (graph b y).mp by₀
    exact inject a b y aV bV h g
  refine ⟨e,⟨ef,ei⟩,?_,?_⟩
  · intro a y ay
    obtain ⟨k,v,p,ck,av,hp,hy⟩ := (sat a y).mp ((graph a y).mp ay).2
    exact oc_pair_left_bound_l I z hw sw (oc_pair_natural_l I z hw (ckω ck) (inj.1.output_mem_of_pairMember av) hp) hy
  · intro a y k v ay kw vw pair
    obtain ⟨l,w,p,cl,aw,hp,hy⟩ := (sat a y).mp ((graph a y).mp ay).2
    have eq := ck_eq (.inl ⟨kw,v,vw,pair⟩) cl
    subst l
    have ww := inj.1.output_mem_of_pairMember aw
    exact fun x hx => oc_pair_right_bound_l I z hw sw (oc_pair_natural_l I z hw kw ww hp) hy x
      (oc_pair_left_bound_l I z hw kw ww hp x hx)

end YesMetaZFC.SetTheory.Descriptive
