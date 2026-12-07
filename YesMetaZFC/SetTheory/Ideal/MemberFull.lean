import YesMetaZFC.SetTheory.Ideal.Syntax
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 理想、非主性与正规性的满成员比较 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {L : Structure.{u}} {K : Structure.{v}}

/-- 从成员满的包含反射正规性，只把实际正纤维作为临界序数的子集拉回。 -/
theorem il_normal_reflect_l (hL : Extensional L) (hK : Extensional K) (e : L.Domain → K.Domain)
    (ei : Function.Injective e) (full : ∀ a y, K.mem y (e a) ↔ ∃ x, L.mem x a ∧ e x = y)
    {κ J : L.Domain} (cover : ∀ B, K.MemberSubset B (e κ) → ∃ b, e b = B)
    (normal : Id_normal_d (e κ) (e J)) : Id_normal_d κ J := by
  have mem {a b} : K.mem (e a) (e b) ↔ L.mem a b := image_member_l e ei full
  have pos (A : L.Domain) : Id_pos_d κ J A ↔ Id_pos_d (e κ) (e J) (e A) :=
    and_congr (image_subset_iff_l e ei full).symm (not_congr mem.symm)
  have edge (a b g : L.Domain) : Rd_entry_d a b g ↔ Rd_entry_d (e a) (e b) (e g) := by
    let ρ : Env L 3 := ⟨fun i => [a,b,g].get i,fun _ => g⟩
    exact (rd_entry0_sat_l hL ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e ei full (rd_entry0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
        (rd_entry0_sat_l hK (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
  intro A g aP fn reg
  let ρ : Env L 3 := ⟨fun i => [A,κ,g].get i,fun _ => g⟩
  have fn' : Fn0_d (e A) (e κ) (e g) :=
    (fn0_sat_l hK (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei full (fn0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mp
        ((fn0_sat_l hL ρ (.bound 0) (.bound 1) (.bound 2)).mpr fn))
  have regress x y (hx : K.mem x (e A)) (xy : Rd_entry_d x y (e g)) : K.mem y x := by
    obtain ⟨a,ha,rfl⟩ := (full A x).mp hx
    obtain ⟨b,_,rfl⟩ := (full κ y).mp (fn'.bound_l xy).2
    exact mem.mpr (reg a b ha ((edge a b g).mpr xy))
  obtain_dep ⟨β,T,βκ,tP,fiber⟩ := normal _ _ ((pos A).mp aP) fn' regress
  obtain ⟨b,hb,rfl⟩ := (full κ β).mp βκ
  obtain ⟨C,rfl⟩ := cover T tP.1
  exact ⟨b,C,hb,(pos C).mpr tP,fun ξ => mem.symm.trans
    ((fiber (e ξ)).trans (and_congr mem (edge ξ b g).symm))⟩

/-- 完整成员图保持理想中的有限并和单点集。向下封闭只使用指定载体的子集覆盖。 -/
theorem il_ideal_image_l (e : L.Domain → K.Domain) (ei : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ x, L.mem x a ∧ e x = y) {κ J : L.Domain}
    (cover : ∀ B, K.MemberSubset B (e κ) → ∃ b, e b = B) :
    Id_ideal_d κ J ∧ Id_nonprincipal_d κ J ↔ Id_ideal_d (e κ) (e J) ∧ Id_nonprincipal_d (e κ) (e J) := by
  have mem {a b} : K.mem (e a) (e b) ↔ L.mem a b := image_member_l e ei full
  have sub {a b} : K.MemberSubset (e a) (e b) ↔ L.MemberSubset a b := image_subset_iff_l e ei full
  have empty o : (∀ y, ¬ K.mem y (e o)) ↔ ∀ x, ¬ L.mem x o :=
    ⟨fun h x hx => h (e x) (mem.mpr hx),fun h _ hy => ((full o _).mp hy).elim fun x hx => h x hx.1⟩
  have union a b c : (∀ y, K.mem y (e c) ↔ K.mem y (e a) ∨ K.mem y (e b)) ↔
      ∀ x, L.mem x c ↔ L.mem x a ∨ L.mem x b := by
    constructor
    · intro h x
      exact mem.symm.trans ((h (e x)).trans (or_congr mem mem))
    · intro h y
      simp only [full]
      constructor
      · rintro ⟨x,xc,rfl⟩
        exact ((h x).mp xc).imp (fun xa => ⟨x,xa,rfl⟩) (fun xb => ⟨x,xb,rfl⟩)
      · intro ha
        rcases ha with ⟨x,xa,rfl⟩ | ⟨x,xb,rfl⟩
        · exact ⟨x,(h x).mpr (.inl xa),rfl⟩
        · exact ⟨x,(h x).mpr (.inr xb),rfl⟩
  have singleton s x : (∀ y, K.mem y (e s) ↔ y = e x) ↔ ∀ a, L.mem a s ↔ a = x := by
    constructor
    · intro h a
      exact mem.symm.trans ((h (e a)).trans ⟨fun eq => ei eq,congrArg e⟩)
    · intro h y
      exact (full s y).trans ⟨fun ⟨a,ha,ay⟩ => ((h a).mp ha) ▸ ay.symm,
        fun eq => ⟨x,(h x).mpr rfl,eq.symm⟩⟩
  constructor
  · rintro ⟨⟨⟨bounded,⟨o,ho,oJ⟩,down,join⟩,proper⟩,points⟩
    refine ⟨⟨⟨?_,⟨e o,(empty o).mpr ho,mem.mpr oJ⟩,?_,?_⟩,fun h => proper (mem.mp h)⟩,?_⟩
    · intro a aJ
      obtain ⟨a,ha,rfl⟩ := (full J a).mp aJ
      exact sub.mpr (bounded a ha)
    · intro A B aJ ba
      obtain ⟨a,ha,rfl⟩ := (full J A).mp aJ
      have bk : K.MemberSubset B (e κ) := fun y hy => sub.mpr (bounded a ha) y (ba y hy)
      obtain ⟨b,rfl⟩ := cover B bk
      exact mem.mpr (down a b ha (sub.mp ba))
    · intro A B aJ bJ
      obtain ⟨a,ha,rfl⟩ := (full J A).mp aJ
      obtain ⟨b,hb,rfl⟩ := (full J B).mp bJ
      obtain_dep ⟨c,hc,hu⟩ := join a b ha hb
      exact ⟨e c,mem.mpr hc,(union a b c).mpr hu⟩
    · intro x xκ
      obtain ⟨a,ha,rfl⟩ := (full κ x).mp xκ
      obtain_dep ⟨s,h,hx⟩ := points a ha
      exact ⟨e s,mem.mpr h,(singleton s a).mpr hx⟩
  · rintro ⟨⟨⟨bounded,⟨O,he,oJ⟩,down,join⟩,proper⟩,points⟩
    obtain ⟨o,hO,rfl⟩ := (full J O).mp oJ
    refine ⟨⟨⟨fun a aJ => sub.mp (bounded (e a) (mem.mpr aJ)),⟨o,(empty o).mp he,hO⟩,
      fun a b aJ ba => mem.mp (down (e a) (e b) (mem.mpr aJ) (sub.mpr ba)),?_⟩,fun h => proper (mem.mpr h)⟩,?_⟩
    · intro a b ha hb
      obtain_dep ⟨c,hc,hu⟩ := join (e a) (e b) (mem.mpr ha) (mem.mpr hb)
      obtain ⟨v,hv,rfl⟩ := (full J c).mp hc
      exact ⟨v,hv,(union a b v).mp hu⟩
    · intro x xκ
      obtain_dep ⟨s,h,hs⟩ := points (e x) (mem.mpr xκ)
      obtain ⟨v,hv,rfl⟩ := (full J s).mp h
      exact ⟨v,hv,(singleton v x).mp hs⟩

end YesMetaZFC.SetTheory.Ideal
