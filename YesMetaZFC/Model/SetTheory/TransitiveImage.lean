import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Card.Basic

/-! # 传递成员嵌入保持序数、函数及基数比较的见证 -/

namespace YesMetaZFC.SetTheory.KP
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (K : M.Models KP) (L : N.Models KP)
variable (e : M.Domain → N.Domain) (hi : Function.Injective e)
variable (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include hi he

theoremₛ kp_mem_image_l {x a} : N.mem (e x) (e a) ↔ M.mem x a :=
  (he a (e x)).trans ⟨fun ⟨_, ya, eq⟩ => hi eq ▸ ya, fun xa => ⟨x, xa, rfl⟩⟩

omit hi in
theoremₛ kp_sub_image_l {a b} (ab : M.MemberSubset a b) : N.MemberSubset (e a) (e b) :=
  fun y ya => ((he a y).mp ya).elim fun x ⟨xa, eq⟩ => (he b y).mpr ⟨x, ab x xa, eq⟩

include K L in
theoremₛ kp_ord_image_l {a} : M.IsOrdinal a ↔ N.IsOrdinal (e a) := by
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  exact (ord0_sat_l K ρ .newest).symm.trans ((delta0_image_l e hi he (ord0_delta_l .newest) ρ).trans
    (ord0_sat_l L (image_env_l e ρ) .newest))

include K L in
theoremₛ kp_limit_image_l {a} : M.IsLimitOrdinal a ↔ N.IsLimitOrdinal (e a) := by
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  exact (limit0_sat_l K ρ .newest).symm.trans ((delta0_image_l e hi he (limit0_delta_l .newest) ρ).trans
    (limit0_sat_l L (image_env_l e ρ) .newest))

include K L in
theoremₛ kp_omega_image_eq_l {ω ω'} (hm : M.IsOmega ω) (hn : N.IsOmega ω') : e ω = ω' := by
  have lim := (kp_limit_image_l K L e hi he).mp (hm.isLimitOrdinal K)
  rcases ordinal_trichotomy_l L lim.1 (hn.isOrdinal L) with eq | lt | gt
  · exact eq
  · exact (mem_irrefl_d L (e ω) (hn.subset_limitOrdinal L lim (e ω) lt)).elim
  · obtain ⟨a, aw, aw'⟩ := (he ω ω').mp gt
    have al := (kp_limit_image_l K L e hi he).mpr (aw'.symm ▸ hn.isLimitOrdinal L)
    exact (mem_irrefl_d K a (hm.subset_limitOrdinal K al a aw)).elim

theoremₛ kp_code_image_l {p a b} :
    (kp_pair_l L).Codes (e p) (e a) (e b) ↔ (kp_pair_l K).Codes p a b := by
  let ρ := (⟨fun _ => p, fun _ => p⟩ : Env M 1).push a |>.push b
  have pair := (kpair0_sat_l L.1 (image_env_l e ρ) (.bound 2) (.bound 1) .newest).symm.trans
      ((delta0_image_l e hi he (kpair0_delta_l (.bound 2) (.bound 1) .newest) ρ).symm.trans
        (kpair0_sat_l K.1 ρ (.bound 2) (.bound 1) .newest))
  rw [eval_image_env_l, eval_image_env_l, eval_image_env_l] at pair
  change KPair_d N (e p) (e a) (e b) ↔ KPair_d M p a b at pair
  exact pair

theoremₛ kp_edge_image_l {F a b} (ab : M.PairMember (kp_pair_l K) a b F) :
    N.PairMember (kp_pair_l L) (e a) (e b) (e F) := by
  obtain ⟨p, pp, pf⟩ := ab
  exact ⟨e p, (kp_code_image_l K L e hi he).mpr pp, (kp_mem_image_l e hi he).mpr pf⟩

theoremₛ kp_edge_reflect_l {F x y} (f : M.IsSetRelation (kp_pair_l K) F)
    (xy : N.PairMember (kp_pair_l L) x y (e F)) :
    ∃ a b, x = e a ∧ y = e b ∧ M.PairMember (kp_pair_l K) a b F := by
  obtain ⟨q, qq, qF⟩ := xy
  obtain ⟨p, pf, rfl⟩ := (he F q).mp qF
  obtain ⟨a, b, pp⟩ := f p pf
  obtain ⟨xa, yb⟩ := (kp_pair_l L).injective qq ((kp_code_image_l K L e hi he).mpr pp)
  exact ⟨a, b, xa, yb, p, pp, pf⟩

theoremₛ kp_function_image_l {F} (f : M.IsSetFunction (kp_pair_l K) F) :
    N.IsSetFunction (kp_pair_l L) (e F) := by
  refine ⟨fun q qF => ?_, fun x y z xy xz => ?_⟩
  · obtain ⟨p, pf, rfl⟩ := (he F q).mp qF
    obtain ⟨a, b, pp⟩ := f.1 p pf
    exact ⟨e a, e b, (kp_code_image_l K L e hi he).mpr pp⟩
  · obtain ⟨a, b, rfl, rfl, ab⟩ := kp_edge_reflect_l K L e hi he f.1 xy
    obtain ⟨c, d, ec, rfl, cd⟩ := kp_edge_reflect_l K L e hi he f.1 xz
    have eq := hi ec
    subst c
    exact congrArg e (f.2 a b d ab cd)

theoremₛ kp_function_from_to_image_l {F A B} (f : M.IsSetFunctionFromTo (kp_pair_l K) F A B) :
    N.IsSetFunctionFromTo (kp_pair_l L) (e F) (e A) (e B) := by
  have image {x y} (xy : M.PairMember (kp_pair_l K) x y F) := kp_edge_image_l K L e hi he xy
  refine ⟨kp_function_image_l K L e hi he f.1, fun a => ⟨fun aa => ?_, fun ⟨b, ab⟩ => ?_⟩, fun a aa => ?_⟩
  · obtain ⟨x, xa, rfl⟩ := (he A a).mp aa
    obtain ⟨y, _, xy⟩ := f.2.2 x xa
    exact ⟨e y, image xy⟩
  · obtain ⟨x, _, rfl, _, xy⟩ := kp_edge_reflect_l K L e hi he f.1.1 ab
    balance [Iff.mpr, kp_mem_image_l, f.input_mem_of_pairMember]
  · obtain ⟨x, xa, rfl⟩ := (he A a).mp aa
    obtain ⟨y, yb, xy⟩ := f.2.2 x xa
    exact ⟨e y, (kp_mem_image_l e hi he).mpr yb, image xy⟩

theoremₛ kp_injection_image_l {F A B} (f : M.IsSetInjectionFromTo (kp_pair_l K) F A B) :
    N.IsSetInjectionFromTo (kp_pair_l L) (e F) (e A) (e B) := by
  refine ⟨kp_function_from_to_image_l K L e hi he f.1, fun x y z xz yz => ?_⟩
  obtain ⟨a, c, rfl, rfl, ac⟩ := kp_edge_reflect_l K L e hi he f.1.1.1 xz
  obtain ⟨b, d, rfl, eq, bd⟩ := kp_edge_reflect_l K L e hi he f.1.1.1 yz
  have eq' := hi eq
  subst d
  exact congrArg e (f.2 a b c ac bd)

theoremₛ kp_bijection_image_l {F A B} (f : M.IsSetBijectionFromTo (kp_pair_l K) F A B) :
    N.IsSetBijectionFromTo (kp_pair_l L) (e F) (e A) (e B) := by
  refine ⟨kp_injection_image_l K L e hi he f.1, fun y yb => ?_⟩
  obtain ⟨b, bb, rfl⟩ := (he B y).mp yb
  obtain ⟨a, aa, ab⟩ := f.2 b bb
  exact ⟨e a, (kp_mem_image_l e hi he).mpr aa, by balance [kp_edge_image_l]⟩

/-- 外部初始序数在传递内模型中仍为初始序数。 -/
theoremₛ kp_cardinal_reflect_l {a} (ac : N.IsCardinal (kp_pair_l L) (e a)) :
    M.IsCardinal (kp_pair_l K) a := by
  refine ⟨(kp_ord_image_l K L e hi he).mpr ac.1, fun b ba ⟨f, fb⟩ => ?_⟩
  exact ac.2 (e b) ((kp_mem_image_l e hi he).mpr ba) ⟨e f, by balance [kp_bijection_image_l]⟩

end YesMetaZFC.SetTheory.KP
