import YesMetaZFC.SetTheory.Ideal.CardinalSquare
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 短平方沿传递成员嵌入向上绝对 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel KP
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (K : M.Models KP) (L : N.Models KP)
variable (e : M.Domain → N.Domain) (hi : Function.Injective e)
variable (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include hi he

private theorem oc_sq_rank_l {C θ r} (rank : Or_subset_rank_d (kp_pair_l K) C θ r) :
    Or_subset_rank_d (kp_pair_l L) (e C) (e θ) (e r) := by
  let I := kp_pair_l K
  let J := kp_pair_l L
  have forward {a b} := kp_edge_image_l K L e hi he (F := r) (a := a) (b := b)
  have rf := rank.2.1.1.1
  have back {a b} (ab : N.PairMember J a b (e r)) :=
    kp_edge_reflect_l K L e hi he rf.1.1 ab
  refine ⟨(kp_ord_image_l K L e hi he).mp rank.1, kp_bijection_image_l K L e hi he rank.2.1, fun a i ai j => ?_⟩
  obtain ⟨a', i', rfl, rfl, ai'⟩ := back ai
  constructor
  · intro ji
    obtain ⟨j', ji', rfl⟩ := (he i' j).mp ji
    obtain ⟨x, xc, xa, xj⟩ := (rank.2.2 a' i' ai' j').mp ji'
    exact ⟨e x, (kp_mem_image_l e hi he).mpr xc, (kp_mem_image_l e hi he).mpr xa, forward xj⟩
  · rintro ⟨x, xc, xa, xj⟩
    obtain ⟨x', j', rfl, rfl, xj'⟩ := back xj
    exact (kp_mem_image_l e hi he).mpr
      ((rank.2.2 a' i' ai' j').mpr ⟨x', (kp_mem_image_l e hi he).mp xc, (kp_mem_image_l e hi he).mp xa, xj'⟩)

/-- 内模型的平方图、各层的短序型和相容关系一起传到外部宇宙。 -/
theorem oc_card_square_transfer_l {ℓ ν F} (sq : Oc_card_square_d (kp_pair_l K) ℓ ν F) :
    Oc_card_square_d (kp_pair_l L) (e ℓ) (e ν) (e F) := by
  refine ⟨kp_function_image_l K L e hi he sq.1, ?_, ?_, ?_⟩
  · intro β bv lim
    obtain ⟨a, av, rfl⟩ := (he ν β).mp bv
    have al := (kp_limit_image_l K L e hi he).mpr lim
    obtain ⟨C, ac⟩ := sq.2.1 a av al
    exact ⟨e C, kp_edge_image_l K L e hi he ac⟩
  · intro β D bd
    obtain ⟨a, C, rfl, rfl, ac⟩ := kp_edge_reflect_l K L e hi he sq.1.1 bd
    obtain ⟨cl, θ, r, sub, rank⟩ := sq.2.2.1 a C ac
    exact ⟨(oc_club_transfer_l e hi he a C).mpr cl, e θ, e r,
      kp_sub_image_l e he sub, oc_sq_rank_l K L e hi he rank⟩
  · intro γ gv D gd β bg acc
    obtain ⟨g, C, rfl, rfl, gc⟩ := kp_edge_reflect_l K L e hi he sq.1.1 gd
    obtain ⟨b, bg', rfl⟩ := (he g β).mp bg
    obtain ⟨A, ba, cut⟩ := sq.2.2.2 g ((kp_mem_image_l e hi he).mp gv) C gc b bg'
      ((oc_acc_transfer_l e hi he C b).mp acc)
    refine ⟨e A, kp_edge_image_l K L e hi he ba, fun x => ?_⟩
    constructor
    · intro xa
      obtain ⟨a, aa, rfl⟩ := (he A x).mp xa
      exact ⟨(kp_mem_image_l e hi he).mpr ((cut a).mp aa).1, (kp_mem_image_l e hi he).mpr ((cut a).mp aa).2⟩
    · intro ⟨xc, xb⟩
      obtain ⟨a, ac, rfl⟩ := (he C x).mp xc
      exact (kp_mem_image_l e hi he).mpr ((cut a).mpr ⟨ac, (kp_mem_image_l e hi he).mp xb⟩)

end YesMetaZFC.SetTheory.Ideal
