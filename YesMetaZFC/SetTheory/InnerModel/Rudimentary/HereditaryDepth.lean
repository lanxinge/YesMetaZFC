import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGrowth

/-! # 单个微后继的有限隶属深度

度量从生成值沿成员关系进入旧传递集所需的步数。筛选、投影不增加配对的
深度，三元组决定统一界。这使秩表可以通过有限次有界分离沿微后继延长。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def Rd_depth_d (U : M.Domain) : Nat → M.Domain → Prop
  | 0, x => M.mem x U
  | n + 1, x => ∀ y, M.mem y x → Rd_depth_d U n y

theorem Rd_depth_d.mono_l {U x : M.Domain} (tr : M.TransitiveSet U) {n m : Nat} (le : n ≤ m)
    (h : Rd_depth_d U n x) : Rd_depth_d U m x := by
  have step {n x} (h : Rd_depth_d U n x) : Rd_depth_d U (n + 1) x := by
    induction n generalizing x with
    | zero => exact tr x h
    | succ n ih => exact fun y hy => ih (h y hy)
  induction le with
  | refl => exact h
  | step _ ih => exact step ih

theorem Rd_depth_d.comp_l {U X x : M.Domain} {n m : Nat} (old : ∀ x, M.mem x U → Rd_depth_d X m x)
    (h : Rd_depth_d U n x) : Rd_depth_d X (m + n) x := by
  induction n generalizing x with
  | zero => exact old x h
  | succ n ih => exact fun y hy => ih (h y hy)

private theorem rd_kpair_depth_l {U a b p : M.Domain} {n : Nat} (ha : Rd_depth_d U n a) (hb : Rd_depth_d U n b)
    (pair : KPair_d M p a b) : Rd_depth_d U (n + 2) p := by
  obtain_dep ⟨s, t, hs, ht, hp⟩ := pair
  intro x hx y hy
  rcases (hp x).mp hx with rfl | rfl
  · exact ((hs y).mp hy).symm ▸ ha
  · exact ((ht y).mp hy).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

private theorem rd_triple_depth_l {U a b c p : M.Domain} (tr : M.TransitiveSet U)
    (ha : M.mem a U) (hb : M.mem b U) (hc : M.mem c U) (triple : Rd_triple_d p a b c) : Rd_depth_d U 4 p := by
  obtain_dep ⟨q, bc, aq⟩ := triple
  exact rd_kpair_depth_l (Rd_depth_d.mono_l tr (n := 0) (by decide) ha) (rd_kpair_depth_l (n := 0) hb hc bc) aq

/-- 一次原 rudimentary 运算的值在旧传递集的五码成员深度内。 -/
theorem rd_fun_depth_l {U a b c x : M.Domain} (tr : M.TransitiveSet U) (ha : M.mem a U) (hb : M.mem b U)
    (hc : M.mem c U) {k : Rd_sym} (v : Rd_fun_d k a b c x) : Rd_depth_d U 5 x := by
  have entry {F x y : M.Domain} (hF : M.mem F U) (xy : Rd_entry_d x y F) := rd_entry_transitive_l tr hF xy
  have depth₁ (h : ∀ z, M.mem z x → M.mem z U) : Rd_depth_d U 5 x :=
    Rd_depth_d.mono_l tr (n := 1) (by decide) h
  have depth₃ (h : ∀ z, M.mem z x → Rd_depth_d U 2 z) : Rd_depth_d U 5 x :=
    Rd_depth_d.mono_l tr (n := 3) (by decide) h
  cases k with
  | pair => exact depth₁ (fun z hz => ((v z).mp hz).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
  | diff => exact depth₁ (fun z hz => tr a ha z ((v z).mp hz).1)
  | prod =>
    apply depth₃
    intro p hp
    obtain_dep ⟨x, y, hx, hy, tag⟩ := (v p).mp hp
    exact rd_kpair_depth_l (n := 0) (tr a ha x hx) (tr b hb y hy) tag
  | mid =>
    intro p hp
    obtain_dep ⟨x, y, z, hy, e, tag⟩ := (v p).mp hp
    balance [rd_triple_depth_l, (entry hb e).1, tr, (entry hb e).2]
  | last =>
    intro p hp
    obtain_dep ⟨x, y, z, hz, e, tag⟩ := (v p).mp hp
    balance [rd_triple_depth_l, (entry hb e).1, (entry hb e).2, tr]
  | union => exact depth₁ fun z hz => ((v z).mp hz).elim (fun y h => tr y (tr a ha y h.1) z h.2)
  | range => exact depth₁ fun z hz => ((v z).mp hz).elim (fun _ h => (entry ha h).2)
  | mem =>
    apply depth₃
    intro p hp
    obtain_dep ⟨x, y, hx, hy, _, tag⟩ := (v p).mp hp
    exact rd_kpair_depth_l (n := 0) (tr a ha x hx) (tr a ha y hy) tag
  | fibers =>
    apply Rd_depth_d.mono_l tr (n := 2) (by decide)
    intro s hs x hx
    obtain_dep ⟨y, _, fiber⟩ := (v s).mp hs
    exact (entry ha ((fiber x).mp hx)).1
  | opair =>
    apply Rd_depth_d.mono_l tr (n := 2) (by decide)
    intro s hs x hx
    rcases (v s).mp hs with one | two
    · exact ((one x).mp hx).symm ▸ ha
    · exact ((two x).mp hx).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  | triple =>
    apply Rd_depth_d.mono_l tr (n := 4) (by decide)
    intro s hs x hx
    rcases (v s).mp hs with one | ⟨p, tag, two⟩
    · exact Rd_depth_d.mono_l tr (n := 0) (by decide) (((one x).mp hx).symm ▸ ha)
    · rcases (two x).mp hx with e | e
      · exact Rd_depth_d.mono_l tr (n := 0) (by decide) (e.symm ▸ ha)
      · exact e.symm ▸ rd_kpair_depth_l (n := 0) hb hc tag
  | adj => exact depth₃ (fun z hz => ((v z).mp hz).elim
      (fun e => Rd_depth_d.mono_l tr (n := 0) (by decide) (e.symm ▸ ha)) (rd_kpair_depth_l (n := 0) hb hc))
  | fiber => exact depth₁ fun z hz => (entry ha ((v z).mp hz)).1

theorem ra_micro_depth_l (k : M.Models KP) {P U V : M.Domain} (tr : M.TransitiveSet U)
    (step : Ra_micro_d P U V) : ∀ y, M.mem y V → Rd_depth_d U 6 y := by
  obtain_dep ⟨S, suc, step⟩ := (ra_micro_iff_l k).mp step
  have tS := ra_succ_trans_l k.1 tr suc
  have old x (hx : M.mem x S) : Rd_depth_d U 1 x := by
    rcases (suc x).mp hx with h | eq
    · exact tr x h
    · exact (k.1.eq_of_same_members x U eq).symm ▸ (fun _ h => h)
  intro y hy
  apply Rd_depth_d.comp_l (n := 5) (m := 1) old
  rcases (step y).mp hy with hy | ⟨op, a, b, c, ha, hb, hc, val⟩ | ⟨x, hx, cut⟩
  · exact Rd_depth_d.mono_l tS (n := 0) (by decide) hy
  · balance [rd_fun_depth_l]
  · exact Rd_depth_d.mono_l tS (n := 1) (by decide) (fun z hz => tS x hx z (cut.1 z hz).1)

end YesMetaZFC.SetTheory.InnerModel
