import YesMetaZFC.SetTheory.Ideal.ShiftFixed
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 有限支撑上的移位与最小见证
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ X H S C D i j a b f g p q x y u v R T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- f 在指标中略过 [i,j)，g 在载体上作相应的移位。
支撑可以不唯一，但沿移位的正像、原像都必须有真实的支撑证书。 -/
structure Fs_action_d (l : M.Models KP) (κ X S i j f g : M.Domain) : Prop where
  shift : Ot_shift_d (kp_pair_l l) κ i j f
  map : Fn0_d X X g
  push : ∀ ⦃x p y⦄, Rd_entry_d x p S → Rd_entry_d x y g →
    ∃ q, Rd_entry_d y q S ∧ Ev_image_d (kp_pair_l l) f p q
  pull : ∀ ⦃y q⦄, Rd_entry_d y q S → Oc_avoid_d i j q →
    ∃ x p, Rd_entry_d x p S ∧ Rd_entry_d x y g ∧ Ev_image_d (kp_pair_l l) f p q
  fixed : ∀ ⦃x p⦄, Rd_entry_d x p S → (∀ z, M.mem z p → Rd_entry_d z z f) → Rd_entry_d x x g

structure Fs_system_d (l : M.Models KP) (ω κ X H S : M.Domain) : Prop where
  total : ∀ x, M.mem x X → ∃ p, Rd_entry_d x p S
  finite : ∀ ⦃x p⦄, Rd_entry_d x p S → M.mem x X ∧ Finite_d (kp_pair_l l) ω p ∧ M.MemberSubset p κ
  realize : ∀ ⦃i j f⦄, Ot_shift_d (kp_pair_l l) κ i j f → ∃ g, Rd_entry_d f g H
  action : ∀ ⦃i j f g⦄, Ot_shift_d (kp_pair_l l) κ i j f → Rd_entry_d f g H → Fs_action_d l κ X S i j f g

variable (l : M.Models KP) in
set_predicate Fs_stable_d / fs_stable_m (κ H C R) in M using (kp_pair_l l), l.1 :=
  ⟪∀ i ∈ C, ∀ j ∈ C, ∀ f g, Ot_shift_d(κ,i,j,f) → rd_entry0_sat_l(f,g,H) →
    ∀ x y u v, rd_entry0_sat_l(x,u,g) → rd_entry0_sat_l(y,v,g) →
    (rd_entry0_sat_l(x,y,R) ↔ rd_entry0_sat_l(u,v,R))⟫

namespace Fs_system_d
variable (sys : Fs_system_d k ω κ X H S)
include sys

theoremₛ move_l (reg : M.IsRegularCardinal I κ) (ij : M.mem i j) (jk : M.mem j κ) :
    ∃ f g, Ot_shift_d I κ i j f ∧ Rd_entry_d f g H ∧ Fs_action_d k κ X S i j f g := by
  obtainₛ α, step := ⟪succₛ(κ)⟫
  obtain_dep ⟨f, _, _, s, _⟩ := ot_gap_reindex_l I Z reg ij jk step
  obtain_dep ⟨g, fg⟩ := sys.realize s
  exact ⟨f,g,s,fg,sys.action s fg⟩

variable {t : M.Domain} (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ)
  (c : Oc_shift_d I κ C) (der : Oc_derivative_d κ C D)
  (id' : M.mem i D) (it : M.mem i t) (td : M.mem t D)
include hw reg c der id' it td

/-- 只在给定纤维中最小化。高端 t 固定，所以反拉不会换掉纤维的参数。 -/
theoremₛ avoid_l {A d} (sub : M.MemberSubset A X) (ne : ∃ x, M.mem x A)
    (di : M.mem d i)
    (back : ∀ ⦃a b f g⦄, M.mem a C → M.mem b C → M.mem d a → M.mem b t →
      Ot_shift_d I κ a b f → Rd_entry_d f g H →
      ∀ x y, Rd_entry_d x y g → M.mem y A → M.mem x A) :
    ∃ y p, M.mem y A ∧ Rd_entry_d y p S ∧ Oc_avoid_d i t p := by
  have ok := reg.isCardinal.1
  obtainₛ B, read := ⟪p ∈ 𝒫(κ) | ∃ y ∈ A, rd_entry0_sat_l(y,p,S)⟫
  have inB {y p} (ya : M.mem y A) (yp : Rd_entry_d y p S) :=
    (read p).mpr ⟨(sys.finite yp).2.2,y,ya,yp⟩
  have fam p (pb : M.mem p B) : Finite_d I ω p ∧ M.MemberSubset p κ := by
    obtain_dep ⟨_, _, _, yp⟩ := (read p).mp pb
    exact (sys.finite yp).2
  obtain_dep ⟨x, xa⟩ := ne
  obtain_dep ⟨p, xp⟩ := sys.total x (sub x xa)
  obtain_dep ⟨q, qb, min⟩ := op_least_l Z I hw ok ⟨p,inB xa xp⟩ fam
  obtain_dep ⟨_, y, ya, yq⟩ := (read q).mp qb
  refine ⟨y,q,ya,yq,?_⟩
  apply Classical.byContradiction
  intro hit
  obtain_dep ⟨a,b,ac,bc,da,ab,bt,av,moved⟩ :=
    c.gap_l I Z hw ok (fam q qb).1 der id' it td di hit
  obtain_dep ⟨f,g,s,fg,act⟩ := sys.move_l Z reg ab (c.1.1.1 b bc)
  obtain_dep ⟨z,r,zr,zy,image⟩ := act.pull yq av
  obtain_dep ⟨w,wq,shift⟩ := moved f s
  have lt := s.support_lt_l I Z ok hw (fam q qb).1 (fam q qb).2 (sys.finite zr).2.2 image wq shift
  rcases min r (inB (back ac bc da bt s fg z y zy ya) zr) with eq | gt
  · exact Op_lt_d.irrefl_l (eq ▸ lt)
  · exact lt.asymm_l k (fun v vq => ok.mem ((fam q qb).2 v vq)) gt

end Fs_system_d

end YesMetaZFC.SetTheory.Internal
