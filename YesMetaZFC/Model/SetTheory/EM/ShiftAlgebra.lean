import YesMetaZFC.Model.SetTheory.EM.ShiftWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationAlgebra

/-! # 移位不变关系对布尔运算和关系复合的封闭性
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ X H S C D i j a b f g p q x y u v R T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
section
variable (sys : Fs_system_d k ω κ X H S)

variable (l : M.Models KP) in
/-- 对某个闭无界集中的全部移位都不变。 -/
set_predicate Fs_good_d / fs_good_m (κ H R) in M using l, (kp_pair_l l), l.1 :=
  ⟪∃ C, Oc_shift_d(κ,C) ∧ Fs_stable_d(κ,H,C,R)⟫

namespace Fs_system_d
local_alias "Good" => Rj_rel_d X (Fs_good_d k κ H)
include sys

theoremₛ form_l {P : M.Domain → M.Domain → Prop} (c : Oc_shift_d I κ C)
    (spec : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ P x y)
    (move : ∀ ⦃i j f g x y u v⦄, M.mem i C → M.mem j C → Ot_shift_d I κ i j f → Rd_entry_d f g H →
      Rd_entry_d x u g → Rd_entry_d y v g → (P x y ↔ P u v)) : Good P := by
  have read x (xx : M.mem x X) y (yx : M.mem y X) := (spec x y).trans
    ((and_iff_right xx).trans (and_iff_right yx))
  refine ⟨R,⟨C,c,?_⟩,read⟩
  intro i ic j jc f g s fg x y u v xu yv
  have act := sys.action s fg
  obtain ⟨xx, ux⟩ := act.map.bound_l xu
  obtain ⟨yx, vx⟩ := act.map.bound_l yv
  exact (read x xx y yx).trans ((move ic jc s fg xu yv).trans (read u ux v vx).symm)

theoremₛ flip_l (r : Fs_good_d k κ H R) : Good (fun x y => Rd_entry_d y x R) := by
  obtain_dep ⟨C, c, hold⟩ := r
  obtainₛ B, _rb, read := ⟪x,y ∈ X | rd_entry0_sat_l(y,x,R)⟫ using I
  apply sys.form_l Z c read
  intro i j f g x y u v ic jc s fg xu yv
  exact hold i ic j jc f g s fg y x v u yv xu

theoremₛ neg_l .. (r) : Good (fun x y => ¬ Rd_entry_d x y R) := by
  obtain_dep ⟨C, c, hold⟩ := r
  obtainₛ B, _rb, read := ⟪x,y ∈ X | ¬ rd_entry0_sat_l(x,y,R)⟫ using I
  apply sys.form_l Z c read
  intro i j f g x y u v ic jc s fg xu yv
  exact not_congr (hold i ic j jc f g s fg x y u v xu yv)

end Fs_system_d
end

section
variable (A : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l A
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (sys : Fs_system_d l ω κ X H S)
namespace Fs_system_d
local_alias "Given" => Rj_rel_d X (Fs_good_d l κ H)
include sys hw wk reg

omit sys in
theoremₛ align_l (r : Fs_good_d l κ H R) (t : Fs_good_d l κ H T) :
    ∃ C, Oc_shift_d J κ C ∧ Fs_stable_d l κ H C R ∧ Fs_stable_d l κ H C T := by
  obtain_dep ⟨D, d, left⟩ := r
  obtain_dep ⟨E, e, right⟩ := t
  obtain_dep ⟨C, c, both⟩ := oc_inter_club_l J z hw wk reg d.1 e.1
  have low i ic := ((both i).mp ic).1
  have high i ic := ((both i).mp ic).2
  refine ⟨C,⟨c,?_⟩,fun i ic j jc => left i (low i ic) j (low j jc),
    fun i ic j jc => right i (high i ic) j (high j jc)⟩
  intro i ic j jc f s x y xy
  exact (both x).trans ((and_congr (d.2 i (low i ic) j (low j jc) f s x y xy)
    (e.2 i (high i ic) j (high j jc) f s x y xy)).trans (both y).symm)

theoremₛ inter_l .. (r t) : Given (fun x y => Rd_entry_d x y R ∧ Rd_entry_d x y T) := by
  obtain_dep ⟨C, c, left, right⟩ := align_l A hw wk reg r t
  obtainₛ B, _rb, read := ⟪x,y ∈ X | rd_entry0_sat_l(x,y,R) ∧ rd_entry0_sat_l(x,y,T)⟫ using J
  apply sys.form_l z c read
  intro i j f g x y u v ic jc s fg xu yv
  exact and_congr (left i ic j jc f g s fg x y u v xu yv) (right i ic j jc f g s fg x y u v xu yv)

theoremₛ comp_l .. (r t) :
    Given (fun x y => ∃ z, M.mem z X ∧ Rd_entry_d x z R ∧ Rd_entry_d z y T) := by
  obtain_dep ⟨C, c, left, right⟩ := align_l A hw wk reg r t
  obtain_dep ⟨D, der, sub, d⟩ := c.derivative_l J z hw wk reg
  obtainₛ B, _rb, read := ⟪x,y ∈ X | ∃ z ∈ X, rd_entry0_sat_l(x,z,R) ∧ rd_entry0_sat_l(z,y,T)⟫ using J
  apply sys.form_l z d read
  intro i j f g x y u v id' jd s fg xu yv
  refine ⟨?_,sys.reflect_l A hw wk reg c der d left right id' jd s fg xu yv⟩
  rintro ⟨z,zx,xz,zy⟩
  obtain_dep ⟨w,wx,zw⟩ := (sys.action s fg).map.2.1 z zx
  exact ⟨w,wx,(left _ (sub i id') _ (sub j jd) f g s fg x z u w xu zw).mp xz,
    (right _ (sub i id') _ (sub j jd) f g s fg z y w v zw yv).mp zy⟩

end Fs_system_d
end

end YesMetaZFC.SetTheory.Internal
