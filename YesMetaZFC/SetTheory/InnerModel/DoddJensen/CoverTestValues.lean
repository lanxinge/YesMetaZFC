import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestLevel

/-! # 共同坐标上的代表与逐点运算

一个代表记录一张低域函数图及其在传递坍塌中的值。逐点断言只要求在
该坐标命中的一张低表上成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ : M.Domain}
  {l : M.Models KP} {t : Dj_collapse_m l R η L a X N r Ξ}

structure Dj_val_m (s : Dj_site_m t) where
  fn : M.Domain
  val : M.Domain
  member : M.mem fn s.W
  out : Dj_output_d t.F t.B fn s.ξ val

namespace Dj_val_m
variable {s : Dj_site_m t} (x : Dj_val_m s)

abbrev at_d (i a : M.Domain) : Prop := Rd_entry_d i a x.fn

theoremₛ inside_l : M.mem x.val t.U := x.out.elim fun _ b => (t.iso.function.bound_l b.2).2

theoremₛ row_l {i} (iv : M.mem i s.v) : ∃ y, M.mem y X ∧ x.at_d i y :=
  (s.win.functions _ x.member).2.1 i iv

theoremₛ mem_l {i y} (iy : x.at_d i y) : M.mem y X := ((s.win.functions _ x.member).bound_l iy).2

theoremₛ unique_l {i y z} (iy : x.at_d i y) (iz : x.at_d i z) : y = z :=
  (fn0_function_l l (s.win.functions _ x.member)).1.2 i y z iy iz

def on_d (P : M.Domain → Prop) : Prop :=
  Dj_at_seed_d r s.ξ fun i => ∀ a, x.at_d i a → P a

def two_d (y : Dj_val_m s) (P : M.Domain → M.Domain → Prop) : Prop :=
  Dj_at_seed_d r s.ξ fun i => ∀ a b, x.at_d i a → y.at_d i b → P a b

def three_d (y z : Dj_val_m s) (P : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  Dj_at_seed_d r s.ξ fun i => ∀ a b c, x.at_d i a → y.at_d i b → z.at_d i c → P a b c

end Dj_val_m

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {s : Dj_site_m t}

namespace Dj_val_m
variable (x y z : Dj_val_m s)

theoremₛ extend_l (x y : Dj_val_m s) {Q : M.Domain → M.Domain → Prop} (hit : x.two_d y Q)
    {z} (zu : M.mem z t.U) :
    ∃ u : Dj_site_m t, ∃ f g w : Dj_val_m u, f.val = x.val ∧ g.val = y.val ∧
      w.val = z ∧ f.two_d g Q := by
  obtain_dep ⟨u,p,l,proj,lu,lz⟩ := t.add_l Z s zu
  obtain_dep ⟨f,fu,fx,first⟩ := proj.2 x.member x.out
  obtain_dep ⟨g,gu,gy,second⟩ := proj.2 y.member y.out
  refine ⟨u,⟨f,x.val,fu,fx⟩,⟨g,y.val,gu,gy⟩,⟨l,z,lu,lz⟩,rfl,rfl,rfl,?_⟩
  have move := u.win.pull_l Z u.coord proj.1 (s.win.inter_l Z (s.win.principal_l Z s.coord) hit)
  refine move.mono_l ?_
  rintro i ⟨j,ij,jv,yes⟩ a b ia ib
  exact yes a b (first i j ij jv a ia) (second i j ij jv b ib)

theoremₛ delta₁_l {φ : Formula 1 1} (hd : φ.IsDelta0) (cl : φ.FreeClosed)
    {P : M.Domain → Prop} (read : ∀ ρ : Env M 1, Formula.satisfies ρ φ ↔ P (ρ.bound 0)) :
    x.on_d (fun a => P a ↔ P x.val) := by
  let ρ : Env M 1 := ⟨fun _ => x.val,fun _ => x.val⟩
  have test := t.delta_l Z s hd cl (fun _ => x.fn) (fun _ => x.member) ρ (fun _ => x.out)
  exact test.mono_l fun i h a ia => (read ⟨fun _ => a,fun _ => i⟩).symm.trans
    ((h (fun _ => a) (fun _ => ia)).trans (read ρ))

theoremₛ delta₂_l {φ : Formula 1 2} (hd : φ.IsDelta0) (cl : φ.FreeClosed)
    {P : M.Domain → M.Domain → Prop}
    (read : ∀ ρ : Env M 2, Formula.satisfies ρ φ ↔ P (ρ.bound 0) (ρ.bound 1)) :
    x.two_d y (fun a b => P a b ↔ P x.val y.val) := by
  let ρ : Env M 2 := ⟨Fin.cases x.val (fun _ => y.val),fun _ => x.val⟩
  have test := t.delta_l Z s hd cl (Fin.cases x.fn (fun _ => y.fn))
    (Fin.cases x.member (fun _ => y.member)) ρ (Fin.cases x.out (fun _ => y.out))
  refine test.mono_l fun i h a b ia ib => ?_
  let e : Fin 2 → M.Domain := Fin.cases a (fun _ => b)
  exact (read ⟨e,fun _ => i⟩).symm.trans ((h e (Fin.cases ia (fun _ => ib))).trans (read ρ))

theoremₛ delta₃_l {φ : Formula 1 3} (hd : φ.IsDelta0) (cl : φ.FreeClosed)
    {P : M.Domain → M.Domain → M.Domain → Prop}
    (read : ∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ P (ρ.bound 0) (ρ.bound 1) (ρ.bound 2)) :
    x.three_d y z (fun a b c => P a b c ↔ P x.val y.val z.val) := by
  let ρ : Env M 3 := ⟨Fin.cases x.val (Fin.cases y.val (fun _ => z.val)),fun _ => x.val⟩
  have test := t.delta_l Z s hd cl (Fin.cases x.fn (Fin.cases y.fn (fun _ => z.fn)))
    (Fin.cases x.member (Fin.cases y.member (fun _ => z.member))) ρ
    (Fin.cases x.out (Fin.cases y.out (fun _ => z.out)))
  refine test.mono_l fun i h a b c ia ib ic => ?_
  let e : Fin 3 → M.Domain := Fin.cases a (Fin.cases b (fun _ => c))
  exact (read ⟨e,fun _ => i⟩).symm.trans
    ((h e (Fin.cases ia (Fin.cases ib (fun _ => ic)))).trans (read ρ))

theoremₛ eq_l : x.two_d y (fun a b => a = b ↔ x.val = y.val) :=
  x.delta₂_l Z y (P := Eq) (φ := Formula.extensionalEq (.bound 0) (.bound 1)) (.atom ..)
    ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
    (fun ρ => Formula.satisfies_extensionalEq_iff_eq Z.1 ρ (.bound 0) (.bound 1))

theoremₛ member_l : x.two_d y (fun a b => M.mem a b ↔ M.mem x.val y.val) :=
  x.delta₂_l Z y (P := M.mem) (φ := .mem (.bound 0) (.bound 1)) (.mem ..)
    ⟨rfl,rfl⟩ (fun _ => Iff.rfl)

theoremₛ pair_l : x.three_d y z (fun a b c => KPair_d M a b c ↔ KPair_d M x.val y.val z.val) :=
  x.delta₃_l Z y z (P := KPair_d M) (φ := kpair0_m (.bound 0) (.bound 1) (.bound 2))
    (kpair0_delta_l ..) (kpair0_m_freeClosed _ _ _ rfl rfl rfl)
    (fun ρ => kpair0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))

theoremₛ nonempty_l : x.on_d (fun a => (∃ z, M.mem z a) ↔ ∃ z, M.mem z x.val) :=
  x.delta₁_l Z (P := fun a => ∃ z, M.mem z a) (φ := Formula.existsMem .newest .truth)
    (.existsMem _ .truth) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
    (fun ρ => (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun _ => and_iff_left trivial))

end Dj_val_m
end YesMetaZFC.SetTheory.InnerModel
