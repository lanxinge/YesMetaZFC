import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCoordinates
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 后继高度的单一坐标

在共同 Jensen 段中统一选取每个初段到固定序数 v 的单射。
按目标单射给出的号码在源上反读，得到一项值为指定低坐标的投影。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X δ Y j v H T η R : M.Domain}

section
variable (a : Extensional M)
private set_predicate Dj_inj_list_d / dj_inj_list_m (κ v H F) in M using a :=
  ⟪∀ x ∈ κ, ∃ f ∈ H, rd_entry0_sat_l(x,f,F) ∧ co_inj0_sat_l(x,v,f)⟫

private set_predicate Dj_inverse_d / dj_inverse_m (i H F y x) in M using a :=
  ⟪∀ f ∈ H, rd_entry0_sat_l(x,f,F) → ∀ z ∈ x,
    rd_entry0_sat_l(z,i,f) → Formula.satisfies_extensionalEq_iff_eq(z,y)⟫

private set_predicate Dj_inverse_all_d / dj_inverse_all_m (κ i H F p) in M using a :=
  ⟪∀ x ∈ κ, ∀ y ∈ κ, rd_entry0_sat_l(x,y,p) → Dj_inverse_d(i,H,F,y,x)⟫
end

private theoremₛ dj_inj_list_delta_l {n} (κ v H F : Term n) :
    (dj_inj_list_m κ v H F).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (co_inj0_delta_l ..)))

private theoremₛ dj_inverse_delta_l {n} (i H F y x : Term n) :
    (dj_inverse_m i H F y x).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))

private theoremₛ dj_inverse_all_delta_l {n} (κ i H F p : Term n) :
    (dj_inverse_all_m κ i H F p).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (dj_inverse_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (s : Dj_frame_d k κ X δ Y j) (ht : Rd_entry_d H T j)
include s ht

private theoremₛ Dj_frame_d.index_list_l (oe : M.IsOrdinal η) (lev : Ja_value_d R η X)
    (vv : Rd_entry_d v v j)
    (number : ∀ x, M.mem x δ → ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f x v) :
    ∃ F G, Fn0_d κ H F ∧ Rd_entry_d F G j ∧ Dj_inj_list_d κ v H F ∧ Dj_inj_list_d δ v T G := by
  have fn := s.inject.1
  have vl := fn.input_mem_of_pairMember vv
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.existsMem (.bound 2)
    (co_inj0_m (.bound 1) (.bound 4) .newest))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ x, M.mem x a → ∃ f, M.mem f b ∧ M.IsSetInjectionFromTo I f x c := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
      co_inj0_sat_l Z.1,co_inj0_iff_l k]
    rfl
  have test := s.delta (p := φ) (.forallMem _ (.existsMem _ (co_inj0_delta_l ..)))
    (by simp -implicitDefEqProofs [φ])
    (ρ κ H v) (ρ δ T v) (Fin.cases s.move (Fin.cases ht (fun _ => vv)))
  have src := (sat κ H v).mp (test.mpr ((sat δ T v).mpr number))
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ co_inj0_m .newest (.bound 2) (.bound 1)
    delta0 := deltaₛ co_inj0_delta_l .. }
  let τ : Env M 1 := ⟨fun _ => v,fun _ => v⟩
  have check x f : ψ.denote τ f x ↔ Co_inj0_d x v f := readₛ co_inj0_sat_l Z.1 ..
  obtain_dep ⟨F,fl,ff,choose⟩ := ja_uniform_l Z oe lev (fn.input_mem_of_pairMember s.move)
    (fn.input_mem_of_pairMember ht) ψ τ (fun _ => vl) (by
      intro x xk
      obtain_dep ⟨f,fh,inj⟩ := src x xk
      exact ⟨f,fh,(check x f).mpr ((co_inj0_iff_l k).mpr inj)⟩)
  have table : Dj_inj_list_d κ v H F := by
    intro x xk
    obtain_dep ⟨f,fh,xf⟩ := ff.2.1 x xk
    exact ⟨f,fh,xf,(check x f).mp (choose x f xf)⟩
  obtain_dep ⟨G,_,fg⟩ := fn.2.2 F fl
  let χ : Formula 1 4 := dj_inj_list_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  let σ (a b c d : M.Domain) : Env M 4 := ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))),fun _ => a⟩
  have read a b c d : Formula.satisfies (σ a b c d) χ ↔ Dj_inj_list_d a b c d :=
    dj_inj_list_sat_l Z.1 ..
  have out := s.delta (p := χ) (dj_inj_list_delta_l ..)
    (by simp -implicitDefEqProofs [χ]) (σ κ v H F) (σ δ v T G)
    (Fin.cases s.move (Fin.cases vv (Fin.cases ht (fun _ => fg))))
  exact ⟨F,G,ff,fg,table,(read δ v T G).mp (out.mp ((read κ v H F).mpr table))⟩

/-- 更低的所有坐标皆能从同一坐标投影；用的是同一个固定目标 v。 -/
theoremₛ Dj_frame_d.project_below_l (oe : M.IsOrdinal η) (lev : Ja_value_d R η X)
    (ok : M.IsOrdinal κ) (vv : Rd_entry_d v v j)
    (fix : ∀ i, M.mem i v → Rd_entry_d i i j)
    (number : ∀ x, M.mem x δ → ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f x v)
    {ξ ζ} (xd : M.mem ξ δ) (zx : M.mem ζ ξ) : ∃ p, Dj_proj_d κ j ξ ζ p := by
  obtain_dep ⟨F,G,ff,fg,src,dst⟩ := s.index_list_l Z ht oe lev vv number
  obtain_dep ⟨h,ht',xh,inj⟩ := dst ξ xd
  obtain_dep ⟨i,iv,zi⟩ := ((co_inj0_iff_l k).mp inj).1.2.2 ζ zx
  have ii := fix i iv
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_inverse_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ dj_inverse_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases i (Fin.cases H (fun _ => F)),fun _ => i⟩
  have sat x y : φ.denote ρ y x ↔ Dj_inverse_d i H F y x := readₛ dj_inverse_sat_l Z.1 ..
  have pick x (xk : M.mem x κ) : ∃ y, M.mem y κ ∧ φ.denote ρ y x := by
    obtain_dep ⟨f,_,xf,fi⟩ := src x xk
    by_cases hit : ∃ z, M.mem z x ∧ Rd_entry_d z i f
    · obtain_dep ⟨z,zx',zi'⟩ := hit
      refine ⟨z,ok.transitive x xk z zx',(sat x z).mpr ?_⟩
      intro e _ xe w _ wi
      obtain rfl := (fn0_function_l k ff).1.2 x f e xf xe
      exact ((co_inj0_iff_l k).mp fi).2 w z i wi zi'
    refine ⟨x,xk,(sat x x).mpr ?_⟩
    intro e _ xe w wx wi
    obtain rfl := (fn0_function_l k ff).1.2 x f e xf xe
    exact (hit ⟨w,wx,wi⟩).elim
  have fn := s.inject.1
  obtain_dep ⟨p,px,fp,sel⟩ := s.select φ ρ (Fin.cases (fn.input_mem_of_pairMember ii)
    (Fin.cases (fn.input_mem_of_pairMember ht) (fun _ => fn.input_mem_of_pairMember fg))) pick
  obtain_dep ⟨P,_,pp⟩ := fn.2.2 p px
  let ψ : Formula 1 5 := dj_inverse_all_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let τ (a b c d e : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e)))),fun _ => a⟩
  have read a b c d e : Formula.satisfies (τ a b c d e) ψ ↔ Dj_inverse_all_d a b c d e :=
    dj_inverse_all_sat_l Z.1 ..
  have test := s.delta (p := ψ) (dj_inverse_all_delta_l ..)
    (by simp -implicitDefEqProofs [ψ])
    (τ κ i H F p) (τ δ i T G P) (Fin.cases s.move (Fin.cases ii (Fin.cases ht (Fin.cases fg (fun _ => pp)))))
  have rule : Dj_inverse_all_d κ i H F p := fun x _ y _ xy => (sat x y).mp (sel x y xy)
  have out := (read δ i T G P).mp (test.mp ((read κ i H F p).mpr rule))
  obtain_dep ⟨y,yd,xy⟩ := (s.function_l Z pp fp).2.1 ξ xd
  exact ⟨p,fp,P,pp,(out ξ xd y yd xy h ht' xh ζ zx zi).symm ▸ xy⟩

end YesMetaZFC.SetTheory.InnerModel
