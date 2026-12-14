import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTraceObstruction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerSuccessor

/-! # 相对层的局部关系图

只检验给定的一族小方块。关系图本身在宏后继中，各个方块上的
完整解释在前驱中；局部解释不要求由同一个前驱内的函数选出。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H Y Ω R S D : M.Domain}

variable (ext : Extensional M) in
set_predicate Dj_patch_d / dj_patch_m (H Y Ω R) in M using ext :=
  ⟪R ∈ Y ∧ ∀ W ∈ Ω, ∃ T ∈ H, ∀ x ∈ W, ∀ y ∈ W,
    (rd_entry0_sat_l(x,y,T) ↔ rd_entry0_sat_l(x,y,R))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "Good" => Rj_rel_d H (Dj_patch_d H Y Ω)
variable (h : Dj_host_d κ H) (t : Dj_host_d H Y) (sub : M.MemberSubset Ω H)
  {P : M.Domain → M.Domain → Prop}
include Z h

theoremₛ Dj_host_d.make_on_l (dh : M.mem D H) {n} (φ : Delta0BinarySchema n)
    (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) H) (read : ∀ x y, φ.denote ρ x y ↔ P x y) :
    ∃ R, M.mem R H ∧ Dj_on_d D R P := by
  obtain_dep ⟨R,rh,table⟩ := h.relation_l Z dh φ ρ par
  exact ⟨R,rh,fun x xd y yd => (table.entry_l k).trans
    ((and_iff_right xd).trans ((and_iff_right yd).trans (read x y)))⟩

include sub

theoremₛ dj_patch_on_l
    (big : ∃ R, M.mem R Y ∧ Dj_on_d H R P)
    (small : ∀ W, M.mem W Ω → ∃ T, M.mem T H ∧ Dj_on_d W T P) :
    Good P := by
  obtain_dep ⟨R,ry,read⟩ := big
  refine ⟨R,⟨ry,?_⟩,read⟩
  intro W wΩ
  obtain_dep ⟨T,th,check⟩ := small W wΩ
  have wh := h.trans_l Z W (sub W wΩ)
  exact ⟨T,th,fun x xw y yw => (check x xw y yw).trans (read x (wh _ xw) y (wh _ yw)).symm⟩

include t

theoremₛ dj_patch_bounded_l {d} (dh : M.mem d H)
    {φ : Formula 1 3} (b : φ.IsDelta0) (c : φ.FreeClosed)
    (Q : M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ Q (ρ.bound 2) (ρ.bound 1) (ρ.bound 0)) :
    Good (Q d) := by
  let ψ : Delta0BinarySchema 1 := { code := closedₛ[c] φ, delta0 := deltaₛ b }
  let ρ : Env M 1 := ⟨fun _ => d,fun _ => d⟩
  have same (x y : M.Domain) : ψ.denote ρ x y ↔ Q d x y := by
    simp only [ψ,schema_eval]
    exact read _
  exact dj_patch_on_l Z h sub (t.make_on_l Z t.1 ψ ρ (fun _ => t.trans_l Z H t.1 _ dh) same)
    (fun W wΩ => h.make_on_l Z (sub W wΩ) ψ ρ (fun _ => dh) same)

theoremₛ dj_patch_join_l (r : Dj_patch_d H Y Ω R) (s : Dj_patch_d H Y Ω S)
    (pay : ∀ W, M.mem W Ω → ∃ T, M.mem T H ∧ Dj_on_d W T (Dj_middle_d H R S)) :
    Good (Dj_middle_d H R S) := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_middle_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ dj_middle_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases H (Fin.cases R (fun _ => S)), fun _ => H⟩
  apply dj_patch_on_l Z h sub _ pay
  apply t.make_on_l Z t.1 φ ρ (Fin.cases t.1 (Fin.cases r.1 (fun _ => s.1)))
  intro x y
  exact readₛ dj_middle_sat_l Z.1 ..

theoremₛ dj_patch_inter_l (r : Dj_patch_d H Y Ω R) (s : Dj_patch_d H Y Ω S) :
    Good (fun x y => Rd_entry_d x y R ∧ Rd_entry_d x y S) := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (rd_entry0_m (.bound 1) .newest (.bound 2))
      (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..) }
  let ρ (A B : M.Domain) : Env M 2 := ⟨Fin.cases A (fun _ => B),fun _ => A⟩
  have eq A B x y : φ.denote (ρ A B) x y ↔ Rd_entry_d x y A ∧ Rd_entry_d x y B := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  refine dj_patch_on_l Z h sub (t.make_on_l Z t.1 φ (ρ R S)
    (Fin.cases r.1 (fun _ => s.1)) (eq R S)) ?_
  intro W wΩ
  obtain_dep ⟨A,ah,ra⟩ := r.2 W wΩ
  obtain_dep ⟨B,bh,rb⟩ := s.2 W wΩ
  obtain_dep ⟨T,th,read⟩ := h.make_on_l Z (sub W wΩ) φ (ρ A B)
    (Fin.cases ah (fun _ => bh)) (eq A B)
  exact ⟨T,th,fun x xw y yw => (read x xw y yw).trans (and_congr (ra x xw y yw) (rb x xw y yw))⟩

theoremₛ dj_patch_neg_l (r : Dj_patch_d H Y Ω R) :
    Good (fun x y => ¬ Rd_entry_d x y R) := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .neg (rd_entry0_m (.bound 1) .newest (.bound 2))
    delta0 := deltaₛ .neg (rd_entry0_delta_l ..) }
  let ρ (A : M.Domain) : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have eq A x y : φ.denote (ρ A) x y ↔ ¬ Rd_entry_d x y A := by
    simp only [φ,schema_eval,Formula.satisfies_neg_iff,rd_entry0_sat_l Z.1]
    rfl
  refine dj_patch_on_l Z h sub (t.make_on_l Z t.1 φ (ρ R) (fun _ => r.1) (eq R)) ?_
  intro W wΩ
  obtain_dep ⟨A,ah,ra⟩ := r.2 W wΩ
  obtain_dep ⟨T,th,read⟩ := h.make_on_l Z (sub W wΩ) φ (ρ A) (fun _ => ah) (eq A)
  exact ⟨T,th,fun x xw y yw => (read x xw y yw).trans (not_congr (ra x xw y yw))⟩

theoremₛ dj_patch_flip_l (r : Dj_patch_d H Y Ω R) :
    Good (fun x y => Rd_entry_d y x R) := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ (A : M.Domain) : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have eq A x y : φ.denote (ρ A) x y ↔ Rd_entry_d y x A := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  refine dj_patch_on_l Z h sub (t.make_on_l Z t.1 φ (ρ R) (fun _ => r.1) (eq R)) ?_
  intro W wΩ
  obtain_dep ⟨A,ah,ra⟩ := r.2 W wΩ
  obtain_dep ⟨T,th,read⟩ := h.make_on_l Z (sub W wΩ) φ (ρ A) (fun _ => ah) (eq A)
  exact ⟨T,th,fun x xw y yw => (read x xw y yw).trans (ra y yw x xw)⟩

theoremₛ dj_patch_algebra_l (ne : ∃ i, M.mem i κ)
    (pay : ∀ R S, Dj_patch_d H Y Ω R → Dj_patch_d H Y Ω S →
      ∀ W, M.mem W Ω → ∃ T, M.mem T H ∧ Dj_on_d W T (Dj_middle_d H R S)) :
    Rj_algebra_d κ H (Dj_patch_d H Y Ω) := by
  exact ⟨h.trans_l Z,fun x y z xh yh p => h.closed_l Z .opair x y x xh yh xh z
      (rd_opair_value_l Z.1 p),h.1,ne,
    fun _ dh _ b c P read => dj_patch_bounded_l Z h t sub dh b c P read,
    fun R S r s => dj_patch_join_l Z h t sub r s (pay R S r s),
    fun _ _ r s => dj_patch_inter_l Z h t sub r s,fun _ r => dj_patch_neg_l Z h t sub r,
    fun _ r => dj_patch_flip_l Z h t sub r⟩

end YesMetaZFC.SetTheory.InnerModel
