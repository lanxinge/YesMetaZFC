import YesMetaZFC.SetTheory.LargeCardinal.Game.RawSavedBase
import YesMetaZFC.SetTheory.LargeCardinal.Game.RoundNativeScope
import YesMetaZFC.SetTheory.LargeCardinal.Game.RootSquare
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 原根切片及保存时下界的完整对象语言

相对根关系、完整前驱方程和实际根图全部编码。保存下界量化所有实际
五十四项读取码；共尾证书只记录严格切片需要的不可数共尾度。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Tg_root_square_native_d / tg_root_square_m (D p q g) in M satisfies tg_root_square_read_l :=
  ⟪∀ a ∈ D, ∀ x, esp_entry(a, x, p) → ∀ y,
    (esp_entry(x, y, g) ↔ esp_entry(a, y, q))⟫

theorem tg_root_square_sat_l (hE : Extensional M) {d} (ρ : Env M d) (D p q g : Term d) :
    Formula.satisfies ρ (tg_root_square_m D p q g) ↔
      Tg_root_square_d (D.eval ρ) (p.eval ρ) (q.eval ρ) (g.eval ρ) := by
  simp (disch := assumption) only [tg_root_square_read_l, Tg_root_square_native_d, Tg_root_square_d]

-- X₀,R₀,γ₀,D₀,C₀,X,R,C,q,γ,V,t。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_root_slice_native_d / tg_root_slice_m (p:12) in M using I,
    (Formula.isLimitOrdinal (.newest : Term 1)),
    (show (Formula.isLimitOrdinal (.newest : Term 1)).FreeClosed from by simp -implicitDefEqProofs)
    satisfies tg_root_slice_read_l :=
  ⟪(esp_entry(p[4] , p[7] , p[8]) ∧ rr_rank_sat_l(p[5] , p[6] , p[9] , p[10])) ∧
    rr_truth_sat_l(p[5] , p[6] , rowₛ[p[9]]) ∧
    Formula.satisfies_isInjectionFromTo_iff(p[11] , p[3] , p[5]) ∧
    (∀ y, esp_entry(y, p[10] , p[6]) ↔ ∃ x ∈ p[3] , esp_entry(x, y, p[11])) ∧
    (∀ x y, esp_entry(x, y, p[11]) → ∀ z, esp_entry(z, y, p[6]) ↔
      ∃ a, esp_entry(a, x, p[1]) ∧ esp_entry(a, z, p[11])) ∧
    er_rep_sat_l(p[0] , p[1] , p[5] , p[6] , p[11] , p[2] , p[9]) ∧
    (∀ x y, esp_entry(x, y, p[11]) → esp_entry(x, y, p[8]))⟫

end

@[simp] theorem tg_root_slice_closed_l {d} (p : Fin 12 → Term d)
    (hp : ∀ i, (p i).freeSupport = []) : (tg_root_slice_m p).FreeClosed := by
  simp -implicitDefEqProofs [hp]

theorem tg_root_slice_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (p : Fin 12 → Term d) :
    Formula.satisfies ρ (tg_root_slice_m p) ↔
      Tg_root_slice_d I ((p 0).eval ρ) ((p 1).eval ρ) ((p 2).eval ρ) ((p 3).eval ρ)
        ((p 4).eval ρ) ((p 5).eval ρ) ((p 6).eval ρ) ((p 7).eval ρ) ((p 8).eval ρ)
        ((p 9).eval ρ) ((p 10).eval ρ) ((p 11).eval ρ) := by
  rw [tg_root_slice_read_l I hE]
  unfold Tg_root_slice_native_d
  have row (a : M.Domain) : Surface.sp_cons a (Fin.elim0 : Fin 0 → M.Domain) = fun _ => a :=
    funext (Fin.cases rfl (fun i => i.elim0))
  simp only [row]
  exact ⟨fun ⟨⟨a,b⟩,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨⟨h.context,h.rank⟩,h.limit,h.injection,h.image,h.predecessors,h.endpoint,h.root⟩⟩

private set_predicate Tg_raw_saved_bound_d / tg_raw_saved_bound_m (X R w U q γ) in M :=
  ⟪∀ v : 54, tg_saved_code_sat_l(X, R, w, U, q, v) →
    ∀ x, esp_entry(x, γ, R) → esp_entry(x, v[15] , R)⟫

-- X₀,R₀,γ₀,D₀,C₀,X,R,w,C,U,q,p。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_raw_saved_base_native_d / tg_raw_saved_base_m (p:12) in M using I satisfies tg_raw_saved_base_read_l :=
  ⟪∃ x1 : 3, tg_root_slice_sat_l(rowₛ[p[0] , p[1] , p[2] , p[3] , p[4] , p[5] , p[6] , p[8] , p[11] , x1[0] , x1[1] , x1[2]]) ∧
    rd_entry0_sat_l(p[7] , x1[1] , p[6]) ∧ tg_raw_saved_bound_sat_l(p[5] , p[6] , p[7] , p[9] , p[10] , x1[0])⟫

end

@[simp] theorem tg_raw_saved_base_closed_l {d} (p : Fin 12 → Term d)
    (hp : ∀ i, (p i).freeSupport = []) : (tg_raw_saved_base_m p).FreeClosed := by
  simp -implicitDefEqProofs [tg_raw_saved_base_m,Definitional.Formula.FreeClosed,hp]

theorem tg_raw_saved_base_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (p : Fin 12 → Term d) :
    Formula.satisfies ρ (tg_raw_saved_base_m p) ↔
      Tg_raw_saved_base_d I ((p 0).eval ρ) ((p 1).eval ρ) ((p 2).eval ρ) ((p 3).eval ρ)
        ((p 4).eval ρ) ((p 5).eval ρ) ((p 6).eval ρ) ((p 7).eval ρ) ((p 8).eval ρ)
        ((p 9).eval ρ) ((p 10).eval ρ) ((p 11).eval ρ) := by
  simp (disch := assumption) only [tg_raw_saved_base_read_l (I := I), Tg_raw_saved_base_native_d]
  constructor
  · rintro ⟨v,slice,omega,bound⟩
    exact_pack ⟨v 0,v 1,v 2,slice,omega,bound⟩
  · rintro ⟨γ,V,t,slice,omega,bound⟩
    exact ⟨(fun i => [γ,V,t].get i),slice,omega,bound⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_raw_cofinal_native_d / tg_raw_cofinal_m (w X R L) in M using I,
    (Formula.isCofinality kpair_convention_l (.bound (0 : Fin 2)) (.bound 1)),
    (show (Formula.isCofinality kpair_convention_l (.bound (0 : Fin 2)) (.bound 1)).FreeClosed from by
      simp -implicitDefEqProofs) satisfies tg_raw_cofinal_read_l :=
  ⟪∃ ν, esp_entry(w, ν, R) ∧ rr_truth_sat_l(X, R, rowₛ[ν, L])⟫

end

@[simp] theorem tg_raw_cofinal_closed_l {d} (w X R L : Term d)
    (hw : w.freeSupport = []) (hX : X.freeSupport = []) (hR : R.freeSupport = []) (hL : L.freeSupport = []) :
    (tg_raw_cofinal_m w X R L).FreeClosed := by
  simp -implicitDefEqProofs [hw, hX, hR, hL]

theorem tg_raw_cofinal_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (w X R L : Term d) :
    Formula.satisfies ρ (tg_raw_cofinal_m w X R L) ↔
      Tg_raw_cofinal_d I (w.eval ρ) (X.eval ρ) (R.eval ρ) (L.eval ρ) := by
  simp only [tg_raw_cofinal_read_l I hE, Tg_raw_cofinal_native_d, Tg_raw_cofinal_d]
  refine exists_congr (fun ν => and_congr_right (fun _ => ?_))
  apply iff_of_eq; congr 1
  exact funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))

end YesMetaZFC.SetTheory.LargeCardinal
