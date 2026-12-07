import YesMetaZFC.SetTheory.LargeCardinal.Game.RawCritical
import YesMetaZFC.SetTheory.LargeCardinal.Game.Basis
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyRoundSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.SavedView
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.LargeCardinal.Game.SavedNameSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.Archive

/-! # 共同有限状态中基底、历史界与原局的完整编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

private theorem tg_basis_limit_closed_l : (Formula.isLimitOrdinal (.newest : Term 1)).FreeClosed := by
  simp -implicitDefEqProofs

attribute [local simp] tg_basis_limit_closed_l

set_predicate existing Tg_basis_d / tg_basis_m (γ B C₀ w X R C p) in M
    using I, (Formula.isLimitOrdinal (.newest : Term 1)),
      tg_basis_limit_closed_l :=
  ⟪esp_entry(C₀, C, p) ∧ ∃ a V z t, rr_layer_sat_l(γ, X, R, a, z) ∧ rr_layer_sat_l(B, X, R, V, t) ∧
    rr_rank_sat_l(X, R, a, V) ∧ rr_truth_sat_l(X, R, constₛ(1,a)) ∧
    esp_entry(w, V, R) ∧ ∀ x y, esp_entry(x, y, t) → esp_entry(x, y, p)⟫

end

@[simp] theorem tg_basis_closed_l {d} (γ B C₀ w X R C p : Term d)
    (hγ : γ.freeSupport = []) (hB : B.freeSupport = []) (hC₀ : C₀.freeSupport = [])
    (hw : w.freeSupport = []) (hX : X.freeSupport = []) (hR : R.freeSupport = [])
    (hC : C.freeSupport = []) (hp : p.freeSupport = []) : (tg_basis_m γ B C₀ w X R C p).FreeClosed := by
  simp -implicitDefEqProofs [hγ, hB, hC₀, hw, hX, hR, hC, hp]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 同一原存档、事件与实数前缀视图的完整编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- X,R,w,U,q,γ,g,N,S,w',C,c,e,a,b,z,m,h。
variable (I : kpair_convention_l.Interpretation M) in
set_predicate existing Tg_saved_view_d / tg_saved_view0_m (X R w U q γ g N S w' C c e a b z m h) bound in M using I
    satisfies tg_saved_view0_sat_l :=
  ⟪∃ v : 54, tg_saved_code_sat_l(X,R,w,U,q,v) ∧
    it_lower_sat_l(γ,X,R,v[15]) ∧
    ∃ n t κ u, esp_pair(m,n,z) ∧ esp_pair(v[41] ,t,g) ∧ esp_pair(v[15] ,κ,g) ∧ esp_pair(v[11] ,u,g) ∧
    tg_trace_sat_l(N,S,w',C,c,e,a,n,h,t,κ,u) ∧
    (∃ s, esp_pair(v[40] ,s,g) ∧ tg_play_sat_l(N,S,C,c,b,h,s))⟫

theorem tg_saved_view0_closed_l : tg_saved_view0_m.FreeClosed := tg_saved_view0_m_freeClosed

noncomputable def tg_saved_view_m {d} (r : Fin 18 → Term d) : Formula 1 d := tg_saved_view0_m.bind r

@[simp] theorem tg_saved_view_closed_l {d} (r : Fin 18 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_saved_view_m r).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ hr _).mpr tg_saved_view0_closed_l

theorem tg_saved_view_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (r : Fin 18 → Term d) : Formula.satisfies ρ (tg_saved_view_m r) ↔
      Tg_saved_view_d I ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ) ((r 4).eval ρ)
        ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ) ((r 10).eval ρ)
        ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ) ((r 15).eval ρ)
        ((r 16).eval ρ) ((r 17).eval ρ) := by
  rw [tg_saved_view_m,Formula.satisfies_bind,tg_saved_view0_sat_l I hE]
  rfl

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 全部原档案行、根名字与当前视图的一阶编码

十三项行码保留原模型和原存档；跨模型关系均经实际图解释。
坐标块量词同时覆盖模型内部的全部行，不能用外部标准有限枚举代替。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def Tg_archive_row_d.from_values_d {α : Type u} (v : Fin 13 → α) : Tg_archive_row_d α :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12⟩

@[simp] theorem Tg_archive_row_d.values_from_l {α : Type u} (v : Fin 13 → α) :
    (Tg_archive_row_d.from_values_d v).values_d = v :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))))))))))

theorem Tg_archive_row_d.from_values_l {α : Type u} (s : Tg_archive_row_d α) :
    Tg_archive_row_d.from_values_d s.values_d = s := by cases s; rfl

-- Ω,γ,Bγ,C₀,N,S,B,σ,w,C,c,e,a,b,z,h,m,r；v 是十三项原行。
section
variable (hKP : M.Models KP)

set_predicate Tg_archive_entry_native_d / tg_archive_entry_m (r:18) in M using hKP, hKP.1, (kp_pair_l hKP) satisfies tg_archive_entry_read_l :=
  ⟪∃ v : 13, rt_tuple_sat_l(v, r[17]) ∧
    smdl_sat_l(v[1] , v[2] , v[3]) ∧ tg_saved_sat_l(v[4] , v[2] , v[3] , v[5] , v[6] , v[7] , v[8] , v[9]) ∧
    (∃ z, rr_layer_sat_l(r[0] , v[2] , v[3] , v[4] , z)) ∧
    Tg_basis_d(r[1] , r[2] , r[3] , v[4] , v[2] , v[3] , v[6] , v[10]) ∧
    ∃ l φ V Γ g, ic_agree_sat_l(v[2] , v[3] , v[11] , v[12] , r[4] , r[5] , r[6] , r[7] , v[7] , l, φ, v[8] , V, Γ, g) ∧
      tg_saved_view_sat_l(rowₛ[v[2] ,v[3] ,v[4] ,v[8] ,v[9] ,r[1] ,g,r[4] ,r[5] ,r[8] ,r[9] ,r[10] ,r[11] ,r[12] ,r[13] ,r[14] ,r[16] ,r[15]])⟫

end

@[simp] theorem tg_archive_entry_closed_l {d} (r : Fin 18 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_archive_entry_m r).FreeClosed := by
  simp -implicitDefEqProofs [hr]

theorem tg_archive_entry_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (r : Fin 18 → Term d) :
    Formula.satisfies ρ (tg_archive_entry_m r) ↔
      Tg_archive_entry_d (kp_pair_l hKP) ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ)
        ((r 4).eval ρ) ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ)
        ((r 10).eval ρ) ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ)
        ((r 15).eval ρ) ((r 16).eval ρ) ((r 17).eval ρ) := by
  rw [tg_archive_entry_read_l hKP]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨Tg_archive_row_d.from_values_d v,?_,h.2⟩
    exact Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w ((r 17).eval ρ)) (Tg_archive_row_d.values_from_l v)) h.1
  · rintro ⟨s,h⟩
    exact ⟨s.values_d,h⟩

-- H,o,n,Q,G,L,复制历史；一次量化十三项原行及外部轮号、行码。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_archive_links_native_d / tg_archive_links_m (r:7) in M using I satisfies tg_archive_links_read_l :=
  ⟪∀ v : 15, esp_pair(v[13] , v[14] , r[0]) → rt_tuple_sat_l(selectₛ(v, fun (i : Fin 13) => i.castAdd 2) , v[14]) →
    v[0] ∈ r[2] ∧ esp_entry(v[0] , v[1] , r[3]) ∧ It_map_d(r[4] , r[1] , v[0] , v[10]) ∧ esp_entry(v[0] , v[7] , r[5]) ∧
    ∃ z Z α, Ic_at_d(r[6] , v[0] , v[2] , v[11] , v[12] , z, Z, α)⟫

end

@[simp] theorem tg_archive_links_closed_l {d} (r : Fin 7 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_archive_links_m r).FreeClosed := by
  simp -implicitDefEqProofs [hr]

theorem tg_archive_links_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (r : Fin 7 → Term d) : Formula.satisfies ρ (tg_archive_links_m r) ↔
      Tg_archive_links_d I ⟨(r 1).eval ρ,(r 2).eval ρ,(r 3).eval ρ,(r 4).eval ρ,(r 5).eval ρ,(r 6).eval ρ⟩ ((r 0).eval ρ) := by
  rw [tg_archive_links_read_l I hE]
  constructor
  · intro h m t s entry code
    let v : Fin 15 → M.Domain := Fin.addCases (m := 13) (n := 2) s.values_d (Fin.cases m (fun _ => t))
    have result := h v
    exact result entry code
  · intro h v entry code
    have code' : Rt_tuple_d (Tg_archive_row_d.from_values_d (fun i => v (i.castAdd 2))).values_d (v 14) := by
      rw [Tg_archive_row_d.values_from_l]
      exact code
    exact h (v 13) (v 14) (Tg_archive_row_d.from_values_d (fun i => v (i.castAdd 2))) entry code'

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_archive_names_native_d / tg_archive_names_m (S H) in M using I satisfies tg_archive_names_read_l :=
  ⟪∀ x2 : 15, esp_pair(x2[13] , x2[14] , H) → rt_tuple_sat_l(selectₛ(x2, fun (i : Fin 13) => i.castAdd 2) , x2[14]) →
    Tg_saved_name_d(S, x2[2] , x2[3] , x2[4] , x2[8] , x2[9] , x2[10])⟫

end

@[simp] theorem tg_archive_names_closed_l {d} (S H : Term d)
    (hS : S.freeSupport = []) (hH : H.freeSupport = []) : (tg_archive_names_m S H).FreeClosed :=
  tg_archive_names_m_freeClosed S H hS hH

theorem tg_archive_names_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (S H : Term d) : Formula.satisfies ρ (tg_archive_names_m S H) ↔
      Tg_archive_names_d I (S.eval ρ) (H.eval ρ) := by
  simp (disch := assumption) only [tg_archive_names_read_l (I := I), Tg_archive_names_native_d]
  constructor
  · intro h m t s entry code
    let v : Fin 15 → M.Domain := Fin.addCases (m := 13) (n := 2) s.values_d (Fin.cases m (fun _ => t))
    have result := h v
    exact result entry code
  · intro h v entry code
    have code' : Rt_tuple_d (Tg_archive_row_d.from_values_d (fun i => v (i.castAdd 2))).values_d (v 14) := by
      rw [Tg_archive_row_d.values_from_l]
      exact code
    exact h (v 13) (v 14) (Tg_archive_row_d.from_values_d (fun i => v (i.castAdd 2))) entry code'

end YesMetaZFC.SetTheory.LargeCardinal
