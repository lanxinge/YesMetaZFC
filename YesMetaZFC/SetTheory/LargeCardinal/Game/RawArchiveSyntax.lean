import YesMetaZFC.SetTheory.LargeCardinal.Game.RawArchive
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawRootSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.SavedNameSyntax

/-! # 十一项原档案及所选共同列的一阶编码

固定有限坐标只描述行的形状，行、原记录和共同图仍由对象量词完整遍历。
源根切片、不可数共尾度和同图根方块逐项保留，不引入工作复制坐标。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def Tg_raw_archive_row_d.from_values_d {α : Type u} (v : Fin 11 → α) : Tg_raw_archive_row_d α :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10⟩

@[simp] theorem Tg_raw_archive_row_d.values_from_l {α : Type u} (v : Fin 11 → α) :
    (Tg_raw_archive_row_d.from_values_d v).values_d = v :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i))))))))))))

theorem Tg_raw_archive_row_d.from_values_l {α : Type u} (s : Tg_raw_archive_row_d α) :
    Tg_raw_archive_row_d.from_values_d s.values_d = s := by cases s; rfl

-- X,R,w,U,q,g,N,S,w',C,c,e,a,b,z,m,h；v 是原五十四项码。
variable (I : kpair_convention_l.Interpretation M) in
set_predicate existing Tg_raw_saved_view_d / tg_raw_saved_view0_m (X R w U q g N S w' C c e a b z m h) bound in M using I
    satisfies tg_raw_saved_view0_sat_l :=
  ⟪∃ v : 54, tg_saved_code_sat_l(X,R,w,U,q,v) ∧
    ∃ n t κ u, esp_pair(m,n,z) ∧ esp_pair(v[41] ,t,g) ∧ esp_pair(v[15] ,κ,g) ∧ esp_pair(v[11] ,u,g) ∧
    tg_trace_sat_l(N,S,w',C,c,e,a,n,h,t,κ,u) ∧
    (∃ s, esp_pair(v[40] ,s,g) ∧ tg_play_sat_l(N,S,C,c,b,h,s))⟫

theorem tg_raw_saved_view0_closed_l : tg_raw_saved_view0_m.FreeClosed := tg_raw_saved_view0_m_freeClosed

noncomputable def tg_raw_saved_view_m {d} (r : Fin 17 → Term d) : Formula 1 d := tg_raw_saved_view0_m.bind r

@[simp] theorem tg_raw_saved_view_closed_l {d} (r : Fin 17 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_raw_saved_view_m r).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ hr _).mpr tg_raw_saved_view0_closed_l

theorem tg_raw_saved_view_sat_l (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (r : Fin 17 → Term d) : Formula.satisfies ρ (tg_raw_saved_view_m r) ↔
      Tg_raw_saved_view_d I ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ) ((r 4).eval ρ)
        ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ) ((r 10).eval ρ)
        ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ) ((r 15).eval ρ) ((r 16).eval ρ) := by
  rw [tg_raw_saved_view_m,Formula.satisfies_bind,tg_raw_saved_view0_sat_l I]
  rfl

-- Ω,S₀,X₀,R₀,γ₀,D₀,C₀,p,N,S,χ,w,C,c,e,a,b,z,h,m,r；v 是十一项原行。
section
variable (hKP : M.Models KP)

set_predicate Tg_raw_archive_entry_native_d / tg_raw_archive_entry_m (r:21) in M using hKP, hKP.1, (kp_pair_l hKP) satisfies tg_raw_archive_entry_read_l :=
  ⟪∃ v : 11, rt_tuple_sat_l(v, r[20]) ∧
    smdl_sat_l(v[1] , v[2] , v[3]) ∧ tg_saved_sat_l(v[4] , v[2] , v[3] , v[5] , v[6] , v[7] , v[8] , v[9]) ∧
    (∃ z, rr_layer_sat_l(r[0] , v[2] , v[3] , v[4] , z)) ∧ Tg_saved_name_d(r[1] , v[2] , v[3] , v[4] , v[8] , v[9] , v[10]) ∧
    tg_raw_saved_base_sat_l(rowₛ[r[2] ,r[3] ,r[4] ,r[5] ,r[6] ,v[2] ,v[3] ,v[4] ,v[6] ,v[8] ,v[9] ,v[10]]) ∧
    tg_raw_cofinal_sat_l(v[4] , v[2] , v[3] , v[7]) ∧
    ∃ l V Γ g, ic_common_sat_l(v[2] , v[3] , r[8] , r[9] , v[7] , l, v[8] , V, Γ, g) ∧
      (esp_entry(l, r[10] , r[9]) ∨ esp_eq(l, r[10])) ∧ tg_root_square_sat_l(r[5] , v[10] , r[7] , g) ∧
      tg_raw_saved_view_sat_l(rowₛ[v[2] ,v[3] ,v[4] ,v[8] ,v[9] ,g,r[8] ,r[9] ,r[11] ,r[12] ,r[13] ,r[14] ,r[15] ,r[16] ,r[17] ,r[19] ,r[18]])⟫

end

@[simp] theorem tg_raw_archive_entry_closed_l {d} (r : Fin 21 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_raw_archive_entry_m r).FreeClosed := by
  simp -implicitDefEqProofs [hr]

theorem tg_raw_archive_entry_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (r : Fin 21 → Term d) :
    Formula.satisfies ρ (tg_raw_archive_entry_m r) ↔
      Tg_raw_archive_entry_d (kp_pair_l hKP) ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ)
        ((r 4).eval ρ) ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ)
        ((r 10).eval ρ) ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ)
        ((r 15).eval ρ) ((r 16).eval ρ) ((r 17).eval ρ) ((r 18).eval ρ) ((r 19).eval ρ) ((r 20).eval ρ) := by
  rw [tg_raw_archive_entry_read_l hKP]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨Tg_raw_archive_row_d.from_values_d v,?_,h.2⟩
    exact Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w ((r 20).eval ρ)) (Tg_raw_archive_row_d.values_from_l v)) h.1
  · rintro ⟨s,h⟩
    exact ⟨s.values_d,h⟩

-- D,o,n,Q,G,Λ；一次量化十一项行、外部轮号及行码。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_raw_archive_links_native_d / tg_raw_archive_links_m (r:6) in M using I satisfies tg_raw_archive_links_read_l :=
  ⟪∀ v : 13, esp_pair(v[11] , v[12] , r[0]) → rt_tuple_sat_l(selectₛ(v, fun (i : Fin 11) => i.castAdd 2) , v[12]) →
    v[0] ∈ r[2] ∧ esp_entry(v[0] , v[1] , r[3]) ∧ It_map_d(r[4] , r[1] , v[0] , v[10]) ∧ esp_entry(v[0] , v[7] , r[5])⟫

end

@[simp] theorem tg_raw_archive_links_closed_l {d} (r : Fin 6 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_raw_archive_links_m r).FreeClosed := by
  simp -implicitDefEqProofs [hr]

theorem tg_raw_archive_links_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (r : Fin 6 → Term d) : Formula.satisfies ρ (tg_raw_archive_links_m r) ↔
      Tg_raw_archive_links_d I ⟨(r 1).eval ρ,(r 2).eval ρ,(r 3).eval ρ,(r 4).eval ρ,(r 5).eval ρ⟩ ((r 0).eval ρ) := by
  rw [tg_raw_archive_links_read_l I hE]
  constructor
  · intro h m t s entry code
    let v : Fin 13 → M.Domain := Fin.addCases (m := 11) (n := 2) s.values_d (Fin.cases m (fun _ => t))
    exact h v entry code
  · intro h v entry code
    have code' : Rt_tuple_d (Tg_raw_archive_row_d.from_values_d (fun i => v (i.castAdd 2))).values_d (v 12) := by
      rw [Tg_raw_archive_row_d.values_from_l]
      exact code
    exact h (v 11) (v 12) (Tg_raw_archive_row_d.from_values_d (fun i => v (i.castAdd 2))) entry code'

-- Ω,S₀,X₀,R₀,γ₀,D₀,C₀,p,D,N,S,χ,w,C,c,e,a,b,z,h。
section
variable (hKP : M.Models KP)

set_predicate Tg_raw_archive_views_native_d / tg_raw_archive_views_m (r:20) in M using hKP, (kp_pair_l hKP) satisfies tg_raw_archive_views_read_l :=
  ⟪∀ x1 : 2, esp_pair(x1[0] , x1[1] , r[8]) →
    tg_raw_archive_entry_sat_l(rowₛ[r[0] , r[1] , r[2] , r[3] , r[4] , r[5] , r[6] , r[7] , r[9] , r[10] , r[11] , r[12] , r[13] , r[14] , r[15] , r[16] , r[17] , r[18] , r[19] , x1[0] , x1[1]])⟫

end

@[simp] theorem tg_raw_archive_views_closed_l {d} (r : Fin 20 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_raw_archive_views_m r).FreeClosed := by
  simp -implicitDefEqProofs [tg_raw_archive_views_m,Definitional.Formula.FreeClosed,hr]

theorem tg_raw_archive_views_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (r : Fin 20 → Term d) :
    Formula.satisfies ρ (tg_raw_archive_views_m r) ↔
      Tg_raw_archive_views_d (kp_pair_l hKP) ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ)
        ((r 4).eval ρ) ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ)
        ((r 10).eval ρ) ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ)
        ((r 15).eval ρ) ((r 16).eval ρ) ((r 17).eval ρ) ((r 18).eval ρ) ((r 19).eval ρ) := by
  simp (disch := assumption) only [tg_raw_archive_views_read_l, Tg_raw_archive_views_native_d]
  exact ⟨fun h m r => h (fun i => [m,r].get i),fun h v => h (v 0) (v 1)⟩

end YesMetaZFC.SetTheory.LargeCardinal
