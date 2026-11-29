import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveUpdate

/-! # 档案函数及原树对应的对象语言

行码唯一性保证对象量词读取的仍是原工厂登记的同一行。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- Ω,c₀,X₀,Ar,Sr,N,R,χ,c,e,a,z,h,m,r,D₀,q。
section
variable (hKP : M.Models KP)

set_predicate Td_archive_entry_native_d / td_archive_entry_m (g:17) in M using hKP, hKP.1, (kp_pair_l hKP) satisfies td_archive_entry_read_l :=
  ⟪∃ v : 73, rt_tuple_sat_l(v, g[14]) ∧
    td_archive_source_sat_l(rowₛ[g[0] ,g[1] ,g[2] ,g[3] ,g[4] ,g[15]] , v) ∧
    ∃ l V Δ t, ic_common_sat_l(v[64] , v[65] , g[5] , g[6] , v[67] , l, v[68] , V, Δ, t) ∧
      (esp_pair(l, g[7] , g[6]) ∨ esp_eq(l, g[7])) ∧ tg_root_square_sat_l(g[15] , v[66] , g[16] , t) ∧
      td_archive_view_sat_l(selectₛ(v, fun (i : Fin 62) => i.castAdd 11) , t, g[5] , g[6] , g[8] , g[9] , g[10] , g[11] , g[12] , g[13])⟫

end

@[simp] theorem td_archive_entry_closed_l {d} (g : Fin 17 → Term d)
    (hg : ∀ i, (g i).freeSupport = []) : (td_archive_entry_m g).FreeClosed := by
  simp -implicitDefEqProofs [hg]

theorem td_archive_entry_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (g : Fin 17 → Term d) :
    Formula.satisfies ρ (td_archive_entry_m g) ↔
      Td_archive_entry_d (kp_pair_l hKP) ((g 0).eval ρ) ((g 1).eval ρ) ((g 2).eval ρ)
        ((g 3).eval ρ) ((g 4).eval ρ) ((g 5).eval ρ) ((g 6).eval ρ) ((g 7).eval ρ)
        ((g 8).eval ρ) ((g 9).eval ρ) ((g 10).eval ρ) ((g 11).eval ρ) ((g 12).eval ρ)
        ((g 13).eval ρ) ((g 14).eval ρ) ((g 15).eval ρ) ((g 16).eval ρ) := by
  rw [td_archive_entry_read_l hKP]
  constructor
  · rintro ⟨v,tuple,source,rest⟩
    exact ⟨Td_archive_row_d.from_values_d v,Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w ((g 14).eval ρ)) (Td_archive_row_d.values_from_l v)) tuple,source,rest⟩
  · rintro ⟨s,tuple,source,rest⟩
    refine ⟨s.values_d,tuple,?_,?_⟩
    · change Td_archive_source_d (kp_pair_l hKP) _ _ _ _ _ _ (Td_archive_row_d.from_values_d s.values_d)
      rw [Td_archive_row_d.from_values_l]
      exact source
    · rw [← Td_archive_row_d.from_values_l s] at rest
      exact rest

-- Ω,c₀,X₀,Ar,Sr,D,N,R,χ,c,e,a,z,h,D₀,q。
section
variable (hKP : M.Models KP)

set_predicate Td_archive_native_d / td_archive_m (g:16) in M using hKP, (kp_pair_l hKP) satisfies td_archive_read_l :=
  ⟪∀ x1 : 2, esp_pair(x1[0] , x1[1] , g[5]) →
    td_archive_entry_sat_l(rowₛ[g[0] , g[1] , g[2] , g[3] , g[4] , g[6] , g[7] , g[8] , g[9] , g[10] , g[11] , g[12] , g[13] , x1[0] , x1[1] , g[14] , g[15]])⟫

end

@[simp] theorem td_archive_closed_l {d} (g : Fin 16 → Term d)
    (hg : ∀ i, (g i).freeSupport = []) : (td_archive_m g).FreeClosed := by
  simp -implicitDefEqProofs [td_archive_m,Definitional.Formula.FreeClosed,hg]

theorem td_archive_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (g : Fin 16 → Term d) :
    Formula.satisfies ρ (td_archive_m g) ↔
      Td_archive_d (kp_pair_l hKP) ((g 0).eval ρ) ((g 1).eval ρ) ((g 2).eval ρ) ((g 3).eval ρ)
        ((g 4).eval ρ) ((g 5).eval ρ) ((g 6).eval ρ) ((g 7).eval ρ) ((g 8).eval ρ)
        ((g 9).eval ρ) ((g 10).eval ρ) ((g 11).eval ρ) ((g 12).eval ρ) ((g 13).eval ρ)
        ((g 14).eval ρ) ((g 15).eval ρ) := by
  simp (disch := assumption) only [td_archive_read_l, Td_archive_native_d]
  exact ⟨fun h m r => h (fun i => [m,r].get i),fun h v => h (v 0) (v 1)⟩

set_predicate Td_archive_links_native_d / td_archive_links_m (o Q G E D) in M satisfies td_archive_links_read_l :=
  ⟪∀ x5 : 75, rd_entry0_sat_l(x5[73] , x5[74] , D) → rt_tuple_sat_l(selectₛ(x5, fun (i : Fin 73) => i.castAdd 2) , x5[74]) → rd_entry0_sat_l(x5[62] , x5[63] , Q) ∧ It_map_d(G, o, x5[62] , x5[66]) ∧ (∃ p κ F, rd_entry0_sat_l(x5[62] , p, E) ∧
    It_payload_d(p, κ, x5[67] , F))⟫

@[simp] theorem td_archive_links_closed_l {d} (o Q G E D : Term d)
    (ho : o.freeSupport = []) (hq : Q.freeSupport = []) (hg : G.freeSupport = [])
    (he : E.freeSupport = []) (hd : D.freeSupport = []) :
    (td_archive_links_m o Q G E D).FreeClosed := by
  simp -implicitDefEqProofs [td_archive_links_m,Definitional.Formula.FreeClosed,ho,hq,hg,he,hd]

set_option maxRecDepth 2048 in
theorem td_archive_links_sat_l (hE : Extensional M) {d} (ρ : Env M d) (o Q G E D : Term d) :
    Formula.satisfies ρ (td_archive_links_m o Q G E D) ↔
      Td_archive_links_d (o.eval ρ) (Q.eval ρ) (G.eval ρ) (E.eval ρ) (D.eval ρ) := by
  simp (disch := assumption) only [td_archive_links_read_l, Td_archive_links_native_d]
  constructor
  · intro h m r s entry tuple
    let v : Fin 75 → M.Domain := Fin.addCases (m := 73) (n := 2) s.values_d (Fin.cases m (fun _ => r))
    have rowEq : (fun i : Fin 73 => v (i.castAdd 2)) = s.values_d := by
      funext i
      exact Fin.addCases_left ..
    exact h v entry (Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w r) rowEq) tuple)
  · intro h v entry tuple
    let s := Td_archive_row_d.from_values_d (fun i : Fin 73 => v (i.castAdd 2))
    have pack : Rt_tuple_d s.values_d (v 74) := 
      Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w (v 74)) (Td_archive_row_d.values_from_l _)) tuple
    exact h (v 73) (v 74) s entry pack

set_predicate Td_clear_native_d / td_clear_m (D n T) in M satisfies td_clear_read_l :=
  ⟪∀ x3 : 75, rd_entry0_sat_l(x3[73] , x3[74] , D) → rt_tuple_sat_l(selectₛ(x3, fun (i : Fin 73) => i.castAdd 2) , x3[74]) →
    ¬ rd_entry0_sat_l(x3[62] , n, T)⟫

@[simp] theorem td_clear_closed_l {d} (D n T : Term d)
    (hd : D.freeSupport = []) (hn : n.freeSupport = []) (ht : T.freeSupport = []) :
    (td_clear_m D n T).FreeClosed := by
  simp -implicitDefEqProofs [td_clear_m,Definitional.Formula.FreeClosed,hd,hn,ht]

set_option maxRecDepth 2048 in
theorem td_clear_sat_l (hE : Extensional M) {d} (ρ : Env M d) (D n T : Term d) :
    Formula.satisfies ρ (td_clear_m D n T) ↔ Td_clear_d (D.eval ρ) (n.eval ρ) (T.eval ρ) := by
  simp (disch := assumption) only [td_clear_read_l, Td_clear_native_d]
  constructor
  · intro h m r s entry tuple
    let v : Fin 75 → M.Domain := Fin.addCases (m := 73) (n := 2) s.values_d (fun i => [m,r].get i)
    have rowEq : (fun i : Fin 73 => v (i.castAdd 2)) = s.values_d := by
      funext i
      exact Fin.addCases_left ..
    exact h v entry (Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w r) rowEq) tuple)
  · intro h v entry tuple
    let s := Td_archive_row_d.from_values_d (fun i : Fin 73 => v (i.castAdd 2))
    have pack : Rt_tuple_d s.values_d (v 74) := 
      Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w (v 74)) (Td_archive_row_d.values_from_l _)) tuple
    exact h (v 73) (v 74) s entry pack

end YesMetaZFC.SetTheory.LargeCardinal
