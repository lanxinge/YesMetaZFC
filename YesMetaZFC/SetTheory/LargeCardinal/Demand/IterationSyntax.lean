import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveUpdate
import YesMetaZFC.SetTheory.LargeCardinal.Demand.IterationState
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawIterationSyntax

section _merged_0_ArchiveCode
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
end _merged_0_ArchiveCode

section _merged_1_IterationSyntax
/-! # 六十六项 demanding 状态的可分离公式

十九项头部和四十七槽请求直接组成状态码；语义与原后继逐字段等价。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

attribute [local simp] td_static0_closed_l

set_predicate Td_state_native_d / td_state_m (g:10 v:19 a:47) in M
    using hZF, hZF.1, (ZF.modelsKP hZF), I, td_issued0_closed_l, td_static0_closed_l satisfies td_state_read_l :=
  ⟪(v[5] ∈ g[0] ∧ KP.succ0_sat_l(v[6] ,v[5]) ∧ it_tree_sat_l(g[0] ,g[1] ,v[6] ,v[7] ,v[8] ,v[9] ,v[10]) ∧
    smdl_sat_l(v[2] ,v[0] ,v[1]) ∧ esp_entry(v[5] ,v[2] ,v[8]) ∧ esp_entry(g[2] ,g[1] ,v[8]) ∧
    It_map_d(v[9] ,g[2] ,v[5] ,v[3])) ∧
    rr_truth_sat_l(v[0] ,v[1] ,a) ∧ rr_truth_sat_l(v[0] ,v[1] ,selectₛ(a, fun (i : Fin 19) => i.castAdd 28)) ∧
    rr_layer_sat_l(g[0] ,v[0] ,v[1] ,a[0] ,v[4]) ∧
    tg_root_slice_sat_l(rowₛ[g[3] ,g[4] ,g[5] ,g[6] ,g[7] ,v[0] ,v[1] ,v[14] ,v[3] ,v[15] ,v[16] ,v[17]]) ∧
    ((∀ x, esp_entry(x,v[15] ,v[1]) → esp_entry(x,a[24] ,v[1])) ∧
      esp_entry(a[0] ,v[16] ,v[1]) ∧ esp_entry(a[6] ,v[16] ,v[1]) ∧
      esp_entry(g[8] ,a[6] ,v[3]) ∧ esp_entry(g[9] ,a[7] ,v[3]) ∧
      v[12] ∈ g[0] ∧ Formula.satisfies_isSequenceOfLength_iff(v[11] ,v[12]) ∧
      esp_entry(v[12] ,a[19] ,v[4]) ∧ esp_entry(v[13] ,a[24] ,v[1]) ∧ esp_entry(v[13] ,a[5] ,v[1])) ∧
    td_archive_sat_l(rowₛ[g[0] ,g[1] ,g[3] ,g[8] ,g[9] ,v[11] ,v[0] ,v[1] ,v[13] ,a[4] ,a[1] ,a[2] ,v[4] ,a[20] ,g[6] ,v[3]]) ∧
    td_archive_links_sat_l(g[2] ,v[8] ,v[9] ,v[10] ,v[11]) ∧ pc_count_sat_l(g[0] ,v[0] ,v[1] ,a[5]) ∧
    td_code_raw_sat_l(v[0] ,v[1] ,a[7] ,a[5]) ∧ esp_function(v[18]) ∧
    (∀ i L, esp_entry(i,L,v[18]) ↔ ∃ p κ F, esp_entry(i,p,v[10]) ∧ It_payload_d(p,κ,L,F)) ∧
    td_clear_sat_l(v[11] ,v[5] ,v[7]) ∧
    tg_raw_critical_sat_l(rowₛ[g[3] ,g[4] ,g[5] ,g[6] ,g[7] ,g[2] ,v[8] ,v[9] ,v[10]]) ∧
    it_owned_sat_l(g[0] ,v[8] ,v[10])⟫

end

@[simp] theorem td_state_closed_l {d} (g : Fin 10 → Term d) (v : Fin 19 → Term d) (a : Fin 47 → Term d)
    (hg : ∀ i, (g i).freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) (ha : ∀ i, (a i).freeSupport = []) :
    (td_state_m g v a).FreeClosed := by
  simp -implicitDefEqProofs [hg, hv, ha]

theorem td_state_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d)
    (g : Fin 10 → Term d) (v : Fin 19 → Term d) (a : Fin 47 → Term d) :
    Formula.satisfies ρ (td_state_m g v a) ↔
      Td_state_d hZF (fun i => (g i).eval ρ) (fun i => (v i).eval ρ) (fun i => (a i).eval ρ) := by
  rw [td_state_read_l hZF]
  exact ⟨fun ⟨⟨a,b,c,d,e,f,g⟩,h,i,j,k,⟨l,m,n,o,p,q,r,s,t,u⟩,v,w,x,y,z,zz,zzz,crit,owned⟩ =>
    ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,zz,zzz,crit,owned⟩,
    fun h => ⟨⟨h.finite,h.successor,h.tree,h.model,h.node,h.root_node,h.origin⟩,
      h.issued,h.static,h.numbers,h.slice,⟨h.below,h.omega_low,h.letters_low,h.letters_root,h.tree_root,
        h.round,h.sequence,h.index,h.bound,h.height⟩,h.archive,h.links,h.power,h.coding,h.levels_function,h.levels,h.clear,h.critical,h.owned⟩⟩

noncomputable def Td_state_code_d (hZF : M.Models ZF) (g : Fin 10 → M.Domain) (s : M.Domain) : Prop :=
  ∃ v : Fin 66 → M.Domain, Rt_tuple_d v s ∧
    Td_state_d hZF g (fun i => v (i.castAdd 47)) (fun i => v (Fin.natAdd 19 i))

section
variable (hZF : M.Models ZF)

set_predicate Td_state_code_native_d / td_state_code_m (g:10 s) in M using hZF, hZF.1 satisfies td_state_code_read_l :=
  ⟪∃ x2 : 66, rt_tuple_sat_l(x2, s) ∧ td_state_sat_l(g, selectₛ(x2, fun (i : Fin 19) => i.castAdd 47) , selectₛ(x2, fun (i : Fin 47) => Fin.natAdd 19 i))⟫

end

@[simp] theorem td_state_code_closed_l {d} (g : Fin 10 → Term d) (s : Term d)
    (hg : ∀ i, (g i).freeSupport = []) (hs : s.freeSupport = []) : (td_state_code_m g s).FreeClosed := by
  simp -implicitDefEqProofs [td_state_code_m,Definitional.Formula.FreeClosed,hg]
  exact rt_tuple_closed_l _ _ (fun _ => rfl) (by simpa using hs)

theorem td_state_code_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d) (g : Fin 10 → Term d) (s : Term d) :
    Formula.satisfies ρ (td_state_code_m g s) ↔ Td_state_code_d hZF (fun i => (g i).eval ρ) (s.eval ρ) := by
  simp (disch := first | assumption | exact hZF.1) only [td_state_code_read_l, Td_state_code_native_d, Td_state_code_d]

theorem Td_state_d.pack_l (hZF : M.Models ZF) {g : Fin 10 → M.Domain}
    {v : Fin 19 → M.Domain} {a : Fin 47 → M.Domain} (h : Td_state_d hZF g v a) :
    ∃ s, Rt_tuple_d (Fin.addCases (m := 19) (n := 47) (motive := fun _ => M.Domain) v a) s ∧
      Td_state_code_d hZF g s := by
  obtain_dep ⟨s,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP hZF)
    (Fin.addCases (m := 19) (n := 47) (motive := fun _ => M.Domain) v a)
  exact ⟨s,tuple,_,tuple,by simpa only [Fin.addCases_left,Fin.addCases_right] using h⟩

theorem Td_state_code_d.read_l (hZF : M.Models ZF) {g : Fin 10 → M.Domain}
    {s : M.Domain} (h : Td_state_code_d hZF g s) {v : Fin 66 → M.Domain} (tuple : Rt_tuple_d v s) :
    Td_state_d hZF g (fun i => v (i.castAdd 47)) (fun i => v (Fin.natAdd 19 i)) := by
  obtain_dep ⟨w,pack,state⟩ := h
  exact rt_tuple_inj_l pack tuple ▸ state

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_IterationSyntax
