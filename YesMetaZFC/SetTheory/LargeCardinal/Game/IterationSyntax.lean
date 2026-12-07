import YesMetaZFC.SetTheory.LargeCardinal.Game.RequestState
import YesMetaZFC.SetTheory.LargeCardinal.Game.ArchiveSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.IterationStep
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax

/-! # 原请求及整列档案不变量的一阶编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- Ω,γ,Bγ,C₀,H,N,S,B,σ,w,C,c,e,a,b,z,h。
section
variable (hKP : M.Models KP)

set_predicate Tg_archive_views_native_d / tg_archive_views_m (r:17) in M using hKP, (kp_pair_l hKP) satisfies tg_archive_views_read_l :=
  ⟪∀ x1 : 2, esp_pair(x1[0] , x1[1] , r[4]) →
    tg_archive_entry_sat_l(rowₛ[r[0] , r[1] , r[2] , r[3] , r[5] , r[6] , r[7] , r[8] , r[9] , r[10] , r[11] , r[12] , r[13] , r[14] , r[15] , r[16] , x1[0] , x1[1]])⟫

end

@[simp] theorem tg_archive_views_closed_l {d} (r : Fin 17 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) : (tg_archive_views_m r).FreeClosed := by
  simp -implicitDefEqProofs [tg_archive_views_m,Definitional.Formula.FreeClosed,hr]

theorem tg_archive_views_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (r : Fin 17 → Term d) :
    Formula.satisfies ρ (tg_archive_views_m r) ↔
      Tg_archive_views_d (kp_pair_l hKP) ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ)
        ((r 4).eval ρ) ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ)
        ((r 10).eval ρ) ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ)
        ((r 15).eval ρ) ((r 16).eval ρ) := by
  simp (disch := assumption) only [tg_archive_views_read_l, Tg_archive_views_native_d]
  exact ⟨fun h m r => h (fun i => [m,r].get i),fun h v => h (v 0) (v 1)⟩

-- Ω,γ,Bγ,C₀,S₀,X,R,w,η,C,A,σ,χ,z,k,D,r,o,n,Q,G,L,H。
section
variable (hKP : M.Models KP)

attribute [local simp] tg_issued0_closed_l

set_predicate Tg_request_state_native_d / tg_request_state_m (r:23 v:46) in M using hKP, hKP.1, (kp_pair_l hKP), tg_issued0_m, tg_issued0_closed_l satisfies tg_request_state_read_l :=
  ⟪tg_context_data_sat_l(r[7] , r[5] , r[6] , r[8] , r[9]) ∧
    rf_record_sat_l(r[5] , r[6] , r[9] , r[16]) ∧ rf_tuple_sat_l(r[5] , r[6] , v, r[16]) ∧
    esp_eq(v[0] , r[7]) ∧ Formula.satisfies_isOmega_iff(r[0]) ∧
    rr_layer_sat_l(r[0] , r[5] , r[6] , r[7] , r[13]) ∧ r[14] ∈ r[0] ∧ esp_pair(r[14] , v[19] , r[13]) ∧
    Formula.satisfies_isSequenceOfLength_iff(r[15] , r[14]) ∧
    tg_archive_links_sat_l(rowₛ[r[15] ,r[17] ,r[18] ,r[19] ,r[20] ,r[21] ,r[22]]) ∧
    tg_archive_names_sat_l(r[4] , r[15]) ∧
    (∃ p, It_map_d(r[20] , r[17] , r[18] , p) ∧ esp_pair(r[4] , v[7] , p)) ∧
    tg_archive_views_sat_l(rowₛ[r[0] ,r[1] ,r[2] ,r[3] ,r[15] ,r[5] ,r[6] ,r[10] ,r[11] ,
      r[7] ,r[9] ,v[4] ,v[1] ,v[2] ,v[3] ,r[13] ,v[20]]) ∧
    it_lower_sat_l(r[1] , r[5] , r[6] , v[24]) ∧ esp_pair(r[12] , v[24] , r[6])⟫

end

@[simp] theorem tg_request_state_closed_l {d} (r : Fin 23 → Term d) (v : Fin 46 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (tg_request_state_m r v).FreeClosed := by
  simp -implicitDefEqProofs [hr, hv]

theorem tg_request_state_sat_l (hKP : M.Models KP) {d} (ρ : Env M d)
    (r : Fin 23 → Term d) (v : Fin 46 → Term d) : Formula.satisfies ρ (tg_request_state_m r v) ↔
      Tg_request_state_d (kp_pair_l hKP) ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ)
        ((r 4).eval ρ) ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ)
        ((r 10).eval ρ) ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ)
        ((r 15).eval ρ) ((r 16).eval ρ)
        ⟨(r 17).eval ρ,(r 18).eval ρ,(r 19).eval ρ,(r 20).eval ρ,(r 21).eval ρ,(r 22).eval ρ⟩
        (fun i => (v i).eval ρ) := by
  rw [tg_request_state_read_l hKP]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩,
    fun h => ⟨h.context,h.record,h.values,h.omega,h.external_omega,h.numbers,h.finite,h.index,
      h.sequence,h.links,h.names,h.name,h.views,h.lower,h.below⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原树、复制历史、档案与原局的七十五项状态码

状态码直接解释现用有限状态的全部字段。二十九项对象列在前，四十六项原请求在后。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Tg_iteration_native_d / tg_iteration_m (ω c o C₀ S₀ γ Bγ A v:29 a:46) in M using hZF, hZF.1, (ZF.modelsKP hZF), I satisfies tg_iteration_read_l :=
  ⟪(v[7] ∈ ω ∧ KP.succ0_sat_l(v[6] , v[7]) ∧
    it_tree_sat_l(ω, c, v[6] , v[8] , v[9] , v[10] , v[11]) ∧
    ic_history_sat_l(ω, v[8] , v[9] , v[10] , v[11] , v[12] , v[6] , v[20] , v[21] , v[22] , v[23]) ∧
    esp_function(v[12]) ∧
    (∀ i L, rd_entry0_sat_l(i, L, v[12]) ↔ (∃ p κ F, rd_entry0_sat_l(i, p, v[11]) ∧ It_payload_d(p, κ, L, F))) ∧
    Ic_at_d(v[20] , v[7] , v[0] , v[18] , v[19] , v[24] , v[25] , v[26]) ∧
    rd_entry0_sat_l(v[7] , v[15] , v[9]) ∧ Smdl_d(v[15] , v[0] , v[1]) ∧
    rd_entry0_sat_l(o, c, v[9]) ∧ It_map_d(v[10] , o, v[7] , v[16]) ∧
    tg_basis_sat_l(γ, Bγ, C₀, v[2] , v[0] , v[1] , v[5] , v[16]) ∧
    ic_bound_sat_l(v[20] , v[9] , v[0] , v[1] , v[19] , v[7] , v[14])) ∧ tg_request_state_sat_l(rowₛ[ω, γ, Bγ, C₀, S₀, v[0] , v[1] , v[2] , v[4] , v[5] , v[18] , v[19] , v[14] , v[3] , v[27] , v[13] , v[17] , o, v[7] , v[9] , v[10] , v[12] , v[20]] , a) ∧ (esp_pair(A, a[6] , v[16]) ∧
    Tg_prefix_d(v[27] , A, v[0] , v[1] , v[5] , a[4] , a[3] , a[20] , v[3] , v[16] , v[28]) ∧
    It_critical_bound_d(γ, v[9] , v[11]))⟫

@[simp] theorem tg_iteration_closed_l {d} (ω c o C₀ S₀ γ Bγ A : Term d)
    (v : Fin 29 → Term d) (a : Fin 46 → Term d)
    (hw : ω.freeSupport = []) (hc : c.freeSupport = []) (ho : o.freeSupport = [])
    (hC : C₀.freeSupport = []) (hS : S₀.freeSupport = []) (hγ : γ.freeSupport = [])
    (hB : Bγ.freeSupport = []) (hA : A.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) (ha : ∀ i, (a i).freeSupport = []) :
    (tg_iteration_m ω c o C₀ S₀ γ Bγ A v a).FreeClosed := by
  simp -implicitDefEqProofs [tg_iteration_m,Definitional.Formula.FreeClosed,hw,hc,ho,hC,hS,hγ,hB,hA,hv,ha]

theorem tg_iteration_sat_l {d} (ρ : Env M d) (ω c o C₀ S₀ γ Bγ A : Term d)
    (v : Fin 29 → Term d) (a : Fin 46 → Term d) :
    Formula.satisfies ρ (tg_iteration_m ω c o C₀ S₀ γ Bγ A v a) ↔
      Tg_iteration_d hZF (ω.eval ρ) (c.eval ρ) (o.eval ρ) (C₀.eval ρ) (S₀.eval ρ) (γ.eval ρ) (Bγ.eval ρ) (A.eval ρ)
        (fun i => (v i).eval ρ) (fun i => (a i).eval ρ) := by
  simp only [tg_iteration_read_l hZF, Tg_iteration_native_d]
  exact ⟨fun ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩,n,o,p,q⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩,
    fun h => ⟨⟨h.finite,h.successor,h.tree,h.history,h.levels_function,h.levels,h.row,h.node,h.model,
      h.root_node,h.root_map,h.basis,h.bound⟩,h.request,h.alphabet,h.play,h.critical⟩⟩

set_predicate Tg_iteration_code_d / tg_iteration_code_m (ω c o C₀ S₀ γ Bγ A s) in M using hZF, hZF.1 :=
  ⟪∃ x9 : 75, rt_tuple_sat_l(x9, s) ∧ tg_iteration_sat_l(ω, c, o, C₀, S₀, γ, Bγ, A, selectₛ(x9, fun (i : Fin 29) => i.castAdd 46) , selectₛ(x9, fun (i : Fin 46) => Fin.natAdd 29 i))⟫

@[simp] theorem tg_iteration_code_closed_l {d} (ω c o C₀ S₀ γ Bγ A s : Term d)
    (hw : ω.freeSupport = []) (hc : c.freeSupport = []) (ho : o.freeSupport = [])
    (hC : C₀.freeSupport = []) (hS : S₀.freeSupport = []) (hγ : γ.freeSupport = [])
    (hB : Bγ.freeSupport = []) (hA : A.freeSupport = []) (hs : s.freeSupport = []) :
    (tg_iteration_code_m ω c o C₀ S₀ γ Bγ A s).FreeClosed := by
  simp -implicitDefEqProofs [tg_iteration_code_m,Definitional.Formula.FreeClosed,hw,hc,ho,hC,hS,hγ,hB,hA]
  exact rt_tuple_closed_l _ _ (fun _ => rfl) (by simpa using hs)

theorem Tg_iteration_d.pack_l {ω c o C₀ S₀ γ Bγ A : M.Domain} {v : Fin 29 → M.Domain} {a : Fin 46 → M.Domain}
    (h : Tg_iteration_d hZF ω c o C₀ S₀ γ Bγ A v a) : ∃ s,
      Rt_tuple_d (Fin.addCases (m := 29) (n := 46) (motive := fun _ => M.Domain) v a) s ∧
      Tg_iteration_code_d hZF ω c o C₀ S₀ γ Bγ A s := by
  let q : Fin 75 → M.Domain := Fin.addCases (motive := fun _ => M.Domain) v a
  obtain_dep ⟨s,code⟩ := rt_tuple_exists_l (ZF.modelsKP hZF) q
  exact ⟨s,code,q,code,by simpa only [q,Fin.addCases_left,Fin.addCases_right] using h⟩

end YesMetaZFC.SetTheory.LargeCardinal
