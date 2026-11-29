import YesMetaZFC.SetTheory.LargeCardinal.Demand.IterationState
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveCode
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawIterationSyntax

/-! # 六十六项 demanding 状态的可分离公式

十九项头部和四十七槽请求直接组成状态码；语义与原后继逐字段等价。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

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

def Td_state_code_d (hZF : M.Models ZF) (g : Fin 10 → M.Domain) (s : M.Domain) : Prop :=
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
  obtain ⟨s,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP hZF)
    (Fin.addCases (m := 19) (n := 47) (motive := fun _ => M.Domain) v a)
  exact ⟨s,tuple,_,tuple,by simpa only [Fin.addCases_left,Fin.addCases_right] using h⟩

theorem Td_state_code_d.read_l (hZF : M.Models ZF) {g : Fin 10 → M.Domain}
    {s : M.Domain} (h : Td_state_code_d hZF g s) {v : Fin 66 → M.Domain} (tuple : Rt_tuple_d v s) :
    Td_state_d hZF g (fun i => v (i.castAdd 47)) (fun i => v (Fin.natAdd 19 i)) := by
  obtain ⟨w,pack,state⟩ := h
  exact rt_tuple_inj_l pack tuple ▸ state

end YesMetaZFC.SetTheory.LargeCardinal
