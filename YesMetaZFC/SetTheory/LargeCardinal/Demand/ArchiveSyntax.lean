import YesMetaZFC.SetTheory.LargeCardinal.Demand.Depth
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveUpdate
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawRootSyntax
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 奇深度表和完整字母枚举的可分离公式 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

set_predicate Td_enum_native_d / td_enum_m (Ω X R U E) in M satisfies td_enum_read_l :=
  ⟪Fn0_d(Ω, X, E) ∧
    (∀ n x, esp_entry(n, x, E) → esp_entry(x, U, R)) ∧
    (∀ x, x ∈ X → esp_entry(x, U, R) →
    ∃ n, n ∈ Ω ∧ esp_entry(n, x, E))⟫

theorem td_enum_sat_l (hE : Extensional M) {d} (ρ : Env M d) (Ω X R U E : Term d) :
    Formula.satisfies ρ (td_enum_m Ω X R U E) ↔
      Td_enum_d (Ω.eval ρ) (X.eval ρ) (R.eval ρ) (U.eval ρ) (E.eval ρ) := by
  simp (disch := assumption) only [td_enum_read_l, Td_enum_native_d]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.function,h.letters,h.onto⟩⟩

set_predicate Td_depth_native_d / td_depth_m (Ω X R U d F) in M using I satisfies td_depth_read_l :=
  ⟪d ∈ Ω ∧
    (∃ D, Formula.satisfies_isCartesianProduct_iff(D, d, Ω) ∧ Fn0_d(D, X, F)) ∧
    (∀ p x, esp_entry(p, x, F) → esp_entry(x, U, R))⟫

theorem td_depth_sat_l (hE : Extensional M) {n} (ρ : Env M n) (Ω X R U d F : Term n) :
    Formula.satisfies ρ (td_depth_m Ω X R U d F) ↔
      Td_depth_d I (Ω.eval ρ) (X.eval ρ) (R.eval ρ) (U.eval ρ) (d.eval ρ) (F.eval ρ) := by
  rw [td_depth_read_l I hE]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.natural,h.table,h.letters⟩⟩

set_predicate Td_pick_native_d / td_pick_m (Ω d F z) in M using I satisfies td_pick_read_l :=
  ⟪∀ m i e p,
    KP.succ0_sat_l(d, m) → i ∈ Ω → e ∈ Ω →
    scc_ord_pair(i, e, m) → eb_pair(p, i, e) → esp_entry(p, z, F)⟫

theorem td_pick_sat_l (hE : Extensional M) {n} (ρ : Env M n) (Ω d F z : Term n) :
    Formula.satisfies ρ (td_pick_m Ω d F z) ↔ Td_pick_d I (Ω.eval ρ) (d.eval ρ) (F.eval ρ) (z.eval ρ) := by
  exact td_pick_read_l I hE ρ Ω d F z

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## demanding 档案的完整一阶表示

只量化实际七十三项行码。源计数、完整枚举、深度调度及当前共同图均保留，
使内部归纳和类响应闭包使用与原回合工厂相同的档案性质。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def Td_archive_row_d.from_values_d {α : Type u} (v : Fin 73 → α) : Td_archive_row_d α :=
  ⟨fun i => v (i.castAdd 11),v 62,v 63,v 64,v 65,v 66,v 67,v 68,v 69,v 70,v 71,v 72⟩

@[simp] theorem Td_archive_row_d.values_from_l {α : Type u} (v : Fin 73 → α) :
    (Td_archive_row_d.from_values_d v).values_d = v := by
  funext i
  refine Fin.addCases (m := 62) (n := 11) ?_ ?_ i
  · intro i
    exact Fin.addCases_left i
  · intro i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun j => Fin.elim0 j))))))))))) i

theorem Td_archive_row_d.from_values_l {α : Type u} (s : Td_archive_row_d α) :
    Td_archive_row_d.from_values_d s.values_d = s := by
  have eq : (Td_archive_row_d.from_values_d s.values_d).v = s.v := by
    funext i
    simp only [Td_archive_row_d.from_values_d,Td_archive_row_d.values_d,Fin.addCases_left]
  cases s
  simp only [Td_archive_row_d.from_values_d,Td_archive_row_d.values_d] at eq ⊢
  congr 1

noncomputable def td_code_raw_m {d} (X R S δ : Term d) : Formula 1 d :=
  rr_truth_m (𝒞 := kpair_convention_l) (td_code_m (.bound 0) (.bound 1)) X R
    (Fin.cases S (fun _ : Fin 1 => δ))

@[simp] theorem td_code_raw_closed_l {d} (X R S δ : Term d)
    (hx : X.freeSupport = []) (hr : R.freeSupport = []) (hs : S.freeSupport = [])
    (hd : δ.freeSupport = []) : (td_code_raw_m X R S δ).FreeClosed :=
  rr_truth_closed_l _ (by simp -implicitDefEqProofs) _ _ _ hx hr (Fin.cases hs (fun _ => hd))

theorem td_code_raw_sat_l (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (X R S δ : Term d) : Formula.satisfies ρ (td_code_raw_m X R S δ) ↔
      Td_code_d I (X.eval ρ) (R.eval ρ) (S.eval ρ) (δ.eval ρ) := by
  rw [td_code_raw_m,rr_truth_sat_l I _ _ (by simp -implicitDefEqProofs)]
  have eq : (fun i : Fin 2 => ((Fin.cases S (fun _ : Fin 1 => δ) : Fin 2 → Term d) i).eval ρ) =
      Fin.cases (S.eval ρ) (fun _ => δ.eval ρ) := funext (Fin.cases rfl (fun _ => rfl))
  exact iff_of_eq (congrArg (Rr_truth_d I (X.eval ρ) (R.eval ρ) (td_code_m (.bound 0) (.bound 1))) eq)

-- 固定项：Ω,c₀,X₀,Ar,Sr,D₀。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Td_archive_source_native_d / td_archive_source_m (g:6 v:73) in M using I, td_round0_m, td_round0_closed_l satisfies td_archive_source_read_l :=
  ⟪smdl_sat_l(v[63] , v[64] , v[65]) ∧ smap_sat_l(g[0] , g[1] , v[63] , g[2] , v[64] , v[66]) ∧
    rr_truth_sat_l(v[64] , v[65] , selectₛ(v, fun (i : Fin 62) => i.castAdd 11)) ∧
    rr_layer_sat_l(g[0] , v[64] , v[65] , v[19] , v[69]) ∧ esp_pair(v[0] , v[67] , v[65]) ∧
    (∀ x, x ∈ v[64] → esp_pair(x, v[68] , v[65]) → rf_small_sat_l(v[64] , v[65] , x)) ∧
    tg_raw_cofinal_sat_l(v[19] , v[64] , v[65] , v[67]) ∧
    td_depth_sat_l(g[0] , v[64] , v[65] , v[47] , v[70] , v[71]) ∧ td_enum_sat_l(g[0] , v[64] , v[65] , v[47] , v[72]) ∧
    td_pick_sat_l(g[0] , v[70] , v[71] , v[49]) ∧
    (∀ a x, a ∈ g[5] → esp_entry(a, x, v[66]) → esp_entry(x, v[1] , v[65])) ∧
    esp_entry(g[3] , v[50] , v[66]) ∧ esp_entry(g[4] , v[22] , v[66]) ∧ pc_count_sat_l(g[0] , v[64] , v[65] , v[21]) ∧
    esp_entry(v[67] , v[21] , v[65]) ∧ td_code_raw_sat_l(v[64] , v[65] , v[22] , v[21])⟫

end

@[simp] theorem td_archive_source_closed_l {d} (g : Fin 6 → Term d) (v : Fin 73 → Term d)
    (hg : ∀ i, (g i).freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (td_archive_source_m g v).FreeClosed := by
  simp -implicitDefEqProofs [hg, hv]

theorem td_archive_source_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (g : Fin 6 → Term d) (v : Fin 73 → Term d) :
    Formula.satisfies ρ (td_archive_source_m g v) ↔
      Td_archive_source_d I ((g 0).eval ρ) ((g 1).eval ρ) ((g 2).eval ρ) ((g 3).eval ρ)
        ((g 4).eval ρ) ((g 5).eval ρ) (Td_archive_row_d.from_values_d (fun i => (v i).eval ρ)) := by
  rw [td_archive_source_read_l I hE]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩,
    fun h => ⟨h.model,h.origin,h.round,h.numbers,h.below,h.small,h.cofinal,h.depth,h.enumeration,
      h.chosen,h.root_low,h.letters_root,h.tree_root,h.power_count,h.support_below,h.alphabet_code⟩⟩

section
variable (I : kpair_convention_l.Interpretation M)

attribute [local simp] td_trace0_closed_l

set_predicate Td_archive_view_native_d / td_archive_view_m (v:62 g N R c e a z h m) in M
    using I, td_trace0_m, td_trace0_closed_l satisfies td_archive_view_read_l :=
  ⟪∃ n k τ w, esp_pair(m, n, z) ∧ esp_pair(v[25] , k, g) ∧ esp_pair(v[0] , τ, g) ∧ esp_pair(v[4] , w, g) ∧
    rr_truth_sat_l(N, R, rowₛ[c,e,a,n,h,k,τ,w]) ∧
    (∃ s, esp_pair(v[44] , s, g) ∧ td_play_at_sat_l(N, R, c, a, h, s))⟫

end

@[simp] theorem td_archive_view_closed_l {d} (v : Fin 62 → Term d) (g N R c e a z h m : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hg : g.freeSupport = []) (hN : N.freeSupport = [])
    (hR : R.freeSupport = []) (hc : c.freeSupport = []) (he : e.freeSupport = [])
    (ha : a.freeSupport = []) (hz : z.freeSupport = []) (hh : h.freeSupport = []) (hm : m.freeSupport = []) :
    (td_archive_view_m v g N R c e a z h m).FreeClosed := by
  simp -implicitDefEqProofs [hv, hg, hN, hR, hc, he, ha, hz, hh, hm]

theorem td_archive_view_sat_l (I : kpair_convention_l.Interpretation M)
    {d} (ρ : Env M d) (v : Fin 62 → Term d) (g N R c e a z h m : Term d) :
    Formula.satisfies ρ (td_archive_view_m v g N R c e a z h m) ↔
      Td_archive_view_d I (fun i => (v i).eval ρ) (g.eval ρ) (N.eval ρ) (R.eval ρ) (c.eval ρ)
        (e.eval ρ) (a.eval ρ) (z.eval ρ) (h.eval ρ) (m.eval ρ) := by
  simp only [td_archive_view_read_l I, Td_archive_view_native_d, Td_archive_view_d, Td_trace_at_d]
  apply exists_congr
  intro n
  apply exists_congr
  intro k
  apply exists_congr
  intro τ
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr ?_ Iff.rfl
  apply iff_of_eq; congr 1
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))))

end YesMetaZFC.SetTheory.LargeCardinal
