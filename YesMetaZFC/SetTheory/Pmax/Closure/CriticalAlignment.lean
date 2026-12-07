import YesMetaZFC.SetTheory.Pmax.Closure.HistoryFiltration
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryContinuity

/-! # 原临界点列在共同闭包点上的固定性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K₀

private set_predicate Cl_critical_read_d / cl_critical_read_m (A G z κ i δ) in M using (Extensional M) :=
  ⟪∃ f ∈ A, It_map0_d(G,z,i,f) ∧ rd_entry0_sat_l(κ,δ,f)⟫

private theorem cl_critical_read_delta_l {n} (A G z κ i δ : Term n) :
    (cl_critical_read_m A G z κ i δ).IsDelta0 :=
  .existsMem _ (.conj (it_map0_delta_l ..) (rd_entry0_delta_l ..))

/-- 直接从原箭头档案取得内部临界点图。
    原历史的严格增长和连续性使该图的每个非零极限闭包点都是原临界点。 -/
theorem cl_history_critical_inside_l
    {ω z c X R κ J P α T Q G H l j e E L : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (a : Co_trans_history_d Z ω z c κ J α T Q G H) (hα : M.SuccessorOf α l)
    (zj : It_map_d G z l j) (κl : Rd_entry_d κ l j) (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (K : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (zE : M.mem z E) (κE : M.mem κ E) (gE : M.mem G E) (lE : M.mem l E) :
    let N := smdl_structure_l I (R := L) srcE.1.2.1
    ∃ D : N.Domain, Fn0_d (M := N) ⟨l,lE⟩ ⟨l,lE⟩ D ∧
      (∀ i δ, Rd_entry_d i δ D.val ↔ M.mem i l ∧ ∃ f, It_map_d G z i f ∧ Rd_entry_d κ δ f) ∧
      (∀ i j δ η, M.mem i j → Rd_entry_d i δ D.val → Rd_entry_d j η D.val → M.mem δ η) ∧
      ∀ i, M.mem i l → M.IsLimitOrdinal i →
        (∀ k δ, M.mem k i → Rd_entry_d k δ D.val → M.mem δ i) → Rd_entry_d i i D.val := by
  obtain_dep ⟨F,inc,read,_,cont⟩ := co_history_geometry_l Z hw a.diagram a.linear zero a.first root a.rows a.steps a.limits
  have ll := (read l l).mpr ⟨hα.predecessor_mem,j,zj,κl⟩
  obtain_dep ⟨A,hA⟩ := rd_fun_exists_l K₀ .range G G G
  have aE := il_kp_rudimentary_l Z srcE trE K .range G G G gE gE gE A hA
  let N := smdl_structure_l I (R := L) srcE.1.2.1
  let l₀ : N.Domain := ⟨l,lE⟩
  let A₀ : N.Domain := ⟨A,aE⟩
  let G₀ : N.Domain := ⟨G,gE⟩
  let z₀ : N.Domain := ⟨z,zE⟩
  let κ₀ : N.Domain := ⟨κ,κE⟩
  let incl : N.Domain → M.Domain := Subtype.val
  have entry := image_entry_iff_l incl (fun _ _ h => Subtype.ext h) (smem_full_l I srcE trE) (KP.exists_pair K) Z.1
  have mem (x y : N.Domain) := smem_member_l I srcE.1 srcE.2 x y
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ cl_critical_read_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ cl_critical_read_delta_l .. }
  let ρ : Env N 4 := ⟨fun i => [A₀,G₀,z₀,κ₀].get i,fun _ => l₀⟩
  have sat (i δ : N.Domain) :
      φ.toBinarySchema.denote ρ i δ ↔ ∃ f, It_map_d G z i.val f ∧ Rd_entry_d κ δ.val f := by
    apply (BinarySchema.denote_iff φ.toBinarySchema ρ i δ).trans
    apply (smem_delta_image_l I srcE trE φ.delta0 ((ρ.push i).push δ)).trans
    simp only [schema_read, φ]
    refine (cl_critical_read_sat_l Z.1 ..).trans ?_
    exact ⟨fun ⟨f,_,fi,h⟩ => ⟨f,it_map0_iff_l.mp fi,h⟩,
      fun ⟨f,⟨t,tag,tf⟩,h⟩ => ⟨f,(hA f).mpr ⟨t,tf⟩,it_map0_iff_l.mpr ⟨t,tag,tf⟩,h⟩⟩
  have toF {i δ} (il : M.mem i l) (v : ∃ f, It_map_d G z i f ∧ Rd_entry_d κ δ f) :
      Rd_entry_d i δ F := (read i δ).mpr ⟨(hα i).mpr (.inl il),v⟩
  obtain_dep ⟨D,fn,table⟩ := co_bounded_graph_l K φ ρ (A := l₀) (B := l₀) (fun i hi => by
    have il := (mem i l₀).mp hi
    have iα := (hα i.val).mpr (.inl il)
    obtain ⟨δ,iδ⟩ := (inc.1.1.2.2 i.val).mp iα
    have dl := inc.2 i.val iα l hα.predecessor_mem il δ l iδ ll
    let δ₀ : N.Domain := ⟨δ,trE l lE δ dl⟩
    exact ⟨δ₀,(mem δ₀ l₀).mpr dl,(sat i δ₀).mpr ((read i.val δ).mp iδ).2⟩)
    (fun i hi δ ε d v => Subtype.ext (inc.1.1.2.1.2 i.val δ.val ε.val
      (toF ((mem i l₀).mp hi) ((sat i δ).mp d)) (toF ((mem i l₀).mp hi) ((sat i ε).mp v))))
  have exactRead i δ : Rd_entry_d i δ D.val ↔ M.mem i l ∧ ∃ f, It_map_d G z i f ∧ Rd_entry_d κ δ f := by
    constructor
    · intro h
      have cap := rd_entry_transitive_l trE D.property h
      let i₀ : N.Domain := ⟨i,cap.1⟩
      let δ₀ : N.Domain := ⟨δ,cap.2⟩
      obtain_dep ⟨il,v⟩ := (table i₀ δ₀).mp ((entry i₀ δ₀ D).mpr h)
      exact ⟨(mem i₀ l₀).mp il,(sat i₀ δ₀).mp v⟩
    · rintro ⟨il,v⟩
      have iα := (hα i).mpr (.inl il)
      have dl := inc.2 i iα l hα.predecessor_mem il δ l (toF il v) ll
      let i₀ : N.Domain := ⟨i,trE l lE i il⟩
      let δ₀ : N.Domain := ⟨δ,trE l lE δ dl⟩
      exact (entry i₀ δ₀ D).mp ((table i₀ δ₀).mpr ⟨(mem i₀ l₀).mpr il,(sat i₀ δ₀).mpr v⟩)
  refine ⟨D,fn,exactRead,?_,fun i il li closed => ?_⟩
  · intro i j δ η ij iδ jη
    obtain_dep ⟨il,iv⟩ := (exactRead i δ).mp iδ
    obtain_dep ⟨jl,jv⟩ := (exactRead j η).mp jη
    exact inc.2 i ((hα i).mpr (.inl il)) j ((hα j).mpr (.inl jl)) ij δ η (toF il iv) (toF jl jv)
  have ii := co_critical_fixed_of_closed_l Z inc cont ((hα i).mpr (.inl il)) li (fun k v ki kvF => by
    have kl := (a.diagram.order.ordinal.mem hα.predecessor_mem).transitive i il k ki
    exact closed k v ki ((exactRead k v).mpr ⟨kl,((read k v).mp kvF).2⟩))
  exact (exactRead i i).mpr ⟨il,((read i i).mp ii).2⟩

/-- 若实际早期行的序数均低于 γ，则 γ 行的原临界像恰为 γ。 -/
theorem cl_history_height_fixed_l {ω z c X R κ J P α T Q G H γ : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (h : Co_trans_history_d Z ω z c κ J α T Q G H) (γα : M.mem γ α) (lim : M.IsLimitOrdinal γ)
    (bound : ∀ i d Y S, M.mem i γ → Rd_entry_d i d Q → Smem_d I d Y S →
      ∀ b, M.mem b Y → M.IsOrdinal b → M.mem b γ) :
    ∃ f, It_map_d G z γ f ∧ Rd_entry_d κ γ f := by
  obtain_dep ⟨F,inc,read,_,cont⟩ := co_history_geometry_l Z hw h.diagram h.linear zero h.first root h.rows h.steps h.limits
  have hit := co_critical_fixed_of_closed_l Z inc cont γα lim (fun i b iγ ib => by
    obtain_dep ⟨iα,f,zf,κb⟩ := (read i b).mp ib
    obtain_dep ⟨d,Y,S,id,_,dst⟩ := h.rows i iα
    have map := h.diagram.elementary _ _ _ _ _ _ _ _ _ zf h.first id root.model.1 dst.1
    exact bound i d Y S iγ id dst b (map.1.1.output_mem_of_pairMember κb) (inc.1.2 i iα b ib))
  exact ((read γ γ).mp hit).2

end YesMetaZFC.SetTheory.Pmax
