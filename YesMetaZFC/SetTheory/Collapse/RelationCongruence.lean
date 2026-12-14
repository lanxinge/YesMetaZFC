import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # 良基关系按前驱集相等取商
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {A R B F : M.Domain}

variable (e : Extensional M) in
private set_predicate Wc_fiber_d / wc_fiber_m (A R F x) in M using e :=
  ⟪∀ p q, rd_entry0_sat_l(p,x,F) → rd_entry0_sat_l(q,x,F) →
    ∀ r ∈ A, rd_entry0_sat_l(r,p,R) → rd_entry0_sat_l(r,q,R)⟫

/-- 若前驱相同的两个点可在后继的前驱集中互换，则值相等恰好对应前驱相同。
直接在坍塌值上归纳即可，不再另造一份商图。 -/
theoremₛ Wc_map_d.member_l (Z : M.Models ZF) (h : Wc_map_d A R B F)
    (congr : ∀ a b, M.mem a A → M.mem b A →
      (∀ t, M.mem t A → (Rd_entry_d t a R ↔ Rd_entry_d t b R)) →
        ∀ p, M.mem p A → Rd_entry_d a p R → Rd_entry_d b p R)
    {a b x y} (ax : Rd_entry_d a x F) (by' : Rd_entry_d b y F) :
    Rd_entry_d a b R ↔ M.mem x y := by
  let k := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨Fin.cases A (Fin.cases R (fun _ => F)), fun _ => A⟩
  let φ : UnarySchema 3 := ⟨closedₛ wc_fiber_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  have read v : φ.denote ρ v ↔ Wc_fiber_d A R F v := readₛ wc_fiber_sat_l Z.1 ..
  have step v (ih : ∀ u, M.mem u v → φ.denote ρ u) : φ.denote ρ v := by
    apply (read v).mpr
    intro p q pv qv r ra rp
    obtain_dep ⟨u, ub, ru⟩ := h.function.2.1 r ra
    have uv := ((h.graph_l.2 p v pv).2.2 u).mpr ⟨r, ra, rp, ru⟩
    obtain_dep ⟨s, sa, sq, su⟩ := ((h.graph_l.2 q v qv).2.2 u).mp uv
    have old := (read u).mp (ih u uv)
    exact congr s r sa ra (fun t ta => ⟨old s r su ru t ta, old r s ru su t ta⟩)
      q (h.function.bound_l qv).1 sq
  refine ⟨fun ab => ((h.graph_l.2 b y by').2.2 x).mpr ⟨a, (h.function.bound_l ax).1, ab, ax⟩, ?_⟩
  intro xy
  obtain_dep ⟨p, pa, pb, px⟩ := ((h.graph_l.2 b y by').2.2 x).mp xy
  have old := (read x).mp (ZF.mem_ind_l M Z (kp_pair_l k) φ ρ step x)
  exact congr p a pa (h.function.bound_l ax).1
    (fun t ta => ⟨old p a px ax t ta, old a p ax px t ta⟩) b (h.function.bound_l by').1 pb

end YesMetaZFC.SetTheory
