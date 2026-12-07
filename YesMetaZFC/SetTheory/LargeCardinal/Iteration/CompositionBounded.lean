import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded

/-! # 有界关系复合的实际构造与唯一检验 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate It_comp0_d / it_comp0_m (B f g h) in M using (Extensional M) :=
  ⟪(∀ p ∈ h, ∃ x ∈ B, ∃ z ∈ B, kpair0_sat_l(p,x,z)) ∧
    ∀ x ∈ B, ∀ z ∈ B, rd_entry0_sat_l(x,z,h) ↔
      ∃ y ∈ B, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,z,g)⟫

theorem it_comp0_delta_l {n} (B f g h : Term n) : (it_comp0_m B f g h).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

/-- 同一实际集合界定两张旧图的坐标时，有界检验精确等价于原复合谓词。 -/
theorem it_comp0_iff_l {B f g h : M.Domain}
    (bf : ∀ {x y}, Rd_entry_d x y f → M.mem x B ∧ M.mem y B)
    (bg : ∀ {x y}, Rd_entry_d x y g → M.mem x B ∧ M.mem y B) :
    It_comp0_d B f g h ↔ It_comp_d f g h := by
  constructor
  · intro c
    refine ⟨?_,fun x z => ⟨?_,?_⟩⟩
    · intro p hp
      obtain_dep ⟨x,_,z,_,tag⟩ := c.1 p hp
      exact ⟨x,z,tag⟩
    · rintro ⟨p,tag,ph⟩
      obtain_dep ⟨x₀,hx,z₀,hz,tag₀⟩ := c.1 p ph
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag₀
      obtain_dep ⟨y,_,xy,yz⟩ := (c.2 x hx z hz).mp ⟨p,tag,ph⟩
      exact ⟨y,xy,yz⟩
    · rintro ⟨y,xy,yz⟩
      exact (c.2 x (bf xy).1 z (bg yz).2).mpr ⟨y,(bf xy).2,xy,yz⟩
  · intro c
    refine ⟨fun p hp => ?_,fun x _ z _ => (c.2 x z).trans (exists_congr fun y => ?_)⟩
    · obtain_dep ⟨x,z,tag⟩ := c.1 p hp
      obtain_dep ⟨y,xy,yz⟩ := (c.2 x z).mp ⟨p,tag,hp⟩
      exact ⟨x,(bf xy).1,z,(bg yz).2,tag⟩
    · exact ⟨fun h => ⟨(bf h.1).2,h⟩,And.right⟩

/-- 一组有序对的全部坐标落在该集合的二重并中。 -/
theorem it_pair_bound_l (K : M.Models KP) (P : M.Domain) :
    ∃ B, ∀ {p x z : M.Domain}, M.mem p P → KPair_d M p x z → M.mem x B ∧ M.mem z B := by
  obtain ⟨U,un⟩ := KP.exists_union K P
  obtain ⟨B,b⟩ := KP.exists_union K U
  refine ⟨B,fun {p x z} hp tag => ?_⟩
  have bound a (ha : a = x ∨ a = z) : M.mem a B := by
    obtain_dep ⟨w,pw,wa⟩ := (kpair_union_l M tag a).mpr ha
    exact (b a).mpr ⟨w,(un w).mpr ⟨p,hp,pw⟩,wa⟩
  exact ⟨bound x (.inl rfl),bound z (.inr rfl)⟩

/-- 复合关系由实际乘积上的有界分离得到。 -/
theorem it_comp_exists_kp_l (K : M.Models KP) {B f g : M.Domain}
    (bf : ∀ {x y}, Rd_entry_d x y f → M.mem x B ∧ M.mem y B)
    (bg : ∀ {x y}, Rd_entry_d x y g → M.mem x B ∧ M.mem y B) : ∃ h, It_comp_d f g h := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3) <| .conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rd_entry0_m .newest (.bound 1) (.bound 5))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨fun i => [f,B,g].get i,fun _ => B⟩
  have sat x z : φ.toBinarySchema.denote ρ x z ↔ ∃ y, M.mem y B ∧ Rd_entry_d x y f ∧ Rd_entry_d y z g := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l K.1]
    rfl
  obtain ⟨h,law⟩ := rw_rel_exists_l K φ ρ B
  exact ⟨h,(it_comp0_iff_l bf bg).mp ⟨law.bounded_l,fun x hx z hz =>
    ((law.entry_l K).trans ⟨fun a => a.2.2,fun a => ⟨hx,hz,a⟩⟩).trans (sat x z)⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
