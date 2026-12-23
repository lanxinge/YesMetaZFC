import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTower

/-! # 后继层塔的内语言判据
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c d f i x y b δ A n h H C T ρ θ : M.Domain}

variable (k : M.Models KP)

private set_predicate Ek_agree_native_d / ek_agree_m (d H C) in M satisfies ek_agree_read_l :=
  ⟪d ∈ H ∧ H ⊆ C ∧
    (∀ x ∈ H, ∃ T f, T ∈ H ∧ Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧ f ∈ H ∧
      Fn0_d(d,T,f) ∧ ∀ y ∈ T, ∃ i, rd_entry0_sat_l(i,y,f)) ∧
    ∀ A ∈ C, A ⊆ d → A ∈ H⟫

private theoremₛ ek_agree_sat_l (ext : Extensional M) {n} (ρ : Env M n) (d H C : Term n) :
    Formula.satisfies ρ (ek_agree_m d H C) ↔ Ra_agree_d (d.eval ρ) (H.eval ρ) (C.eval ρ) := by
  rw [ek_agree_read_l ext]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.index,h.sub,h.small,h.power⟩⟩

private set_predicate Ek_level_native_d / ek_level_m (ω C d θ H) in M using k,k.1
    satisfies ek_level_read_l :=
  ⟪ω ∈ d ∧ Ra_card_d(d,C) ∧ d ∈ θ ∧ Ra_card_d(θ,C) ∧ Formula.satisfies_isLimitOrdinal_iff(θ) ∧
    Formula.satisfies_isTransitive_iff(H) ∧ rd_closed_sat_l(H) ∧ Ra_height_d(θ,H) ∧ H ∈ C ∧
    Ra_local_size_d(d,θ,H) ∧ ek_agree_sat_l(d,H,C) ∧ ∀ x, x ∈ H ↔ Ra_hered_d(d,C,x)⟫

private theoremₛ ek_level_sat_l (l : M.Models KP) {n} (ρ : Env M n) (ω C d θ H : Term n) :
    Formula.satisfies ρ (ek_level_m ω C d θ H) ↔
      Ek_level_d (ω.eval ρ) (C.eval ρ) (d.eval ρ) (θ.eval ρ) (H.eval ρ) := by
  rw [ek_level_read_l l]
  constructor
  · rintro ⟨wd,c,lt,b,lim,tr,cl,ht,hc,num,agr,her⟩
    exact ⟨wd,c,lt,b,lim,tr,cl,ht,hc,num,agr,her⟩
  exact fun h => ⟨h.above,h.index,h.lt,h.card,h.limit,h.transitive,h.closed,h.height,h.mem,
    h.numbers,h.agree,h.hereditary⟩

/-- 同一套后继层条件用作壳中要读的前件。反射只读取给定集合 C。 -/
set_predicate Ek_tower_native_d / ek_tower_m (ω δ C) in M using k,k.1 satisfies ek_tower_read_l :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isLimitOrdinal_iff(δ) ∧
    Formula.satisfies_isTransitive_iff(C) ∧ Ra_height_d(δ,C) ∧
    ∀ x ∈ C, ∃ d θ H, ek_level_sat_l(ω,C,d,θ,H) ∧ x ∈ H⟫

theoremₛ ek_tower_sat_l (l : M.Models KP) {n} (ρ : Env M n) (ω δ C : Term n) :
    Formula.satisfies ρ (ek_tower_m ω δ C) ↔ Ek_tower_d (ω.eval ρ) (δ.eval ρ) (C.eval ρ) := by
  rw [ek_tower_read_l l]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.omega,h.limit,h.transitive,h.height,h.cover⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
