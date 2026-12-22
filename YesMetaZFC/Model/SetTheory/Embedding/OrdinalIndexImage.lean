import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 固定序数索引控制集合的完整像

把原单射搬到目标。目标集合的每个成员有一个固定序数作为索引；
沿初等图找回这个索引的旧原像，再由目标单射唯一性识别该成员。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Smap_d.index_image_l {ω c d X R Y S j A B μ f}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ab : Rd_entry_d A B j) (fix : Rd_entry_d μ μ j)
    (point : ∀ n, M.mem n μ → Rd_entry_d n n j)
    (hf : M.mem f X) (oμ : M.IsOrdinal μ) (inj : M.IsSetInjectionFromTo I f A μ) :
    ∃ g, M.mem g Y ∧ Rd_entry_d f g j ∧ M.IsSetInjectionFromTo I g B μ ∧
      ∀ b, M.mem b B ↔ ∃ a, M.mem a A ∧ Rd_entry_d a b j := by
  let K := ZF.modelsKP Z
  chaseₛ [map.1] at f as ⟨g,hg,fg⟩
  have fn := (map.function_l Z hω tx ty mx my ab fix fg).mp (fn0_of_function_l K inj.1)
  have idx : Sc_index_d μ B g := by transferₛ from (Sc_index_d.of_injection_l K oμ inj) along j
  refine ⟨g,hg,fg,⟨fn0_function_l K fn,fun a b n an bn => ?_⟩,?_⟩
  · balance [idx.injective, fn.bound_l]
  · intro b
    refine ⟨?_,fun ⟨a,ha,edge⟩ => (map.member_l I Z hω mx my edge ab).mp ha⟩
    intro hb
    chaseₛ [fn] at b as ⟨n,hn,bn⟩
    let ψ := set! (R y z) ⟪∃ x ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    let σ (U h : M.Domain) := envₛ[h, n, U]
    have value U h : Formula.satisfies (σ U h) ψ ↔ ∃ a, M.mem a U ∧ Rd_entry_d a n h := by
      simp only [ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
      rfl
    have pull := smap_delta_l I Z hω tx ty mx my map ψ (by closedₛ)
      (.existsMem _ (rd_entry0_delta_l ..)) (σ A f) (σ B g) (by rowₛ)
    obtain_dep ⟨a,ha,an⟩ := (value A f).mp (pull.mpr ((value B g).mpr ⟨b,hb,bn⟩))
    chaseₛ [map.1, (tx A (map.1.1.input_mem_of_pairMember ab) a ha)] at a as ⟨b',_,edge⟩
    have b'n := (map.entry_l Z hω tx ty mx my edge (point n hn) fg).mp an
    exact ⟨a,ha,idx.injective b' (fn.bound_l b'n).1 b hb n hn b'n bn ▸ edge⟩

end YesMetaZFC.SetTheory.Internal
