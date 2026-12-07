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

theorem Smap_d.index_image_l {ω c d X R Y S j A B μ f : M.Domain}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ab : Rd_entry_d A B j) (fix : Rd_entry_d μ μ j)
    (point : ∀ n, M.mem n μ → Rd_entry_d n n j)
    (hf : M.mem f X) (oμ : M.IsOrdinal μ) (inj : M.IsSetInjectionFromTo I f A μ) :
    ∃ g, M.mem g Y ∧ Rd_entry_d f g j ∧ M.IsSetInjectionFromTo I g B μ ∧
      ∀ b, M.mem b B ↔ ∃ a, M.mem a A ∧ Rd_entry_d a b j := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨g,hg,fg⟩ := map.1.1.2.2 f hf
  have fn := (map.function_l Z hω tx ty mx my ab fix fg).mp (fn0_of_function_l K inj.1)
  let φ : Formula 1 3 := sc_index_m (.bound 2) (.bound 1) .newest
  let ρ (U h : M.Domain) : Env M 3 := ⟨Fin.cases h (Fin.cases U (fun _ => μ)),fun _ => h⟩
  have read U h : Formula.satisfies (ρ U h) φ ↔ Sc_index_d μ U h := sc_index_sat_l K (ρ U h) _ _ _
  have move := smap_delta_l I Z hω tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ]) (sc_index_delta_l ..) (ρ A f) (ρ B g)
    (Fin.cases fg (Fin.cases ab (fun _ => fix)))
  have idx := (read B g).mp (move.mp ((read A f).mpr (Sc_index_d.of_injection_l K oμ inj)))
  refine ⟨g,hg,fg,⟨fn0_function_l K fn,fun a b n an bn => ?_⟩,?_⟩
  · exact idx.injective a (fn.bound_l an).1 b (fn.bound_l bn).1 n (fn.bound_l an).2 an bn
  · intro b
    refine ⟨?_,fun ⟨a,ha,edge⟩ => (map.member_l I Z hω mx my edge ab).mp ha⟩
    intro hb
    obtain_dep ⟨n,hn,bn⟩ := fn.2.1 b hb
    let ψ : Formula 1 3 := Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 2) (.bound 1))
    let σ (U h : M.Domain) : Env M 3 := ⟨Fin.cases h (Fin.cases n (fun _ => U)),fun _ => h⟩
    have value U h : Formula.satisfies (σ U h) ψ ↔ ∃ a, M.mem a U ∧ Rd_entry_d a n h := by
      simp only [ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
      rfl
    have pull := smap_delta_l I Z hω tx ty mx my map ψ (by simp -implicitDefEqProofs [ψ])
      (.existsMem _ (rd_entry0_delta_l ..)) (σ A f) (σ B g) (Fin.cases fg (Fin.cases (point n hn) (fun _ => ab)))
    obtain_dep ⟨a,ha,an⟩ := (value A f).mp (pull.mpr ((value B g).mpr ⟨b,hb,bn⟩))
    obtain_dep ⟨b',_,edge⟩ := map.1.1.2.2 a (tx A (map.1.1.input_mem_of_pairMember ab) a ha)
    have b'n := (map.entry_l Z hω tx ty mx my edge (point n hn) fg).mp an
    exact ⟨a,ha,idx.injective b' (fn.bound_l b'n).1 b hb n hn b'n bn ▸ edge⟩

end YesMetaZFC.SetTheory.Internal
