import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryTail

/-! # 尾段的原后继滤子与极限满覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 尾段使用原后继滤子。原极限代表若出自尾段起点之前，先沿原箭头送到
    尾段起点，再用交换律读回同一个极限值。 -/
theorem il_tail_input_l {ω α T Q G z k κ₀ J₀ κ J H f β F Q' G' : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) (hz : ∀ x, ¬ M.mem x z)
    (tail : Il_tail_index_d α k z β F)
    (root : It_map_d G z k f) (kκ : Rd_entry_d κ₀ κ f) (kJ : Rd_entry_d J₀ J f)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (lim : Il_input_limits_d Z α Q G)
    (rows : ∀ u i c, Rd_entry_d u i F → (Rd_entry_d u c Q' ↔ Rd_entry_d i c Q))
    (maps : ∀ u v i j l, Rd_entry_d u i F → Rd_entry_d v j F → (It_map_d G' u v l ↔ It_map_d G i j l)) :
    ∃ H', Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
      ∀ u x, Rd_entry_d u x H' ↔ ∃ i, Rd_entry_d u i F ∧ Rd_entry_d i x H := by
  obtain ⟨H',fn,read⟩ := il_tail_pull_l Z tail.graph steps.1
  refine ⟨H',⟨fn,?_⟩,?_,read⟩
  · intro v u hv succ
    have hu := tail.ordinal.transitive v hv u succ.predecessor_mem
    obtain ⟨i,iα,ui⟩ := tail.graph.2.1 u hu
    obtain ⟨j,jα,vj⟩ := tail.graph.2.1 v hv
    have pred := tail.successor u v i j ui vj succ
    obtain ⟨g,jg,verified⟩ := steps.2 j i jα pred
    obtain ⟨p,zp⟩ := diag.map_l Z (diag.order.root_l Z hz i iα)
    refine ⟨g,(read v g).mpr ⟨j,vj,jg⟩,?_⟩
    intro q r K c X R b Y S l zq kr JK uc src vb dst uv
    have ki := (maps z u k i q tail.root ui).mp zq
    exact verified p r K c X R b Y S l zp
      (diag.comp z k i f q p root ki zp κ₀ κ r kκ kr)
      (diag.comp z k i f q p root ki zp J₀ J K kJ JK)
      ((rows u i c ui).mp uc) src ((rows v j b vj).mp vb) dst ((maps u v i j l ui vj).mp uv)
  · intro v b Y S hv limit vb dst y hy
    obtain ⟨j,jα,vj⟩ := tail.graph.2.1 v hv
    have jl := tail.limit v j vj limit
    have jb := (rows v j b vj).mp vb
    obtain ⟨i,ij,l,x,edge,xy⟩ := lim j b Y S jα jl jb dst y hy
    have kα := (tail.graph.bound_l tail.root).2
    have iα := diag.order.ordinal.transitive j jα i ij
    have after (lower : k = i ∨ M.mem k i) :
        ∃ u, M.mem u v ∧ ∃ l x, It_map_d G' u v l ∧ Rd_entry_d x y l := by
      obtain ⟨u,_,ui⟩ := tail.cover i iα lower
      exact ⟨u,(tail.order u v i j ui vj).mpr ij,l,x,(maps u v i j l ui vj).mpr edge,xy⟩
    rcases diag.order.ordinal.wellOrder.linear.compare i iα k kα with eq | ik | ki
    · exact after (.inl (Z.1.eq_of_same_members i k eq).symm)
    · have kj : M.mem k j := by
        have zv := limit.1.empty_mem_of_nonempty (ZF.modelsKP Z) limit.2.1 hz
        exact (tail.order z v k j tail.root vj).mp zv
      obtain ⟨a,X,R,ia,src⟩ := diag.model_l Z iα
      obtain ⟨c,C,T,kc,mid⟩ := diag.model_l Z kα
      obtain ⟨e,ie⟩ := diag.map_l Z (linear i k kα ik)
      obtain ⟨d,kd⟩ := diag.map_l Z (linear k j jα kj)
      have old := diag.elementary i j l a X R b Y S edge ia jb src dst
      obtain ⟨u,uC,xu⟩ :=
        (diag.elementary i k e a X R c C T ie ia kc src mid).1.1.2.2 x
          (old.1.1.input_mem_of_pairMember xy)
      have final := diag.elementary k j d c C T b Y S kd kc jb mid dst
      obtain ⟨y',_,uy⟩ := final.1.1.2.2 u uC
      have eq := old.1.1.1.2 x y' y (diag.comp i k j e d l ie kd edge x u y' xu uy) xy
      have zv := (tail.order z v k j tail.root vj).mpr kj
      exact ⟨z,zv,d,u,(maps z v k j d tail.root vj).mpr kd,eq ▸ uy⟩
    · exact after (.inr ki)

/-- 给定已经读取出的新根参数，从原史实际构造它们的全尾史，
    并保留末端的原模型码及新根到末端的原腿。 -/
theorem il_history_tail_l {ω α γ T Q G z k κ₀ J₀ κ J H f : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (oγ : M.IsOrdinal γ) (endα : M.SuccessorOf α γ) (hk : M.mem k γ)
    (root : It_map_d G z k f) (kκ : Rd_entry_d κ₀ κ f) (kJ : Rd_entry_d J₀ J f)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (lim : Il_input_limits_d Z α Q G) :
    ∃ β δ U Q' G' H', M.SuccessorOf β δ ∧ (δ = γ ∨ M.mem δ γ) ∧ δ ≠ z ∧ It_diagram_d I ω β U Q' G' ∧
      (∀ u v, M.mem v β → M.mem u v → Rd_entry_d u v U) ∧
      Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ b, Rd_entry_d z b Q' ↔ Rd_entry_d k b Q) ∧
      (∀ b, Rd_entry_d δ b Q' ↔ Rd_entry_d γ b Q) ∧
      ∀ l, It_map_d G' z δ l ↔ It_map_d G k γ l := by
  obtain ⟨β,δ,F,endβ,le,tail,tips⟩ := il_ordinal_tail_l Z oγ endα hk hz
  have later : δ ≠ z := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) γ
    ((fn0_function_l (ZF.modelsKP Z) tail.graph).1.2 δ k γ (eq.symm ▸ tail.root) tips ▸ hk)
  obtain ⟨U,Q',G',new,newLinear,rows,maps⟩ := il_tail_diagram_l Z diag linear tail
  obtain ⟨H',after,cover,_⟩ := il_tail_input_l Z diag linear hz tail root kκ kJ steps lim rows maps
  exact ⟨β,δ,U,Q',G',H',endβ,le,later,new,newLinear,after,cover,
    fun b => rows z k b tail.root,fun b => rows δ γ b tips,fun l => maps z δ k γ l tail.root tips⟩

end YesMetaZFC.SetTheory.Pmax
