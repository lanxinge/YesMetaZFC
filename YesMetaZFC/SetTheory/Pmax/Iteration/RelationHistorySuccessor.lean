import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySequence
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorInsert

/-! # 在实际历史序列上追加成对后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从给定末项及两条实际后继箭头生成下一份历史记录。换码比较逐箭头保持，旧历史逐列进入新记录。 -/
theorem il_history_append_successor_l {ω α ξ T Q G H r Q' G' A F
    c X R d Y S c' X' R' d' Y' S' a b f f' u v : M.Domain}
    (hw : M.IsOmega ω) (hs : M.SuccessorOf α ξ) (small : It_diagram_d I ω α T Q G)
    (seq : Il_history_sequence_d Z (ω := ω) (α := α) (T := T) (Q := Q) (G := G) H)
    (last : Rd_entry_d ξ r H) (code : Rt_tuple_d (fun i : Fin 8 => [α,T,Q,G,Q',G',A,F].get i) r)
    (ic : Rd_entry_d ξ c Q) (iD : Rd_entry_d ξ d Q') (ia : Rd_entry_d ξ a A) (if₀ : Rd_entry_d ξ f F)
    (src : Smdl_d I c X R) (big : Smdl_d I d Y S) (dst : Smdl_d I c' X' R') (big' : Smdl_d I d' Y' S')
    (su : Smap_d I ω c c' X X' u) (sv : Smap_d I ω d d' Y Y' v) (ab : Rd_entry_d a b v)
    (inject : M.IsSetInjectionFromTo I f' X' Y')
    (onto : ∀ y, Rd_entry_d y b S' ↔ ∃ x, Rd_entry_d x y f')
    (atomic : ∀ x y a b, Rd_entry_d x a f' → Rd_entry_d y b f' → (Rd_entry_d x y R' ↔ Rd_entry_d a b S'))
    (square : ∀ x y a b, Rd_entry_d x y u → Rd_entry_d x a f → Rd_entry_d a b v → Rd_entry_d y b f') :
    ∃ H' s, ∃ w : Fin 8 → M.Domain, Rt_tuple_d w s ∧ M.SuccessorOf (w 0) α ∧ Il_frame_d I ω (w 0) (w 1) w ∧
      Il_history_sequence_d Z (ω := ω) (α := w 0) (T := w 1) (Q := w 2) (G := w 3) H' ∧
      (∀ i j, Rd_entry_d i j (w 1) ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ Rd_entry_d i ξ T)) ∧
      (∀ i x, Rd_entry_d i x (w 2) ↔ Rd_entry_d i x Q ∨ i = α ∧ x = c') ∧
      (∃ e, ∀ i j g, It_map_d (w 3) i j g ↔ It_next_d α ξ G e u i j g) ∧
      Rd_entry_d α d' (w 4) ∧ Rd_entry_d α b (w 6) ∧ Rd_entry_d α f' (w 7) ∧
      It_map_d (w 3) ξ α u ∧ It_map_d (w 5) ξ α v ∧
      ∀ i t, Rd_entry_d i t H' ↔ Rd_entry_d i t H ∨ i = α ∧ t = s := by
  obtain ⟨r₀,z,lr,zc,e₀,e₁,e₂,e₃,frame,contains⟩ := seq.last_l Z small hs
  have eq := seq.function.2 ξ r₀ r lr last
  subst r₀
  have ez := rt_tuple_inj_l zc code
  subst z
  obtain ⟨β,U,Q₁,G₁,Q₂,G₂,A',F',e₁,e₂,hβ,p,q,paired,order,qs,qt,gs,gt,as,fs,edge,edge'⟩ :=
    il_pair_successor_insert_l Z hw hs small frame.large frame.pair ic iD ia if₀ src big dst big' su sv ab inject onto atomic square
  let w : Fin 8 → M.Domain := fun i => [β,U,Q₁,G₁,Q₂,G₂,A',F'].get i
  have nf : Il_frame_d I ω β U w := ⟨fun _ h => h,fun i j => ⟨fun h => ⟨h,(p.order.bound i j h).2⟩,And.left⟩,p,q,paired⟩
  obtain ⟨s,sc⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
  have no : ¬ M.mem α α := KP.mem_irrefl_d (ZF.modelsKP Z) α
  have oldcmp i j (hj : M.mem j α) : Rd_entry_d i j U ↔ Rd_entry_d i j T :=
    (order i j).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim),Or.inl⟩
  have oldmodel i x (hi : M.mem i α) : Rd_entry_d i x Q₁ ↔ Rd_entry_d i x Q :=
    (qs i x).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hi)).elim),Or.inl⟩
  have oldarrow i j g (hj : M.mem j α) : It_map_d G₁ i j g ↔ It_map_d G i j g :=
    (gs i j g).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim),Or.inl⟩
  have inc : ∀ a : Fin 6, M.MemberSubset ([α,T,Q,G,Q',G',A,F].get (Fin.natAdd 2 a)) (w (Fin.natAdd 2 a)) := by
    have hq := il_table_subset_l Z small.model_function.1 (fun i a ia => (qs i a).mpr (.inl ia))
    have hg := il_arrow_table_subset_l Z small.order small.map_function small.map_domain (fun i j a ia => (gs i j a).mpr (.inl ia))
    have hQ := il_table_subset_l Z frame.large.model_function.1 (fun i a ia => (qt i a).mpr (.inl ia))
    have hG := il_arrow_table_subset_l Z small.order frame.large.map_function frame.large.map_domain (fun i j a ia => (gt i j a).mpr (.inl ia))
    have hA := il_table_subset_l Z frame.pair.marker.1 (fun i a ia => (as i a).mpr (.inl ia))
    have hF := il_table_subset_l Z frame.pair.factor.1 (fun i a ia => (fs i a).mpr (.inl ia))
    exact Fin.cases hq (Fin.cases hg (Fin.cases hQ (Fin.cases hG (Fin.cases hA (Fin.cases hF (fun i => Fin.elim0 i))))))
  obtain ⟨H',seq',entries⟩ := seq.append_l Z small.order.ordinal sc hβ nf oldcmp oldmodel oldarrow
    (fun i t m it mc a x hx => inc a x (contains i t m it mc a x hx))
  exact ⟨H',s,w,sc,hβ,nf,seq',order,qs,⟨e₁,gs⟩,(qt α d').mpr (.inr ⟨rfl,rfl⟩),(as α b).mpr (.inr ⟨rfl,rfl⟩),
    (fs α f').mpr (.inr ⟨rfl,rfl⟩),edge,edge',entries⟩

end YesMetaZFC.SetTheory.Pmax
