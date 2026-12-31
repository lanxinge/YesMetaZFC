import YesMetaZFC.Model.SetTheory.Multiverse.ColumnFilter
import YesMetaZFC.SetTheory.Filter.Tarski

/-! # 任意多族坐标共同服从同一列超滤律

在有限索引表上逐次放入一族新坐标。把剩下的坐标看成参数，第三列
检验在增加坐标之前和之后都有效。最后以包含任意指定索引的细超滤取极限。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace.Columns
variable {T : Type} {U : Filter Nat} {D : Filter (T → Index)}

noncomputable def put_l (x : T → Index) (t : T) (z : Index) (j : T) :=
  @ite Index (j = t) (Classical.propDecidable _) z (x j)

@[simp] theoremₛ here_l (x : T → Index) (t : T) (z : Index) : put_l x t z t = z := by
  simp [put_l]

theoremₛ away_l (x : T → Index) {s t : T} (ne : t ≠ s) (z : Index) :
    put_l x s z t = x t := by simp [put_l,ne]

theoremₛ commute_l (x : T → Index) {s t : T} (ne : t ≠ s) (y z : Index) :
    put_l (put_l x t y) s z = put_l (put_l x s z) t y := by
  funext i
  by_cases e : i = s
  · subst i
    simp [put_l,Ne.symm ne]
  · by_cases a : i = t
    · subst i
      simp [put_l,ne]
    · simp [put_l,e,a]

/-- 第 t 族的边缘超滤正确，且其他坐标可以作参数。只要检验不读第 i 行的
第二、三项，就不能通过检验把这两项分开。 -/
structure Marginal_l (U : Filter Nat) (D : Filter (T → Index)) (t : T) : Prop where
  law : ∀ P : Index → Prop, D.sets (fun x => P (x t)) ↔ (measure_l U).sets P
  shadow : ∀ i (P : (T → Index) → Nat → Prop),
    (∀ x n y z, Agree_l (fun j => j ≠ i) y z →
      ∀ v, P (put_l x t (n,y)) v ↔ P (put_l x t (n,z)) v) →
    (D.sets (fun x => P x ((x t).2 i).2.1) ↔ D.sets (fun x => P x ((x t).2 i).2.2))

private noncomputable def insert_l (U : Filter Nat) (t : T) (D : Filter (T → Index)) :=
  bind_l (measure_l U) fun z => bind_l D fun x => Filter.point_l (put_l x t z)

private theorem insert_iff_l (t : T) (P : (T → Index) → Prop) :
    (insert_l U t D).sets P ↔ (measure_l U).sets (fun z => D.sets (fun x => P (put_l x t z))) :=
  (measure_l U).pointwise_l fun _ => D.pointwise_l fun _ => Filter.point_mem_l _ _

private theorem insert_here_l (u : U.IsUltrafilter) (d : D.IsUltrafilter) (t : T) :
    Marginal_l U (insert_l U t D) t := by
  constructor
  · intro P
    rw [insert_iff_l]
    simp only [here_l,D.const_iff_l d.1]
  · intro i P ind
    rw [insert_iff_l,insert_iff_l]
    simp only [here_l]
    let f (z : Index) (v : Nat) := D.sets fun x => P (put_l x t z) v
    have small : Uses_l (fun j => j ≠ i) f := by
      intro n x y h
      exact funext fun v => propext (D.pointwise_l fun z => ind z n x y h v)
    exact shadow_l u small (i := i) (fun ne => ne rfl) (fun p v => p v)

private theorem insert_away_l (u : U.IsUltrafilter) {s t : T} (ne : t ≠ s) (m : Marginal_l U D t) :
    Marginal_l U (insert_l U s D) t := by
  constructor
  · intro P
    rw [insert_iff_l]
    simp only [away_l _ ne,m.law,(measure_l U).const_iff_l (ultra_l u).1]
  · intro i P ind
    rw [insert_iff_l,insert_iff_l]
    simp only [away_l _ ne]
    apply (measure_l U).pointwise_l
    intro z
    apply m.shadow i (fun x => P (put_l x s z))
    intro x n y w ag v
    rw [commute_l _ ne,commute_l _ ne]
    exact ind _ _ _ _ ag v

private noncomputable def finite_l (U : Filter Nat) : List T → Filter (T → Index)
  | [] => Filter.point_l (fun _ => (0,fun _ => (0,0,0)))
  | s::l => insert_l U s (finite_l U l)

private theorem finite_ultra_l (u : U.IsUltrafilter) (l : List T) :
    (finite_l U l).IsUltrafilter := by
  induction l with
  | nil => exact Filter.point_ultra_l _
  | cons s l ih =>
    exact bind_ultra_l (ultra_l u) fun _ => bind_ultra_l ih fun _ => Filter.point_ultra_l _

private theorem finite_marginal_l (u : U.IsUltrafilter) {t : T} {l : List T} (m : t ∈ l) :
    Marginal_l U (finite_l U l) t := by
  induction l with
  | nil => exact (List.not_mem_nil m).elim
  | cons s l ih =>
    rw [finite_l]
    by_cases e : t = s
    · subst t
      exact insert_here_l u (finite_ultra_l u l) _
    · exact insert_away_l u e (ih ((List.mem_cons.mp m).resolve_left e))

theoremₛ fine_ultrafilter_l (T : Type) :
    ∃ V : Filter (List T), V.IsUltrafilter ∧ ∀ t, V.sets (fun l => t ∈ l) := by
  let F : Filter (List T) := {
    sets := fun P => ∃ s : List T, ∀ t : List T, (∀ i, i ∈ s → i ∈ t) → P t
    univ_mem := ⟨[],fun _ _ => trivial⟩
    upward := fun {_ _} ⟨s,h⟩ le => ⟨s,fun t sub => le (h t sub)⟩
    inter_mem := fun {_ _} ⟨s,h⟩ ⟨t,g⟩ => ⟨s++t,fun w e =>
      ⟨h _ (fun i v => e i (List.mem_append.mpr (Or.inl v))),
       g _ (fun i v => e i (List.mem_append.mpr (Or.inr v)))⟩⟩ }
  have proper : F.Proper := fun ⟨s,h⟩ => h s (fun _ p => p)
  obtain ⟨V,u,ext⟩ := Filter.tarski_filter_extension_l F proper
  exact ⟨V,u,fun t => ext _ ⟨[t],fun _ e => e t (by simp)⟩⟩

/-- 存在同一个超滤，任意指定的一族都保留全部边缘律以及带外参数的第三列检验。 -/
theoremₛ joint_filter_l (T : Type) (u : U.IsUltrafilter) :
    ∃ D : Filter (T → Index), D.IsUltrafilter ∧ ∀ t, Marginal_l U D t := by
  obtain ⟨V,v,fine⟩ := fine_ultrafilter_l T
  refine ⟨bind_l V (finite_l U),bind_ultra_l v (finite_ultra_l u),fun t => ⟨?_,?_⟩⟩
  · intro P
    refine Iff.trans (V.congr_l (q := fun _ => (measure_l U).sets P) ?_) (V.const_iff_l v.1 _)
    exact V.upward (fine t) (fun _ m => (finite_marginal_l u m).law _)
  · intro i P ind
    apply V.congr_l
    exact V.upward (fine t) (fun _ m => (finite_marginal_l u m).shadow i P ind)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace.Columns
