import YesMetaZFC.Model.SetTheory.Relations.NumericProgram
import YesMetaZFC.Model.SetTheory.Relations.NumericColumnPack

/-! # 逐子式证书的实际列及其同表读数 -/
namespace YesMetaZFC.SetTheory.Internal
open InnerModel
universe u
variable {M : Structure.{u}}

noncomputable abbrev Nr_bits_read_d (A k f one X t T : M.Domain) : Prop :=
  ∀ p, M.mem p X → (Nr_tag_value_d A k f t p one ↔ M.mem p T)

noncomputable def nr_stores_d (A k f one : M.Domain) (X : Nat → M.Domain) :
    {n : Nat} → (φ : Nr_formula n) → M.Domain → Nr_trace M φ → M.Domain → Nr_trace M φ → Prop
  | n, .bot, t, _, T, _ | n, .dom _, t, _, T, _ | n, .edge _ _, t, _, T, _ => Nr_bits_read_d A k f one (X n) t T
  | n, .neg φ, t, l, T, c =>
      Nr_bits_read_d A k f one (X n) t T ∧ nr_stores_d A k f one X φ l.1 l.2 c.1 c.2
  | n, .bin _ φ ψ, t, l, T, c =>
      Nr_bits_read_d A k f one (X n) t T ∧ nr_stores_d A k f one X φ l.1.1 l.1.2 c.1.1 c.1.2 ∧
        nr_stores_d A k f one X ψ l.2.1 l.2.2 c.2.1 c.2.2
  | n, .ex φ, t, l, T, c =>
      Nr_bits_read_d A k f one (X n) t T ∧ nr_stores_d A k f one X φ l.1.1 l.1.2 c.1.1 c.1.2 ∧
        ∀ p, M.mem p (X n) → ∀ x, (Nr_tag_value_d A k f l.2 p x ↔ Rd_entry_d p x c.2)

noncomputable abbrev Nr_columns_read_d (A k f : M.Domain) (cs : List (Nr_column M)) : Prop :=
  ∀ c ∈ cs, ∀ p, M.mem p c.source → ∀ x, (Nr_tag_value_d A k f c.tag p x ↔ Rd_entry_d p x c.graph)

/-- 由原证书构造有限实际列族。各列来源是旧赋值域，标签恰好是编译器使用的标签。 -/
theorem nr_trace_columns_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z one A k : M.Domain} {X Y : Nat → M.Domain}
    (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one) (grid : Nr_grid_d ω X Y)
    {n} (φ : Nr_formula n) (t : M.Domain) (l : Nr_trace M φ) (T : M.Domain) (c : Nr_trace M φ)
    {D R : M.Domain} (check : c.check_d ω D R X φ T) :
    ∃ cs : List (Nr_column M), cs.map Nr_column.tag = nr_tags_l M φ t l ∧
      (∀ a ∈ cs, Fn0_d a.source ω a.graph) ∧
      (∀ a ∈ cs, ∃ j, j ≤ n + φ.height_l ∧ a.source = X j) ∧
      ∀ f, Nr_columns_read_d A k f cs → nr_stores_d A k f one X φ t l T c := by
  induction φ generalizing t T with
  | @bot n | @dom n _ | @edge n _ _ =>
    obtain_dep ⟨G,g,h⟩ := nr_bit_values_l (T := T) ext sep pair zw ow ne (grid.witness n)
    let a : Nr_column M := ⟨t,X n,G⟩
    refine ⟨[a],rfl,?_,?_,?_⟩
    · intro b hb
      have eq := List.mem_singleton.mp hb
      exact eq.symm ▸ g
    · intro b hb
      have eq := List.mem_singleton.mp hb
      exact ⟨n,Nat.le_add_right ..,congrArg Nr_column.source eq⟩
    · intro f read p hp
      exact (read a (.head _) p hp one).trans (h p hp)
  | @neg n φ ih =>
    obtain_dep ⟨s,l⟩ := l
    obtain_dep ⟨U,c⟩ := c
    obtain_dep ⟨cs,hs,fn,dom,tail⟩ := ih s l U c check.1
    obtain_dep ⟨G,g,h⟩ := nr_bit_values_l (T := T) ext sep pair zw ow ne (grid.witness n)
    let a : Nr_column M := ⟨t,X n,G⟩
    refine ⟨a::cs,congrArg (List.cons t) hs,?_,?_,?_⟩
    · intro b hb
      exact (List.mem_cons.mp hb).elim (fun eq => eq.symm ▸ g) (fn b)
    · intro b hb
      exact (List.mem_cons.mp hb).elim (fun eq => ⟨n,Nat.le_add_right ..,congrArg Nr_column.source eq⟩) (dom b)
    · intro f read
      exact ⟨fun p hp => (read a (.head _) p hp one).trans (h p hp),
        tail f (fun b hb => read b (.tail _ hb))⟩
  | @bin n op φ ψ ih jh =>
    obtain_dep ⟨⟨s,l⟩,⟨v,m⟩⟩ := l
    obtain_dep ⟨⟨U,c⟩,⟨V,e⟩⟩ := c
    obtain_dep ⟨cs,hs,fn,dom,tail⟩ := ih s l U c check.1
    obtain_dep ⟨ds,hd,gm,cod,tails⟩ := jh v m V e check.2.1
    obtain_dep ⟨G,g,h⟩ := nr_bit_values_l (T := T) ext sep pair zw ow ne (grid.witness n)
    let a : Nr_column M := ⟨t,X n,G⟩
    refine ⟨a::(cs++ds),?_,?_,?_,?_⟩
    · simp only [List.map_cons,List.map_append,hs,hd,nr_tags_l]
      rfl
    · intro b hb
      rcases List.mem_cons.mp hb with eq | hb
      · exact eq.symm ▸ g
      · exact (List.mem_append.mp hb).elim (fn b) (gm b)
    · intro b hb
      rcases List.mem_cons.mp hb with eq | hb
      · exact ⟨n,Nat.le_add_right ..,congrArg Nr_column.source eq⟩
      · rcases List.mem_append.mp hb with h | h
        · obtain_dep ⟨j,jd,eq⟩ := dom b h
          exact ⟨j,Nat.le_trans jd (Nat.add_le_add_left (Nat.le_max_left ..) n),eq⟩
        · obtain_dep ⟨j,jd,eq⟩ := cod b h
          exact ⟨j,Nat.le_trans jd (Nat.add_le_add_left (Nat.le_max_right ..) n),eq⟩
    · intro f read
      exact ⟨fun p hp => (read a (.head _) p hp one).trans (h p hp),
        tail f (fun b hb => read b (.tail _ (List.mem_append_left _ hb))),
        tails f (fun b hb => read b (.tail _ (List.mem_append_right _ hb)))⟩
  | @ex n φ ih =>
    obtain_dep ⟨⟨s,l⟩,w⟩ := l
    obtain_dep ⟨⟨U,c⟩,W⟩ := c
    obtain_dep ⟨cs,hs,fn,dom,tail⟩ := ih s l U c check.1
    obtain_dep ⟨G,g,h⟩ := nr_bit_values_l (T := T) ext sep pair zw ow ne (grid.witness n)
    let a : Nr_column M := ⟨t,X n,G⟩
    let b : Nr_column M := ⟨w,X n,W⟩
    refine ⟨a::b::cs,congrArg (fun x => t::w::x) hs,?_,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with eq | hd
      · exact eq.symm ▸ g
      · exact (List.mem_cons.mp hd).elim (fun eq => eq.symm ▸ check.2.1) (fn d)
    · intro d hd
      rcases List.mem_cons.mp hd with eq | hd
      · exact ⟨n,Nat.le_add_right ..,congrArg Nr_column.source eq⟩
      · rcases List.mem_cons.mp hd with eq | hd
        · exact ⟨n,Nat.le_add_right ..,congrArg Nr_column.source eq⟩
        · obtain_dep ⟨j,jd,eq⟩ := dom d hd
          exact ⟨j,by simp only [Nr_formula.height_l]; omega,eq⟩
    · intro f read
      exact ⟨fun p hp => (read a (.head _) p hp one).trans (h p hp),
        tail f (fun d hd => read d (.tail _ (.tail _ hd))),read b (.tail _ (.head _))⟩

end YesMetaZFC.SetTheory.Internal
