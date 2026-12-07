import YesMetaZFC.Model.SetTheory.Relations.NumericProgram
import YesMetaZFC.Model.SetTheory.Internal.Quotient

/-! # 固定公式的互异实际标签 -/
namespace YesMetaZFC.SetTheory.Internal
open InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Nr_formula.width_l : {n : Nat} → Nr_formula n → Nat
  | _, .bot | _, .dom _ | _, .edge _ _ => 1
  | _, .neg φ => φ.width_l+1
  | _, .bin _ φ ψ => φ.width_l+ψ.width_l+1
  | _, .ex φ => φ.width_l+2

private noncomputable def nr_layout_m (M : Structure.{u}) (g : Nat → M.Domain) :
    {n : Nat} → (φ : Nr_formula n) → Nat → Nr_trace M φ
  | _, .bot, _ | _, .dom _, _ | _, .edge _ _, _ => PUnit.unit
  | _, .neg φ, b => (g (b+1),nr_layout_m M g φ (b+1))
  | _, .bin _ φ ψ, b => ((g (b+1),nr_layout_m M g φ (b+1)),
      (g (b+1+φ.width_l),nr_layout_m M g ψ (b+1+φ.width_l)))
  | _, .ex φ, b => ((g (b+2),nr_layout_m M g φ (b+2)),g (b+1))

private theorem nr_layout_tags_l (g : Nat → M.Domain) {n} (φ : Nr_formula n) (b : Nat) :
    nr_tags_l M φ (g b) (nr_layout_m M g φ b) = (List.range' b φ.width_l).map g := by
  induction φ generalizing b with
  | bot | dom | edge => rfl
  | neg φ ih =>
    simp only [nr_layout_m,nr_tags_l,ih,Nr_formula.width_l,List.range'_succ,List.map_cons]
  | bin _ φ ψ ih jh =>
    simp only [nr_layout_m,nr_tags_l,ih,jh,Nr_formula.width_l,List.range'_succ,List.map_cons]
    rw [← List.map_append,List.range'_append_1]
  | ex φ ih =>
    simp only [nr_layout_m,nr_tags_l,ih,Nr_formula.width_l,
      show φ.width_l+2 = φ.width_l+1+1 from rfl,List.range'_succ,List.map_cons]

/-- 两个原子列、全部子式和证人列，以及指定数量的附加列使用互异的内部自然数。 -/
theorem nr_layout_exists_l (ext : Extensional M) {ω : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    {n} (φ : Nr_formula n) (m : Nat) :
    ∃ (dt rt t : M.Domain) (c : Nr_trace M φ) (extra : List M.Domain), extra.length = m ∧
      (dt :: rt :: (nr_tags_l M φ t c ++ extra)).Nodup ∧
      ∀ s ∈ dt :: rt :: (nr_tags_l M φ t c ++ extra), M.mem s ω := by
  have numbers (k : Nat) : ∃ x, M.mem x ω ∧ Num_d k x := by
    induction k with
    | zero =>
      obtain_dep ⟨z,hz,zw⟩ := hw.1.1
      exact ⟨z,zw,hz⟩
    | succ k ih =>
      obtain_dep ⟨x,xw,hx⟩ := ih
      obtain_dep ⟨y,sy,yw⟩ := hw.1.2 x xw
      exact ⟨y,yw,x,hx,sy⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice numbers
  have inj : Function.Injective g := by
    intro a b eq
    rcases Nat.lt_trichotomy a b with lt | e | gt
    · have m := num_lt_l ext (hg a).2 (hg b).2 lt
      exact (ord.wellOrder.linear.irrefl _ (hg a).1 (eq.symm ▸ m)).elim
    · exact e
    · have m := num_lt_l ext (hg b).2 (hg a).2 gt
      exact (ord.wellOrder.linear.irrefl _ (hg b).1 (eq ▸ m)).elim
  refine_pack ⟨g 0,g 1,g 2,nr_layout_m M g φ 2,(List.range' (2+φ.width_l) m).map g,by simp,?_⟩
  rw [nr_layout_tags_l]
  rw [← List.map_append,List.range'_append_1]
  change ((List.range' 0 ((φ.width_l+m)+2)).map g).Nodup ∧
    ∀ s ∈ (List.range' 0 ((φ.width_l+m)+2)).map g, M.mem s ω
  constructor
  · rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range' 1).imp (fun h eq => h (inj eq))
  · intro s hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact (hg i).1

end YesMetaZFC.SetTheory.Internal
