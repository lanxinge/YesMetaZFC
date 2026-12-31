import YesMetaZFC.Model.Forcing.Applications.Laver.Tree

/-! # 锥与完整前缀树的对应

论文用子树包含给出加强。补回树干的前缀以后，不能凭空让一棵
分裂树在一条单枝上提前分裂。由此得到加强关系的双向保持。
-/

namespace YesMetaZFC.Model.Forcing.Laver
variable {I : Ideal}

/-- 直接按全体有限序列上的前缀树陈述条件。 -/
structure Presentation (I : Ideal) where
  stem : Node
  mem : Node → Prop
  root : mem stem
  comparable : ∀ {t}, mem t → t <+: stem ∨ stem <+: t
  closed : ∀ {s t}, mem t → s <+: t → mem s
  split : ∀ {t}, mem t → stem <+: t → I.Pos (fun k => mem (t ++ [k]))

def Presentation.cone (P : Presentation I) : Tree I where
  stem := P.stem
  mem t := P.mem t ∧ P.stem <+: t
  root := ⟨P.root, List.prefix_refl _⟩
  above h := h.2
  closed h a b := ⟨P.closed h.1 b, a⟩
  split h := (P.split h.1 h.2).up fun _ a => ⟨a, h.2.trans (List.prefix_append _ _)⟩

def Tree.present (T : Tree I) : Presentation I where
  stem := T.stem
  mem t := t <+: T.stem ∨ T.mem t
  root := Or.inr T.root
  comparable h := h.imp_right T.above
  closed := by
    intro s t h g
    rcases h with e|m
    · exact Or.inl (g.trans e)
    rcases List.prefix_or_prefix_of_prefix g (T.above m) with a|a
    · exact Or.inl a
    · exact Or.inr (T.closed m a g)
  split := by
    intro t m h
    have a : T.mem t := m.elim (fun e => h.eq_of_length_le e.length_le ▸ T.root) id
    exact (T.split a).up fun _ g => Or.inr g

theoremₛ Presentation.cone_present_l (P : Presentation I) : P.cone.present = P := by
  have e : P.cone.present.mem = P.mem := by
    funext t
    apply propext
    constructor
    · rintro (g | ⟨m, _⟩)
      · exact P.closed P.root g
      · exact m
    · intro m
      exact (P.comparable m).imp_right fun g => ⟨m, g⟩
  have ext (A B : Presentation I) (s : A.stem = B.stem) (m : A.mem = B.mem) : A = B := by
    cases A; cases B; congr
  exact ext _ _ rfl e

theoremₛ Tree.present_cone_l (T : Tree I) : T.present.cone = T := by
  have e : T.present.cone.mem = T.mem := by
    funext t
    apply propext
    constructor
    · rintro ⟨g|m, h⟩
      · exact h.eq_of_length_le g.length_le ▸ T.root
      · exact m
    · exact fun m => ⟨Or.inr m, T.above m⟩
  have ext (A B : Tree I) (s : A.stem = B.stem) (m : A.mem = B.mem) : A = B := by
    cases A; cases B; congr
  exact ext _ _ rfl e

theoremₛ Presentation.stem_mono_l {P Q : Presentation I}
    (inc : ∀ t, P.mem t → Q.mem t) : Q.stem <+: P.stem := by
  rcases Q.comparable (inc _ P.root) with e|g
  · by_cases eq : Q.stem = P.stem
    · rw [eq]; exact List.prefix_refl _
    obtain ⟨k, h⟩ := first_l e eq
    obtain ⟨j, m, ne⟩ := (P.split P.root (List.prefix_refl _)).other k
    apply False.elim
    apply ne
    rcases Q.comparable (inc _ m) with u|u
    · exact child_unique_l u h
    · exact child_unique_l (List.prefix_refl _) (h.trans u)
  · exact g

theoremₛ Presentation.cone_sub_iff_l (P Q : Presentation I) :
    P.cone.Sub Q.cone ↔ ∀ t, P.mem t → Q.mem t := by
  constructor
  · intro h t m
    rcases P.comparable m with g|g
    · exact Q.closed (h P.cone.root).1 g
    · exact (h (s := t) ⟨m, g⟩).1
  · intro h t m
    exact ⟨h t m.1, (stem_mono_l h).trans m.2⟩

end YesMetaZFC.Model.Forcing.Laver
