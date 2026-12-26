import YesMetaZFCMathlib.Selection

/-! # 子集量词中的集合谓词

模型中的 P 可以是任意集合。对未被模型表示的外部子集，存在测试返回假，全称测试返回真。
同一参数只能采用一种延拓。两者在可表示子集上由外延性保证一致。
-/
namespace YesMetaZFC.SetTheory.Shallow
open InnerModel
universe u v w
variable {M : Structure.{u}} {A B S F : M.Domain} {s : Set (Point.{u,v} A)}
    {f : Point.{u,v} A → Point.{u,w} B}

def accepts (A P : M.Domain) (s : Set (Point.{u,v} A)) : Prop := ∃ X, Reads X s ∧ M.mem X P
def testsAll (A P : M.Domain) (s : Set (Point.{u,v} A)) : Prop := ∀ X, Reads X s → M.mem X P

theorem some_subset_l (P : M.Domain) (r : Reads S s) :
    (∃ X, M.MemberSubset X S ∧ M.mem X P) ↔ ∃ t, t ⊆ s ∧ accepts A P t := by
  constructor
  · rintro ⟨X,h,e⟩
    have a := elements_l.{u,v} (fun x hx => r.sub x (h x hx))
    exact ⟨_,(a.subset_l r).mp h,X,a,e⟩
  · rintro ⟨_,h,X,a,e⟩
    exact ⟨X,(a.subset_l r).mpr h,e⟩

theorem all_subset_l (P : M.Domain) (r : Reads S s) :
    (∀ X, M.MemberSubset X S → M.mem X P) ↔ ∀ t, t ⊆ s → testsAll A P t := by
  constructor
  · exact fun h _ e X a => h X ((a.subset_l r).mpr e)
  · intro h X e
    have a := elements_l.{u,v} (fun x hx => r.sub x (e x hx))
    exact h _ ((a.subset_l r).mp e) X a

variable (k : M.Models KP) (P : M.Domain) (v₀ : Maps (kp_pair_l k) F f)

include v₀
private theorem bound_l {T} (e : Covers_d (kp_pair_l k) F S T) :
    M.MemberSubset T B := by
  obtain ⟨_,_,h⟩ := e
  intro y hy
  obtain ⟨_,_,xy⟩ := (h y).mp hy
  exact v₀.graph.output_mem_of_pairMember xy

theorem some_image_l (r : Reads S s) :
    (∃ T, Covers_d (kp_pair_l k) F S T ∧ M.mem T P) ↔
      ∃ t, t ⊆ s ∧ accepts B P (f '' t) := by
  constructor
  · rintro ⟨T,e,h⟩
    have q := elements_l.{u,w} (bound_l k v₀ e)
    obtain ⟨t,sub,a⟩ := (covers_iff_l k v₀ r q).mp e
    exact ⟨t,sub,T,a.symm ▸ q,h⟩
  · rintro ⟨t,sub,T,q,h⟩
    exact ⟨T,(covers_iff_l k v₀ r q).mpr ⟨t,sub,rfl⟩,h⟩

theorem all_image_l (r : Reads S s) :
    (∀ T, Covers_d (kp_pair_l k) F S T → M.mem T P) ↔
      ∀ t, t ⊆ s → testsAll B P (f '' t) := by
  constructor
  · exact fun h t sub T q => h T ((covers_iff_l k v₀ r q).mpr ⟨t,sub,rfl⟩)
  · intro h T e
    have q := elements_l.{u,w} (bound_l k v₀ e)
    obtain ⟨t,sub,a⟩ := (covers_iff_l k v₀ r q).mp e
    exact h t sub T (a.symm ▸ q)

theorem some_range_l : (∃ T, Covers_d (kp_pair_l k) F A T ∧ M.mem T P) ↔
    ∃ t, accepts B P (f '' t) := by
  simpa only [Set.subset_univ, true_and] using some_image_l k P v₀ (univ_l A)

theorem all_range_l : (∀ T, Covers_d (kp_pair_l k) F A T → M.mem T P) ↔
    ∀ t, testsAll B P (f '' t) := by
  simpa only [Set.subset_univ, forall_true_left] using all_image_l k P v₀ (univ_l A)

end YesMetaZFC.SetTheory.Shallow
