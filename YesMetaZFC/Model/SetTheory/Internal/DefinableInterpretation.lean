import YesMetaZFC.Model.SetTheory.Internal.DefinableRelation

/-! # 在可定义的成员图上解释一阶公式

名字允许重复。外延等同先展开为有相同成员，量词只需命名关系的双侧满射性。
-/

namespace YesMetaZFC.SetTheory.Internal.Idf_base_m
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  (Z : M.Models ZF) (b : Idf_base_m I) {d : Nat}
include Z

theoremₛ true_l : b.defines (fun _ : Fin d → M.Domain => True) := by
  intro n F old s v ok
  obtain_dep ⟨m,G,add,eq⟩ := sfm_eq_l I Z b.omega old.program b.left b.left
  refine ⟨m,G,n,add,fun f fe _ _ => ?_⟩
  obtain_dep ⟨x,_,ix⟩ := ((b.space f).mp fe).2.2 b.i b.left
  exact (eq _ _ _ f x x b.space fe ix ix).trans (iff_true_intro rfl)

variable {N : Structure.{v}} {b} {R : M.Domain → M.Domain → Prop}
  (read : b.reads R) (name : M.Domain → N.Domain → Prop)
  (total : ∀ x, M.mem x b.X → ∃ y, name x y)
  (onto : ∀ y, ∃ x, M.mem x b.X ∧ name x y)
  (edge : ∀ ⦃x y u v⦄, name x u → name y v → (R x y ↔ N.mem u v))
include read total onto edge

private theoremₛ interpret_core_l (φ : Formula 0 d) (cl : φ.FreeClosed) :
    ∃ P, b.defines P ∧ ∀ (x : Fin d → M.Domain) (ρ : Env N d), (∀ i, name (x i) (ρ.bound i)) →
      (P x ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ) := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at cl
  case truth => exact ⟨_,b.true_l Z,fun _ _ _ => Iff.rfl⟩
  case falsum => exact ⟨_,(b.true_l Z).neg_l Z,fun _ _ _ => ⟨fun h => h trivial,False.elim⟩⟩
  case mem s t =>
    cases s with
    | free => cases cl.1
    | bound i =>
      cases t with
      | free => cases cl.2
      | bound j => exact ⟨_,read.call_l Z i j,fun _ _ h => edge (h i) (h j)⟩
  case atom _ h _ => exact (Nat.lt_irrefl 0 (show 0 < 0 from h)).elim
  case neg _ ih =>
    obtain_dep ⟨_,p,hp⟩ := ih cl
    exact ⟨_,p.neg_l Z,fun x ρ h => not_congr (hp x ρ h)⟩
  case conj _ _ ih jh =>
    obtain_dep ⟨_,p,hp⟩ := ih cl.1
    obtain_dep ⟨_,q,hq⟩ := jh cl.2
    exact ⟨_,p.and_l Z q,fun x ρ h => and_congr (hp x ρ h) (hq x ρ h)⟩
  case disj _ _ ih jh =>
    obtain_dep ⟨_,p,hp⟩ := ih cl.1
    obtain_dep ⟨_,q,hq⟩ := jh cl.2
    exact ⟨_,p.or_l Z q,fun x ρ h => or_congr (hp x ρ h) (hq x ρ h)⟩
  case imp _ _ ih jh =>
    obtain_dep ⟨_,p,hp⟩ := ih cl.1
    obtain_dep ⟨_,q,hq⟩ := jh cl.2
    exact ⟨_,p.imp_l Z q,fun x ρ h => imp_congr (hp x ρ h) (hq x ρ h)⟩
  case iff _ _ ih jh =>
    obtain_dep ⟨_,p,hp⟩ := ih cl.1
    obtain_dep ⟨_,q,hq⟩ := jh cl.2
    exact ⟨_,p.iff_l Z q,fun x ρ h => iff_congr (hp x ρ h) (hq x ρ h)⟩
  case existsE _ ih =>
    obtain_dep ⟨_,p,hp⟩ := ih cl
    refine ⟨_,p.ex_l Z,fun x ρ h => ⟨?_,?_⟩⟩
    · rintro ⟨z,zx,val⟩
      obtain_dep ⟨y,zy⟩ := total z zx
      exact ⟨y,(hp (Fin.cases z x) (ρ.push y) (Fin.cases zy h)).mp val⟩
    · rintro ⟨y,hy⟩
      obtain_dep ⟨z,zx,zy⟩ := onto y
      exact ⟨z,zx,(hp (Fin.cases z x) (ρ.push y) (Fin.cases zy h)).mpr hy⟩
  case forallE _ ih =>
    obtain_dep ⟨_,p,hp⟩ := ih cl
    refine ⟨_,p.all_l Z,fun x ρ h => ⟨?_,?_⟩⟩
    · intro all y
      obtain_dep ⟨z,zx,zy⟩ := onto y
      exact (hp (Fin.cases z x) (ρ.push y) (Fin.cases zy h)).mp (all z zx)
    · intro all z zx
      obtain_dep ⟨y,zy⟩ := total z zx
      exact (hp (Fin.cases z x) (ρ.push y) (Fin.cases zy h)).mpr (all y)

/-- 任一固定的一阶读法可编译到内部程序上。被调用的原子关系可以由非标准长的程序给出。 -/
theoremₛ interpret_l (φ : Formula 1 d) (cl : φ.FreeClosed) :
    ∃ P, b.defines P ∧ ∀ (x : Fin d → M.Domain) (ρ : Env N d), (∀ i, name (x i) (ρ.bound i)) →
      (P x ↔ Formula.satisfies ρ φ) := by
  obtain_dep ⟨P,p,val⟩ := interpret_core_l Z read name total onto edge (source_core_l φ) (source_core_closed_l _ cl)
  exact ⟨P,p,fun x ρ h => (val x ρ h).trans (source_core_sat_l φ ρ)⟩

end YesMetaZFC.SetTheory.Internal.Idf_base_m
