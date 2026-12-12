import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramBuild

/-! # 有界源码的内部编译

编译有限变量上的成员、等号和谓词。每次追加程序同时保留旧行和旧的有界标记。
新量词只改动一个新编号的坐标，原参数和界变量的值保持不变。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

inductive Sb_src : Nat → Type where
  | top {d} : Sb_src d
  | eq {d} (i j : Fin d) : Sb_src d
  | mem {d} (i j : Fin d) : Sb_src d
  | pred {d} (i : Fin d) : Sb_src d
  | neg {d} (p : Sb_src d) : Sb_src d
  | nor {d} (p q : Sb_src d) : Sb_src d
  | ex {d} (i : Fin d) (p : Sb_src (d+1)) : Sb_src d

def Sb_src.read (A : M.Domain) : {d : Nat} → Sb_src d → (Fin d → M.Domain) → Prop
  | _, .top, _ => True
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => M.mem (v i) (v j)
  | _, .pred i, v => M.mem (v i) A
  | _, .neg p, v => ¬ p.read A v
  | _, .nor p q, v => ¬ (p.read A v ∨ q.read A v)
  | _, .ex i p, v => ∃ x, M.mem x (v i) ∧ p.read A (Fin.cases x v)

namespace Sb_src
def conj {d} (p q : Sb_src d) : Sb_src d := .nor (.neg p) (.neg q)
def disj {d} (p q : Sb_src d) : Sb_src d := .neg (.nor p q)
def imp {d} (p q : Sb_src d) : Sb_src d := (neg p).disj q
def iff {d} (p q : Sb_src d) : Sb_src d := (p.imp q).conj (q.imp p)
def all {d} (i : Fin d) (p : Sb_src (d+1)) : Sb_src d := .neg (.ex i (.neg p))

theorem conj_read_l {d} (p q : Sb_src d) (A : M.Domain) (v : Fin d → M.Domain) :
    (p.conj q).read A v ↔ p.read A v ∧ q.read A v := by
  classical
  simp only [conj, read, not_or, Classical.not_not]

theorem disj_read_l {d} (p q : Sb_src d) (A : M.Domain) (v : Fin d → M.Domain) :
    (p.disj q).read A v ↔ p.read A v ∨ q.read A v := Classical.not_not

theorem imp_read_l {d} (p q : Sb_src d) (A : M.Domain) (v : Fin d → M.Domain) :
    (p.imp q).read A v ↔ (p.read A v → q.read A v) := by
  classical
  rw [imp, disj_read_l, read]
  exact ⟨fun h hp => h.elim (fun hn => (hn hp).elim) id,
    fun h => (Classical.em (p.read A v)).elim (fun hp => .inr (h hp)) Or.inl⟩

theorem iff_read_l {d} (p q : Sb_src d) (A : M.Domain) (v : Fin d → M.Domain) :
    (p.iff q).read A v ↔ (p.read A v ↔ q.read A v) := by
  rw [iff, conj_read_l, imp_read_l, imp_read_l]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem all_read_l {d} (i : Fin d) (p : Sb_src (d+1)) (A : M.Domain) (v : Fin d → M.Domain) :
    (all i p).read A v ↔ ∀ x, M.mem x (v i) → p.read A (Fin.cases x v) := by
  classical
  simp only [all, read, not_exists, not_and, Classical.not_not]
end Sb_src

def Sb_compile_d {d} (ω n F r : M.Domain) (v : Fin d → M.Domain) (p : Sb_src d) : Prop :=
  ∀ {c X A R E f}, Spred_d I c X A R → M.TransitiveSet X → M.IsFunctionSpace I E ω X →
    M.mem f E → ∀ y : Fin d → M.Domain, (∀ i, M.PairMember I (v i) (y i) f) →
    (Ssat_d I X R E F n r f ↔ p.read A y)

/-- 对任意已有程序追加一个有界源码，真值等价对全部传递谓词结构成立。 -/
theorem sb_src_build_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) {d}
    (p : Sb_src d) {σ n F T} (v : Fin d → M.Domain) (hσ : M.mem σ ω)
    (hv : ∀ i, M.mem (v i) σ) (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem r U ∧ Sb_compile_d I ω m G r v p := by
  let K := ZF.modelsKP Z
  induction p generalizing σ n F T with
  | top =>
    obtain_dep ⟨m, G, U, g, hU, sub, hn, e⟩ := sb_atom_build_l I Z hw hF hT 1 (by decide) hσ hσ
    refine ⟨m, G, n, U, g, hU, sub, hn, fun {c X A R E f} _ _ hE hf _ _ => ?_⟩
    obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E G g.program.2.1.1
    obtain_dep ⟨x, _, hx⟩ := ((hE f).mp hf).2.2 σ hσ
    exact (sb_at_eq_l I Z g.program hH e hE hf hx hx).trans ⟨fun _ => trivial, fun _ => rfl⟩
  | eq i j =>
    obtain_dep ⟨m, G, U, g, hU, sub, hn, e⟩ := sb_atom_build_l I Z hw hF hT 1 (by decide)
      (hw.transitive K σ hσ _ (hv i)) (hw.transitive K σ hσ _ (hv j))
    refine ⟨m, G, n, U, g, hU, sub, hn, fun {c X A R E f} _ _ hE hf _ hy => ?_⟩
    obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E G g.program.2.1.1
    balance [sb_at_eq_l, (hy i), (hy j), g.program]
  | mem i j =>
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, e⟩ := sb_guard_build_l I Z hw hF hT
      (hw.transitive K σ hσ _ (hv i)) (hw.transitive K σ hσ _ (hv j))
    refine ⟨m, G, r, U, g, hU, sub, hr, fun {c X A R E f} hs _ hE hf _ hy => ?_⟩
    obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E G g.program.2.1.1
    balance [sb_guard_read_l, (hy i), (hy j), g.program]
  | pred i =>
    have hi := hw.transitive K σ hσ _ (hv i)
    obtain_dep ⟨m, G, U, g, hU, sub, hn, e⟩ := sb_atom_build_l I Z hw hF hT 0 (by decide) hi hi
    refine ⟨m, G, n, U, g, hU, sub, hn, fun {c X A R E f} hs _ hE hf y hy => ?_⟩
    obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E G g.program.2.1.1
    exact (sb_at_rel_l I Z g.program hH e hE hf (hy i) (hy i)).trans (spred_read_l I K hs (y i) (y i)).1
  | neg p ih =>
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, hp⟩ := ih v hσ hv hF hT
    obtain_dep ⟨l, H, V, b, hV, su, hm, e⟩ := sb_nor_build_l I Z hw g.program hU hr hr
    refine ⟨l, H, m, V, g.comp I b, hV, fun i hi => su i (sub i hi), hm,
      fun {c X A R E f} hs tr hE hf y hy => ?_⟩
    obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E H b.program.2.1.1
    rw [sb_at_nor_l I Z b.program hJ e hf, or_self, ← b.sat_l I Z g.program g.root X R E f, hp hs tr hE hf y hy]
    rfl
  | nor p q ih jh =>
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, hp⟩ := ih v hσ hv hF hT
    obtain_dep ⟨l, H, s, V, b, hV, su, hs, hq⟩ := jh v hσ hv g.program hU
    obtain_dep ⟨o, J, W, e, hW, sw, hl, op⟩ := sb_nor_build_l I Z hw b.program hV (su r hr) hs
    refine ⟨o, J, l, W, (g.comp I b).comp I e, hW, fun i hi => sw i (su i (sub i hi)), hl,
      fun {c X A R E f} hm tr hE hf y hy => ?_⟩
    obtain_dep ⟨K', hk⟩ := seval_exists_l I Z X R E J e.program.2.1.1
    rw [sb_at_nor_l I Z e.program hk op hf,
      ← (b.comp I e).sat_l I Z g.program g.root X R E f, ← e.sat_l I Z b.program b.root X R E f,
      hp hm tr hE hf y hy, hq hm tr hE hf y hy]
    rfl
  | ex i p ih =>
    obtain_dep ⟨τ, hτ, hτω⟩ := hw.1.2 σ hσ
    have hV : ∀ j, M.mem (Fin.cases σ v j) τ :=
      Fin.cases hτ.predecessor_mem (fun j => (hτ (v j)).mpr (.inl (hv j)))
    have ne j : v j ≠ σ := fun eq => KP.mem_irrefl_d K σ (eq ▸ hv j)
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, hp⟩ := ih (Fin.cases σ v) hτω hV hF hT
    obtain_dep ⟨l, H, s, V, b, hV, su, hs, e⟩ := sb_bex_build_l I Z hw g.program hU hr hσ
      (hw.transitive K σ hσ _ (hv i)) (ne i).symm
    refine ⟨l, H, s, V, g.comp I b, hV, fun j hj => su j (sub j hj), hs,
      fun {c X A R E f} hm tr hE hf y hy => ?_⟩
    obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z X R E H b.program.2.1.1
    have cut := tr (y i) (((hE f).mp hf).output_mem_of_pairMember (hy i))
    refine (sb_bex_read_l I Z b.program hJ e hm hE hf (hy i) cut).trans ?_
    have read {x a} (hx : M.mem x (y i)) (ha : Senv_update_d I f σ x a) :
        Ssat_d I X R E H l r a ↔ p.read A (Fin.cases x y) := by
      have par : ∀ j, M.PairMember I (Fin.cases σ v j) (Fin.cases x y j) a :=
        Fin.cases ((ha.2 σ x).mpr (.inl ⟨rfl, rfl⟩)) (fun j => (ha.2 _ _).mpr (.inr ⟨ne j, hy j⟩))
      exact (b.sat_l I Z g.program g.root X R E a).symm.trans
        (hp hm tr hE ((hE a).mpr (ha.function_l I ((hE f).mp hf) hσ (cut x hx))) _ par)
    change (∃ x a, M.mem x (y i) ∧ Senv_update_d I f σ x a ∧ _) ↔
      ∃ x, M.mem x (y i) ∧ _
    constructor
    · rintro ⟨x, a, hx, ha, sat⟩
      exact ⟨x, hx, (read hx ha).mp sat⟩
    · rintro ⟨x, hx, sat⟩
      obtain_dep ⟨a, ha, _⟩ := senv_update_exists_l I Z ((hE f).mp hf) hσ (cut x hx)
      exact ⟨x, a, hx, ha, (read hx ha).mpr sat⟩

end YesMetaZFC.SetTheory.Internal
