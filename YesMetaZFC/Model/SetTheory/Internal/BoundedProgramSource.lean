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

theoremₛ conj_read_l {d} (p q : Sb_src d) (A : M.Domain) (v : Fin d → M.Domain) :
    (p.conj q).read A v ↔ p.read A v ∧ q.read A v := by
  classical
  simp only [conj, read, not_or, Classical.not_not]

theoremₛ disj_read_l .. (p q A v) :
    (p.disj q).read A v ↔ p.read A v ∨ q.read A v := Classical.not_not

theoremₛ imp_read_l .. (p q A v) :
    (p.imp q).read A v ↔ (p.read A v → q.read A v) := by
  classical
  rw [imp, disj_read_l, read]
  exact ⟨fun h hp => h.elim (fun hn => (hn hp).elim) id,
    fun h => (Classical.em (p.read A v)).elim (fun hp => .inr (h hp)) Or.inl⟩

theoremₛ iff_read_l .. (p q A v) :
    (p.iff q).read A v ↔ (p.read A v ↔ q.read A v) := by
  rw [iff, conj_read_l, imp_read_l, imp_read_l]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theoremₛ all_read_l .. (i : Fin d) (p : Sb_src (d+1)) (A v) :
    (all i p).read A v ↔ ∀ x, M.mem x (v i) → p.read A (Fin.cases x v) := by
  classical
  simp only [all, read, not_exists, not_and, Classical.not_not]
end Sb_src

/-- 在实际程序中核对固定有界源码的各条指令。存在量词的新槽必须避开所有实参。 -/
def Sb_code_d (F : M.Domain) : {d : Nat} → Sb_src d → (Fin d → M.Domain) → M.Domain → Prop
  | _, .top, _, r => ∃ i, Sb_at_d I 1 F r i i
  | _, .eq i j, v, r => Sb_at_d I 1 F r (v i) (v j)
  | _, .mem i j, v, r => Sb_guard_d I F r (v i) (v j)
  | _, .pred i, v, r => Sb_at_d I 0 F r (v i) (v i)
  | _, .neg p, v, r => ∃ a, Sb_at_d I 2 F r a a ∧ Sb_code_d F p v a
  | _, .nor p q, v, r => ∃ a b, Sb_at_d I 2 F r a b ∧ Sb_code_d F p v a ∧ Sb_code_d F q v b
  | _, .ex i p, v, r => ∃ t a, (∀ j, v j ≠ t) ∧ Sb_bex_d I F r t (v i) a ∧
      Sb_code_d F p (Fin.cases t v) a

theoremₛ Sb_code_d.extend_l {ω n F m G r s} {d} {p : Sb_src d} {v}
    (h : Sb_code_d I F p v r) (g : Sbuild_d I ω n F m G s) : Sb_code_d I G p v r := by
  induction p generalizing r with
  | top =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,a.extend_l I g⟩
  | eq i j => exact Sb_at_d.extend_l I h g
  | mem i j => exact Sb_guard_d.extend_l I h g
  | pred i => exact Sb_at_d.extend_l I h g
  | neg p ih =>
    obtain ⟨a,op,hp⟩ := h
    exact ⟨a,op.extend_l I g,ih hp⟩
  | nor p q ih jh =>
    obtain ⟨a,b,op,hp,hq⟩ := h
    exact ⟨a,b,op.extend_l I g,ih hp,jh hq⟩
  | ex i p ih =>
    obtain ⟨t,a,ne,op,hp⟩ := h
    exact ⟨t,a,ne,op.extend_l I g,ih hp⟩

/-- 语法核验只需一次，真值结论适用于所有传递的单谓词结构。 -/
theoremₛ Sb_code_d.read_l (Z : M.Models ZF) {ω n F r} {d} {p : Sb_src d} {v}
    (h : Sb_code_d I F p v r) (hF : Sfm_d I ω n F)
    {c X A R E f} (hs : Spred_d I c X A R) (tr : M.TransitiveSet X)
    (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E) (y : Fin d → M.Domain)
    (hy : ∀ i, M.PairMember I (v i) (y i) f) :
    Ssat_d I X R E F n r f ↔ p.read A y := by
  let K := ZF.modelsKP Z
  obtain ⟨H,hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  induction p generalizing r f with
  | top =>
    obtain ⟨i,op⟩ := h
    obtain_dep ⟨x,_,ix⟩ := ((hE f).mp hf).2.2 i (op.refs_l I K hF).1
    exact (sb_at_eq_l I Z hF hH op hE hf ix ix).trans ⟨fun _ => trivial,fun _ => rfl⟩
  | eq i j => exact sb_at_eq_l I Z hF hH h hE hf (hy i) (hy j)
  | mem i j => exact sb_guard_read_l I Z hF hH h hs hE hf (hy i) (hy j)
  | pred i =>
    exact (sb_at_rel_l I Z hF hH h hE hf (hy i) (hy i)).trans (spred_read_l I K hs (y i) (y i)).1
  | neg p ih =>
    obtain ⟨a,op,hp⟩ := h
    rw [sb_at_nor_l I Z hF hH op hf,or_self]
    exact not_congr (ih hp hf y hy)
  | nor p q ih jh =>
    obtain ⟨a,b,op,hp,hq⟩ := h
    exact (sb_at_nor_l I Z hF hH op hf).trans
      (not_congr (or_congr (ih hp hf y hy) (jh hq hf y hy)))
  | ex i p ih =>
    obtain ⟨t,q,ne,op,body⟩ := h
    have tw := (op.vars_l I K hF).1
    have cut := tr (y i) (((hE f).mp hf).output_mem_of_pairMember (hy i))
    refine (sb_bex_read_l I Z hF hH op hs hE hf (hy i) cut).trans ?_
    have read {x a} (hx : M.mem x (y i)) (ha : Senv_update_d I f t x a) :
        Ssat_d I X R E F n q a ↔ p.read A (Fin.cases x y) := by
      have par : ∀ j, M.PairMember I (Fin.cases t v j) (Fin.cases x y j) a :=
        Fin.cases ((ha.2 t x).mpr (.inl ⟨rfl,rfl⟩)) (fun j => (ha.2 _ _).mpr (.inr ⟨ne j,hy j⟩))
      exact ih body ((hE a).mpr (ha.function_l I ((hE f).mp hf) tw (cut x hx))) _ par
    change (∃ x a, M.mem x (y i) ∧ Senv_update_d I f t x a ∧ _) ↔ ∃ x, M.mem x (y i) ∧ _
    constructor
    · chaseₛ
    · rintro ⟨x,hx,sat⟩
      obtain_dep ⟨a,ha,_⟩ := senv_update_exists_l I Z ((hE f).mp hf) tw (cut x hx)
      exact ⟨x,a,hx,ha,(read hx ha).mpr sat⟩

/-- 对任意已有程序追加一个有界源码，真值等价对全部传递谓词结构成立。 -/
theoremₛ sb_src_build_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) {d}
    (p : Sb_src d) {σ n F T} (v : Fin d → M.Domain) (hσ : M.mem σ ω)
    (hv : ∀ i, M.mem (v i) σ) (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) :
    ∃ m G r U, Sbuild_d I ω n F m G r ∧ Sb_roots_d I G m U ∧ M.MemberSubset T U ∧
      M.mem r U ∧ Sb_code_d I G p v r := by
  let K := ZF.modelsKP Z
  induction p generalizing σ n F T with
  | top =>
    obtain_dep ⟨m, G, U, g, hU, sub, hn, e⟩ := sb_atom_build_l I Z hw hF hT 1 (by decide) hσ hσ
    exact ⟨m,G,n,U,g,hU,sub,hn,σ,e⟩
  | eq i j =>
    obtain_dep ⟨m, G, U, g, hU, sub, hn, e⟩ := sb_atom_build_l I Z hw hF hT 1 (by decide)
      (hw.transitive K σ hσ _ (hv i)) (hw.transitive K σ hσ _ (hv j))
    exact ⟨m,G,n,U,g,hU,sub,hn,e⟩
  | mem i j =>
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, e⟩ := sb_guard_build_l I Z hw hF hT
      (hw.transitive K σ hσ _ (hv i)) (hw.transitive K σ hσ _ (hv j))
    exact ⟨m,G,r,U,g,hU,sub,hr,e⟩
  | pred i =>
    have hi := hw.transitive K σ hσ _ (hv i)
    obtain_dep ⟨m, G, U, g, hU, sub, hn, e⟩ := sb_atom_build_l I Z hw hF hT 0 (by decide) hi hi
    exact ⟨m,G,n,U,g,hU,sub,hn,e⟩
  | neg p ih =>
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, hp⟩ := ih v hσ hv hF hT
    obtain_dep ⟨l, H, V, b, hV, su, hm, e⟩ := sb_nor_build_l I Z hw g.program hU hr hr
    exact ⟨l,H,m,V,g.comp I b,hV,fun i hi => su i (sub i hi),hm,r,e,hp.extend_l I b⟩
  | nor p q ih jh =>
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, hp⟩ := ih v hσ hv hF hT
    obtain_dep ⟨l, H, s, V, b, hV, su, hs, hq⟩ := jh v hσ hv g.program hU
    obtain_dep ⟨o, J, W, e, hW, sw, hl, op⟩ := sb_nor_build_l I Z hw b.program hV (su r hr) hs
    exact ⟨o,J,l,W,(g.comp I b).comp I e,hW,fun i hi => sw i (su i (sub i hi)),hl,
      r,s,op,hp.extend_l I (b.comp I e),hq.extend_l I e⟩
  | ex i p ih =>
    obtain_dep ⟨τ, hτ, hτω⟩ := hw.1.2 σ hσ
    have hV : ∀ j, M.mem (Fin.cases σ v j) τ :=
      Fin.cases hτ.predecessor_mem (fun j => (hτ (v j)).mpr (.inl (hv j)))
    have ne j : v j ≠ σ := fun eq => KP.mem_irrefl_d K σ (eq ▸ hv j)
    obtain_dep ⟨m, G, r, U, g, hU, sub, hr, hp⟩ := ih (Fin.cases σ v) hτω hV hF hT
    obtain_dep ⟨l, H, s, V, b, hV, su, hs, e⟩ := sb_bex_build_l I Z hw g.program hU hr hσ
      (hw.transitive K σ hσ _ (hv i)) (ne i).symm
    exact ⟨l,H,s,V,g.comp I b,hV,fun j hj => su j (sub j hj),hs,σ,r,ne,e,hp.extend_l I b⟩

end YesMetaZFC.SetTheory.Internal
