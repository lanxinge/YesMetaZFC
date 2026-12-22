import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Trace

/-! # 在枝上读出向下封闭的传递部分

D 是全部落在指定层内的原始名字。一个名字是否与已标记的名字等价，
或属于它，在所有有效名字 X 上检验，包含初段之外的那些名字。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {Φ : List Lr_formula}

structure Itb_part_d (A X E R Y P Q L H D g : M.Domain) : Prop where
  sub : M.MemberSubset D X
  values : Fn0_d D Y g
  onto : ∀ b, M.mem b Y → ∃ x, Rd_entry_d x b g
  equal : ∀ ⦃x y b⦄, M.mem x X → Rd_entry_d y b g → (Rd_entry_d x y E ↔ Rd_entry_d x b g)
  below : ∀ ⦃x y b⦄, M.mem x X → Rd_entry_d y b g →
    (Rd_entry_d x y R ↔ ∃ a, Rd_entry_d x a g ∧ M.mem a b)
  predicate : ∀ ⦃x a⦄, Rd_entry_d x a g → (M.mem x P ↔ M.mem a Q)
  cover : ∀ ⦃x⦄, M.mem x X → M.mem x L → M.mem x D
  mark : ∀ ⦃x a⦄, M.mem x A → M.mem a Y → Rd_entry_d x a H → Rd_entry_d x a g

def Itb_answer_d (α T A p E R Y P Q L H B : M.Domain) : Prop :=
  ∃ X D g, Itb_trace_d α T A p B X ∧ Itb_part_d A X E R Y P Q L H D g

variable (k : M.Models KP) (tree : It_order_d α T) (proj : Fn0_d A α p)
    (m : Itb_marks_d α T A p E R Y P Q L H V W f)
include k tree proj m
theoremₛ Itb_marks_d.answer_l (yv : M.MemberSubset Y V) :
    ∃ B, Itb_answer_d α T A p E R Y P Q L H B ∧ ∀ i, M.mem i B ↔ Itb_on_d A V α p T f i := by
  obtain_dep ⟨B,X,trace,on,active⟩ := m.trace_l k tree proj
  obtainₛ D,inside := ⟪x ∈ A | ∃ a ∈ Y, rd_entry0_sat_l(x,a,f)⟫ via₀ k
  obtainₛ g,read := ⟪s ∈ f | ∃ x ∈ A, ∃ a ∈ Y, kpair0_sat_l(s,x,a)⟫ via₀ k
  have fn := fn0_function_l k m.labels
  have entry x a : Rd_entry_d x a g ↔ Rd_entry_d x a f ∧ M.mem a Y := by
    constructor
    · rintro ⟨s,key,sg⟩
      obtain_dep ⟨sf,u,_,b,by',tag⟩ := (read s).mp sg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact ⟨⟨s,key,sf⟩,by'⟩
    · rintro ⟨⟨s,key,sf⟩,ay⟩
      exact ⟨s,key,(read s).mpr ⟨sf,x,(m.labels.bound_l ⟨s,key,sf⟩).1,a,ay,key⟩⟩
  have dx : M.MemberSubset D X := by
    intro x xd
    obtain_dep ⟨_,a,ay,xa⟩ := (inside x).mp xd
    exact (active xa).mpr (yv _ ay)
  have values : Fn0_d D Y g := by
    refine ⟨?_,?_,fun x _ a _ b _ xa xb => fn.1.2 _ _ _ ((entry _ _).mp xa).1 ((entry _ _).mp xb).1⟩
    · intro s sg
      obtain_dep ⟨sf,x,xA,a,ay,key⟩ := (read s).mp sg
      exact ⟨x,(inside x).mpr ⟨xA,a,ay,s,key,sf⟩,a,ay,key⟩
    · intro x xd
      obtain_dep ⟨_,a,ay,xa⟩ := (inside x).mp xd
      exact ⟨a,ay,(entry x a).mpr ⟨xa,ay⟩⟩
  refine ⟨B,⟨X,D,g,trace,dx,values,fun b by' =>
    (m.onto b by').imp fun x xb => (entry x b).mpr ⟨xb,by'⟩,?_,?_,?_,?_,?_⟩,on⟩
  · intro x y b xx yb
    obtain_dep ⟨a,_,xa⟩ := m.labels.2.1 x (trace.names _ xx)
    obtain ⟨yb,by'⟩ := (entry _ _).mp yb
    refine ((m.compare xa yb).2.2.2 ((active xa).mp xx) by').1.trans ?_
    exact ⟨fun eq => (entry _ _).mpr ⟨eq ▸ xa,by'⟩,fun xb => fn.1.2 _ _ _ xa ((entry _ _).mp xb).1⟩
  · intro x y b xx yb
    obtain_dep ⟨a,_,xa⟩ := m.labels.2.1 x (trace.names _ xx)
    obtain ⟨yb,by'⟩ := (entry _ _).mp yb
    obtain ⟨_,rel,low⟩ := (m.compare xa yb).2.2.2 ((active xa).mp xx) by'
    refine ⟨fun xy => ⟨a,(entry _ _).mpr ⟨xa,low xy⟩,rel.mp xy⟩,?_⟩
    rintro ⟨c,xc,cb⟩
    exact rel.mpr (fn.1.2 _ _ _ ((entry _ _).mp xc).1 xa ▸ cb)
  · intro x a xa
    obtain ⟨xa,ay⟩ := (entry _ _).mp xa
    exact (m.compare xa xa).2.1.2.2 ay
  · intro x xx xl
    obtain_dep ⟨a,_,xa⟩ := m.labels.2.1 x (trace.names _ xx)
    exact (inside x).mpr ⟨trace.names _ xx,a,(m.compare xa xa).2.1.2.1 ((active xa).mp xx) xl,xa⟩
  · intro x a xA ay hit
    obtain_dep ⟨b,_,xb⟩ := m.labels.2.1 x xA
    exact (entry _ _).mpr ⟨(m.compare xb xb).2.1.1 _ ay hit ▸ xb,ay⟩

end YesMetaZFC.SetTheory.LargeCardinal
