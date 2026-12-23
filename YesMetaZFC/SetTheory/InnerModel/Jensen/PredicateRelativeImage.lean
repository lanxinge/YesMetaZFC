import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 有界初等图在集合参数上的限制
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y j D E : M.Domain}

variable (k : M.Models KP) (map : Ra_delta_map_d k X Y j)
    (td : M.TransitiveSet D) (te : M.TransitiveSet E)
    (nd : Nonempty {x // M.mem x D}) (ne : Nonempty {x // M.mem x E})
    (de : Rd_entry_d D E j)
local_alias "U" => rt_model_l D nd
local_alias "V" => rt_model_l E ne
include map td te nd ne de

/-- 把全部量词限制到集合参数上。因此在 D 与它的像 E 上，
原图的 Δ₀ 初等性就能搬运任意一阶公式。 -/
theoremₛ Ra_delta_map_d.relative_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env U n) (σ : Env V n)
    (arg : ∀ i, Rd_entry_d (ρ.bound i).val (σ.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  let x := (image_env_l (M := U) (N := M) Subtype.val ρ).push D
  let y := (image_env_l (M := V) (N := M) Subtype.val σ).push E
  let a : Fin n → Term (n+1) := fun i => .bound i.succ
  have left := sc_relative_sat_l td nd φ cl ρ x .newest a rfl (fun _ => rfl)
  have right := sc_relative_sat_l te ne φ cl σ y .newest a rfl (fun _ => rfl)
  exact left.symm.trans ((map.delta (φ := lr_rel_m φ .newest a) (lr_rel_delta_l ..)
    (lr_rel_closed_l φ cl .newest a rfl (fun _ => rfl)) x y (Fin.cases de arg)).trans right)

theoremₛ Ra_delta_map_d.models_l (ext : Extensional M) {T : Theory} (h : (rt_model_l D nd).Models T) :
    (rt_model_l E ne).Models T := by
  refine ⟨rt_model_ext_l ext te ne,fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro v
  refine nd.elim fun d => ?_
  exact (map.relative_l k td te nd ne de s.formula s.freeClosed ⟨Fin.elim0,fun _ => d⟩
    ⟨Fin.elim0,v⟩ (fun i => i.elim0)).mp ((Structure.satisfiesSentence_iff U s).mp (h.2 s hs) _)

variable (inside : M.mem D E) (fix : ∀ x, M.mem x D → Rd_entry_d x x j)
include inside fix

/-- D 在像层 E 中就是一个见证界。每个参数及每个原见证都被逐点固定，
所以先在 E 中用 D 收集，再由初等性得到 D 中的界。 -/
theoremₛ Ra_delta_map_d.collect_l {n} (φ : BinarySchema n) (ρ : Env U n) (a : U.Domain)
    (total : ∀ x : U.Domain, U.mem x a → ∃ y : U.Domain, φ.denote ρ x y) :
    ∃ b : U.Domain, ∀ x : U.Domain, U.mem x a → ∃ y : U.Domain, U.mem y b ∧ φ.denote ρ x y := by
  let i : U.Domain → V.Domain := fun x => ⟨x.val,te _ inside _ x.property⟩
  let σ := image_env_l (M := U) (N := V) i ρ
  let ψ : Formula 1 (n+1) := .existsE <| Formula.forallMem (.bound 1) <|
    Formula.existsMem (.bound 1) <| φ.code.erase.rename BoundEmbedding.binaryUnderTwo
  have cl : ψ.FreeClosed := ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,
    (Definitional.Formula.freeClosed_rename _ φ.code.erase).mpr φ.code.closed⟩⟩
  have read {L : Structure.{u}} (e : Env L n) (d : L.Domain) :
      Formula.satisfies (e.push d) ψ ↔
        ∃ b : L.Domain, ∀ x, L.mem x d → ∃ y, L.mem y b ∧ φ.denote e x y := by
    simp only [ψ,Formula.satisfies_exists_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff,Formula.satisfies_rename,
      Env.reindex_push_binaryUnderTwo,BinarySchema.denote_iff]
    rfl
  have par t : Rd_entry_d (ρ.bound t).val (σ.bound t).val j := fix _ (ρ.bound t).property
  apply (read ρ a).mp
  apply (map.relative_l k td te nd ne de ψ cl (ρ.push a) (σ.push (i a))
    (Fin.cases (fix _ a.property) par)).mpr
  refine (read σ (i a)).mpr ⟨⟨D,inside⟩,fun x xa => ?_⟩
  let u : U.Domain := ⟨x.val,td _ a.property _ xa⟩
  haveₛ⟨y,h⟩ := total u xa
  refine ⟨i y,y.property,?_⟩
  rw [BinarySchema.denote_iff] at h ⊢
  exact (map.relative_l k td te nd ne de φ.code.erase φ.code.closed
    ((ρ.push u).push y) ((σ.push x).push (i y))
    (Fin.cases (fix _ y.property) (Fin.cases (fix _ u.property) par))).mp h

/-- 若像层在任一旧集合上没有新子集，就能先从 D 分离出相对幂集，
再把它的存在性反射回 D。 -/
theoremₛ Ra_delta_map_d.power_l (sep : Sep_schema_d V)
    (all : ∀ a, M.mem a D → ∀ b, M.mem b E → M.MemberSubset b a → M.mem b D) :
    U.SatisfiesSentence Axioms.powerSet := by
  let ψ := set! (a) ⟪∃ b, ∀ x, x ∈ b ↔ x ⊆ a⟫
  have read {L : Structure.{u}} (a : L.Domain) :
      Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env L 1) ψ ↔
        ∃ b, ∀ x, L.mem x b ↔ L.MemberSubset x a := by
    simp only [ψ,Formula.satisfies_exists_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_subset_iff]
    rfl
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (Axioms.satisfies_powerSet_iff f).mpr
  intro a
  let v : V.Domain := ⟨a.val,te _ inside _ a.property⟩
  let ρ : Env U 1 := ⟨fun _ => a,fun _ => a⟩
  let σ : Env V 1 := ⟨fun _ => v,fun _ => v⟩
  apply (read (L := U) a).mp
  apply (map.relative_l k td te nd ne de ψ (by closedₛ) ρ σ (fun _ => fix _ a.property)).mpr
  let φ : UnarySchema 1 := {code := closedₛ set! (x y) ⟪x ⊆ y⟫}
  haveₛ⟨b,spec⟩ := sep φ σ ⟨D,inside⟩
  refine (read (L := V) v).mpr ⟨b,fun x => (spec x).trans ?_⟩
  have sub : φ.denote σ x ↔ V.MemberSubset x v := readₛ Formula.satisfies_subset_iff ..
  rw [sub]
  exact and_iff_right_of_imp fun h => all _ a.property _ x.property
    (fun y yx => h ⟨y,te _ x.property _ yx⟩ yx)

end YesMetaZFC.SetTheory.InnerModel
