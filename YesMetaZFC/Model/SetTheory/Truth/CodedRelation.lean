import YesMetaZFC.Model.SetTheory.Relations.CollectCode
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 自然数关系图上的原公式读法与实际坍塌一致 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

/-- 对有实际传递同构的关系图，可直接在原编号上解释闭的 Δ₀ 公式。 -/
theorem wc_delta_denote_l {D R B F : M.Domain} {n : Nat} (u : M.Domain)
    (ne : ∃ x, M.mem x D) (iso : Wc_iso_d D R B F)
    (v w : Fin n → M.Domain) (edge : ∀ i, Rd_entry_d (v i) (w i) F)
    (φ : Formula 1 n) (hc : φ.FreeClosed) (hd : φ.IsDelta0) :
    Rr_denote_d I D R φ v ↔ Formula.satisfies (⟨w,fun _ => u⟩ : Env M n) φ := by
  obtain ⟨o,oD⟩ := ne
  obtain_dep ⟨y,yB,_⟩ := iso.function.2.1 o oD
  let ne₀ : ∃ x, M.mem x D := ⟨o,oD⟩
  let ne₁ : Nonempty {x // M.mem x B} := ⟨⟨y,yB⟩⟩
  let H := smdl_structure_l I (R := R) ne₀
  let K := rt_model_l B ne₁
  have total (a : H.Domain) : ∃ b : K.Domain, Rd_entry_d a.val b.val F := by
    obtain_dep ⟨b,bB,ab⟩ := iso.function.2.1 a.val a.property
    exact ⟨⟨b,bB⟩,ab⟩
  obtain ⟨e,graph⟩ := Classical.axiomOfChoice total
  have onto : Function.Surjective e := by
    intro b
    obtain_dep ⟨a,aD,ab⟩ := iso.onto b.val b.property
    let a₀ : H.Domain := ⟨a,aD⟩
    exact ⟨a₀,Subtype.ext ((fn0_function_l kp iso.function).1.2 _ _ _ (graph a₀) ab)⟩
  have mem (a b : H.Domain) : H.mem a b ↔ K.mem (e a) (e b) :=
    iso.member a.val a.property b.val b.property (e a).val (e a).property (e b).val (e b).property
      (graph a) (graph b)
  let ρ : Env H n :=
    ⟨fun i => ⟨v i,(iso.function.bound_l (edge i)).1⟩,fun _ => ⟨o,oD⟩⟩
  let η : Env K n :=
    ⟨fun i => ⟨w i,(iso.function.bound_l (edge i)).2⟩,fun _ => ⟨y,yB⟩⟩
  let σ : Env M (n+2) := ⟨Fin.cases D (Fin.cases R v),fun _ => u⟩
  let t : Fin n → Term (n+2) := fun i => .bound i.succ.succ
  have num := (rr_rel_anchor_sat_l I ⟨φ,hc⟩ σ (.bound 0) (.bound 1) t).symm.trans
    (rr_rel_sat_l I ne₀ φ hc ρ σ (.bound 0) (.bound 1) t rfl rfl (fun _ => rfl))
  have eη : (image_env_l e ρ).bound = η.bound := funext fun i =>
    Subtype.ext ((fn0_function_l kp iso.function).1.2 _ _ _ (graph (ρ.bound i)) (edge i))
  have move := (formula_image_l e onto mem φ ρ).trans (Formula.closed_env_l φ hc eη)
  have actual : Formula.satisfies η φ ↔ Formula.satisfies (⟨w,fun _ => u⟩ : Env M n) φ :=
    (rt_model_delta_l iso.transitive ne₁ hd η).trans (Formula.closed_env_l φ hc rfl)
  exact num.trans (move.trans actual)

end YesMetaZFC.SetTheory.Internal
