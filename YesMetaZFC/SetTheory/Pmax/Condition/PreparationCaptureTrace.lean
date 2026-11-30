import YesMetaZFC.Model.SetTheory.Source.Elementary
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.Ideal.Nonstationary

/-! # 共同初等壳的迹给出实际平稳交 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 壳中两个集合若都含该壳的 κ 迹，它们在 κ 上的交平稳。
    只需背景传递层包含 κ 上的 club；避交 club 和其中的更大点均沿同一壳回拉。 -/
theorem co_trace_stationary_meet_l {ω κ H c R Y d S b : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet H) (src : Smem_d I c H R) (sub : Ssub_d I c d H R Y S)
    (elem : Selem_d I ω c d) (κY : M.mem κ Y) (bκ : M.mem b κ)
    (trace : ∀ x, M.mem x b ↔ M.mem x Y ∧ M.mem x κ)
    (clubs : ∀ C, Oc_club_d κ C → M.mem C H)
    {A B : M.Domain} (aY : M.mem A Y) (bY : M.mem B Y) (ba : M.mem b A) (bb : M.mem b B) :
    ∃ D, Oc_stationary_d κ D ∧ M.MemberSubset D A ∧ M.MemberSubset D B := by
  let L := smdl_structure_l I (R := R) sub.source.2.1
  let V := smdl_structure_l I (R := S) sub.target.2.1
  let j : L.Domain → M.Domain := Subtype.val
  let lift (v : V.Domain) : L.Domain := ⟨v.val,sub.subset v.val v.property⟩
  have inj : Function.Injective j := fun _ _ e => Subtype.ext e
  have full := smem_full_l I src tr
  have pull {n} (φ : UnarySchema n) (δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase) (ρ : Env V n) {u : M.Domain}
      (hu : M.mem u H) (h : φ.denote (image_env_l (N := M) Subtype.val ρ) u) :
      ∃ u, M.mem u Y ∧ φ.denote (image_env_l (N := M) Subtype.val ρ) u := by
    let η := image_env_l lift ρ
    have read (x : L.Domain) : φ.denote η x ↔ φ.denote (image_env_l (N := M) Subtype.val ρ) x.val := by
      apply (UnarySchema.denote_iff φ η x).trans
      apply Iff.trans _ (UnarySchema.denote_iff φ (image_env_l (N := M) Subtype.val ρ) x.val).symm
      exact (delta0_image_l j inj full δ (η.push x)).trans
        (Formula.closed_env_l φ.code.erase φ.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
    obtain ⟨v,hv⟩ := selem_witness_l I Z hw sub elem φ η ρ (fun _ => rfl) ⟨⟨u,hu⟩,(read ⟨u,hu⟩).mpr h⟩
    exact ⟨v.val,v.property,(read _).mp hv⟩
  have κH := sub.subset κ κY
  have at_club {C} (cY : M.mem C Y) (hc : Oc_club_d κ C) : M.mem b C := by
    have next β (βb : M.mem β b) : ∃ ξ, M.mem ξ b ∧ M.mem β ξ ∧ M.mem ξ C := by
      let ρ : Env V 2 := ⟨Fin.cases ⟨β,((trace β).mp βb).1⟩ (fun _ => ⟨C,cY⟩),fun _ => ⟨C,cY⟩⟩
      let φ : UnarySchema 2 := {code := closedₛ .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2))}
      obtain ⟨ξ,ξC,βξ⟩ := hc.2 β ((trace β).mp βb).2
      have sat : φ.denote (image_env_l (N := M) Subtype.val ρ) ξ := ⟨βξ,ξC⟩
      obtain ⟨a,ha,ab,ac⟩ := pull φ (.conj (.mem _ _) (.mem _ _)) ρ (tr C (sub.subset C cY) ξ ξC) sat
      exact ⟨a,(trace a).mpr ⟨ha,hc.1.1 a ac⟩,ab,ac⟩
    let ρ : Env V 1 := ⟨fun _ => ⟨C,cY⟩,fun _ => ⟨C,cY⟩⟩
    let φ : UnarySchema 1 := {code := .mem 0 1}
    obtain ⟨ξ,ξC,_⟩ := hc.2 b bκ
    obtain ⟨a,ha,ac⟩ := pull φ (.mem _ _) ρ (tr C (sub.subset C cY) ξ ξC) (show
      φ.denote (image_env_l (N := M) Subtype.val ρ) ξ from ξC)
    exact hc.1.2 b bκ ⟨⟨a,(trace a).mpr ⟨ha,hc.1.1 a ac⟩,ac⟩,next⟩
  let ρ : Env V 3 := ⟨Fin.cases ⟨κ,κY⟩ (Fin.cases ⟨A,aY⟩ (fun _ => ⟨B,bY⟩)),fun _ => ⟨κ,κY⟩⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (oc_club_m (.bound 1) .newest)
      (Formula.forallMem .newest (.neg (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 4))))) }
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .conj (oc_club_delta_l ..) (.forallMem _ (.neg (.conj (.mem _ _) (.mem _ _))))
  have read C : φ.denote (image_env_l (N := M) Subtype.val ρ) C ↔
      Oc_club_d κ C ∧ ∀ x, M.mem x C → ¬ (M.mem x A ∧ M.mem x B) := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, oc_club_sat_l, Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  let ψ : UnarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 1)) (.mem .newest (.bound 2))}
  let σ : Env M 2 := ⟨Fin.cases A (fun _ => B),fun _ => A⟩
  obtain ⟨D,hD⟩ := ZF.separation_exists_d Z ψ σ κ
  have spec x : M.mem x D ↔ M.mem x κ ∧ M.mem x A ∧ M.mem x B := (hD x).trans Iff.rfl
  refine ⟨D,⟨fun x hx => ((spec x).mp hx).1,?_⟩,
    fun x hx => ((spec x).mp hx).2.1,fun x hx => ((spec x).mp hx).2.2⟩
  intro C hc
  apply Classical.byContradiction
  intro missing
  have no x (xc : M.mem x C) (h : M.mem x A ∧ M.mem x B) : False :=
    missing ⟨x,(spec x).mpr ⟨hc.1.1 x xc,h⟩,xc⟩
  obtain ⟨C',cY,g⟩ := pull φ δ ρ (clubs C hc) ((read C).mpr ⟨hc,no⟩)
  obtain ⟨hc',bad⟩ := (read C').mp g
  exact bad b (at_club cY hc') ⟨ba,bb⟩

end YesMetaZFC.SetTheory.Pmax
