import YesMetaZFC.Model.SetTheory.Images.ADPlus
import YesMetaZFC.Model.SetTheory.ProjectCompactness
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel
import YesMetaZFC.SetTheory.InnerModel.Relative.BasisMinimum
open scoped YesMetaZFC.Tactic.Slim

/-! # 逐集下传所需的有限 ZF 片段

只把下方的 ZF 公理列入紧致性论证。上方始终满足 ZF + AD，
而上方的无穷 Borel 码和序数博弈结论只针对同一个实数集 X。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ bx_sentence_l {n} (ρ : Env M n) (s : Sentence) :
    Formula.satisfies ρ (s.formula.rename Fin.elim0) ↔ M.SatisfiesSentence s := by
  rw [Formula.satisfies_rename,Structure.satisfiesSentence_iff]
  exact ⟨fun h f => (Formula.closed_env_l _ s.freeClosed (funext fun i => Fin.elim0 i)).mp h,
    fun h => (Formula.closed_env_l _ s.freeClosed (funext fun i => Fin.elim0 i)).mp (h ρ.free)⟩

abbrev Bx_axiom := {s : Sentence // ZF s}

noncomputable def bx_list_m (n : Nat) : List Bx_axiom → Formula 1 n
  | [] => .truth
  | s :: t => .conj (s.val.formula.rename Fin.elim0) (bx_list_m n t)

theoremₛ bx_list_closed_l (n : Nat) (t : List Bx_axiom) : (bx_list_m n t).FreeClosed := by
  induction t with
  | nil => trivial
  | cons s t ih => exact ⟨(Definitional.Formula.freeClosed_rename ..).mpr s.val.freeClosed,ih⟩

theoremₛ bx_list_sat_l {n} (ρ : Env M n) (t : List Bx_axiom) :
    Formula.satisfies ρ (bx_list_m n t) ↔ ∀ s ∈ t, M.SatisfiesSentence s.val := by
  induction t with
  | nil => simp [bx_list_m,Formula.satisfies_truth_iff]
  | cons s t ih => simp only [bx_list_m,Formula.satisfies_conj_iff,bx_sentence_l,ih,List.forall_mem_cons]

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Bx_failure_d / bx_failure_m (_A B X) bound in M using J :=
  ⟪X ⊆ B ∧ ∃ ω S V, Adp_base_d(ω,S,B,V) ∧ ¬ Adp_set_d(ω,S,B,V,X)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Bx_good_d / bx_good_m (B X) in M using J :=
  ⟪∃ ω S V, Adp_base_d(ω,S,B,V) ∧ Adp_set_d(ω,S,B,V,X)⟫

theoremₛ bx_exclude_l (ad : AD_d I) {A B X R} (good : Bx_good_d I B X)
    (bad : Bg_witness_d bx_failure_m A B X R)
    (all : ∀ s : Bx_axiom, St_d R s.val.formula Fin.elim0) : False := by
  obtain ⟨_,tr,ne,ρ,values,h⟩ := bad
  let N := rt_model_l R ne
  have z : N.Models ZF := by
    refine ⟨rt_model_ext_l Z.1 tr ne,fun s hs => ?_⟩
    obtain ⟨_,η,_,truth⟩ := all ⟨s,hs⟩
    rw [Structure.satisfiesSentence_iff]
    exact fun f => (Formula.closed_env_l _ s.freeClosed (funext fun i => Fin.elim0 i)).mp truth
  obtain ⟨sub,w,S,V,base,no⟩ := (bx_failure_sat_l (kp_pair_l (ZF.modelsKP z)) z.1 ρ).mp h
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ t => Subtype.ext t
  have ef := rt_model_full_l tr ne
  have eb : e (ρ.bound 1) = B := values 1
  have ex : e (ρ.bound 2) = X := values 2
  rw [← eb,← ex] at good
  obtain ⟨ω,F,T,frame,yes⟩ := good
  have ew : e w = ω := (image_omega_kp_l e ei ef z (ZF.modelsKP Z) base.1.1).eq_l Z.1 frame.1.1
  subst ω
  have lift := base.image_l z Z e ei ef frame.1
  have es := Z.1.eq_of_same_members F (e S) fun s => (frame.2.1 s).trans (lift.2.1 s).symm
  have ev := Z.1.eq_of_same_members T (e V) fun i => (frame.2.2 i).trans (lift.2.2 i).symm
  subst F T
  exact no (yes.pull_l z Z e ei ef base frame.1 ad sub)

noncomputable def bx_test_m (s : Bx_axiom) : Formula 1 4 :=
  .conj (bx_good_m (.bound 1) (.bound 2))
    (.conj (bg_witness_m bx_failure_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (st_m s.val.formula (.bound 3) Fin.elim0))

theoremₛ bx_test_closed_l (s : Bx_axiom) : (bx_test_m s).FreeClosed :=
  ⟨bx_good_m_freeClosed _ _ rfl rfl,bg_witness_m_freeClosed bx_failure_m _ _ _ _ bx_failure_m_freeClosed rfl rfl rfl rfl,
    st_closed_l _ s.val.freeClosed _ _ rfl (fun i => Fin.elim0 i)⟩

theoremₛ bx_test_sat_l (ρ : Env M 4) (s : Bx_axiom) : Formula.satisfies ρ (bx_test_m s) ↔
    Bx_good_d I (ρ.bound 1) (ρ.bound 2) ∧
    Bg_witness_d bx_failure_m (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) ∧
    St_d (ρ.bound 3) s.val.formula Fin.elim0 := by
  rw [bx_test_m,Formula.satisfies_conj_iff,bx_good_sat_l I Z.1,Formula.satisfies_conj_iff,
    bg_witness_sat_l bx_failure_m bx_failure_m_freeClosed,st_sat_l _ s.val.freeClosed]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact iff_of_eq (congrArg (St_d (ρ.bound 3) s.val.formula) (funext fun i => Fin.elim0 i))

noncomputable def bx_fragment_m (t : List Bx_axiom) : Formula 1 3 := .conj bx_failure_m (bx_list_m 3 t)

theoremₛ bx_fragment_closed_l (t : List Bx_axiom) :
    (bx_fragment_m t).FreeClosed := ⟨bx_failure_m_freeClosed,bx_list_closed_l _ _⟩

/-- 此清单与模型、参数及见证的高度无关。 -/
theoremₛ bx_finite_l :
    ∃ t : List Bx_axiom, ∀ (M : Structure.{u}) (Z : M.Models ZF),
      AD_d (kp_pair_l (ZF.modelsKP Z)) → ∀ A B X R : M.Domain,
      Bx_good_d (kp_pair_l (ZF.modelsKP Z)) B X → Bg_witness_d (bx_fragment_m t) A B X R → False := by
  have exclude (N : Structure.{u}) (z : N.Models ZFAD) (ρ : Env N 4)
      (type : ∀ s, Formula.satisfies ρ (bx_test_m s)) : False := by
    have zf : N.Models ZF := ⟨z.1,fun _ hs => z.2 _ (.zf hs)⟩
    have ad := (ad_axiom_sat_l (ZF.modelsKP zf)).mp (z.2 _ .ad)
    have each s := (bx_test_sat_l zf ρ s).mp (type s)
    obtain ⟨yes,no,_⟩ := each ⟨_,.extensionality⟩
    exact bx_exclude_l zf ad yes no fun s => (each s).2.2
  obtain ⟨t,omitT⟩ := FirstOrderSemantics.finite_omit_l _ bx_test_closed_l exclude
  refine ⟨t,?_⟩
  rintro N z ad A B X R good ⟨sub,tr,ne,η,values,sat⟩
  have zad : N.Models ZFAD := by
    refine ⟨z.1,fun s hs => ?_⟩
    cases hs with
    | zf hz => exact z.2 _ hz
    | ad => exact (ad_axiom_sat_l (ZF.modelsKP z)).mpr ad
  obtain ⟨bad,axioms⟩ := (Formula.satisfies_conj_iff ..).mp sat
  let ρ : Env N 4 := envₛ[A,B,X,R]
  apply omitT N zad ρ
  intro s hs
  refine (bx_test_sat_l z ρ s).mpr ⟨good,⟨sub,tr,ne,η,values,bad⟩,ne,⟨Fin.elim0,η.free⟩,fun i => Fin.elim0 i,?_⟩
  exact (Structure.satisfiesSentence_iff _ _).mp ((bx_list_sat_l η t).mp axioms s hs) η.free

/-- 若实数依赖选择已知，则加强决定性的失败能在单个传递集合里见证。 -/
theoremₛ bx_detect_l {ω B} (baire : Baire_d I ω B) (dc : M.SatisfiesSentence Axioms.dc_real)
    (bad : ¬ M.SatisfiesSentence Axioms.ad_plus) (t : List Bx_axiom) (A : M.Domain) :
    ∃ X R, Bg_witness_d (bx_fragment_m t) A B X R := by
  obtain ⟨w,D,space,choice⟩ := (dc_real_axiom_sat_l I Z.1).mp dc
  have ew := space.1.eq_l Z.1 baire.1
  subst w
  have eb := baire_unique_l I Z.1 space baire
  subst D
  obtain ⟨S,V,base⟩ := adp_base_l Z baire
  have obstruction : ∃ X, M.MemberSubset X B ∧ ¬ Adp_set_d I ω S B V X := by
    apply Classical.byContradiction
    intro no
    exact bad ((adp_at_l Z base).mpr ⟨choice,fun X sub => Classical.byContradiction fun h => no ⟨X,sub,h⟩⟩)
  obtain ⟨X,sub,no⟩ := obstruction
  let ρ : Env M 3 := envₛ[A,B,X]
  have sat : Formula.satisfies ρ (bx_fragment_m t) :=
    (Formula.satisfies_conj_iff ..).mpr ⟨(bx_failure_sat_l I Z.1 ρ).mpr ⟨sub,ω,S,V,base,no⟩,
      (bx_list_sat_l ρ t).mpr fun s _ => Z.2 _ s.property⟩
  obtain ⟨U,cover⟩ := kp_finite_cover_l (ZF.modelsKP Z) (List.ofFn ρ.bound)
  obtain ⟨_,R,rank,_,ur,step⟩ := ZF.lr_closed_layer_l I Z baire.1
    (lr_queries_l _ (bx_fragment_closed_l t)) U
  have tr := v_transitive_l I rank
  have inside i := tr U ur (ρ.bound i) (cover _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2
  refine ⟨X,R,sub,tr,?_⟩
  have witness := (st_reflect_l Z tr ⟨U,ur⟩ _ (bx_fragment_closed_l t) step ρ inside).mp sat
  exact (congrArg (St_d R (bx_fragment_m t)) (by rowₛ : ρ.bound = _)).mp witness

theoremₛ bg_image_iff_l {N : Structure.{u}} (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {φ : Formula 1 3} (hc : φ.FreeClosed) (A B X R : M.Domain) :
    Bg_witness_d φ A B X R ↔ Bg_witness_d φ (e A) (e B) (e X) (e R) := by
  let ρ : Env M 4 := envₛ[A,B,X,R]
  have eq := delta0_image_l e ei ef (bg_witness_delta_l φ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ
  rw [bg_witness_sat_l φ hc,bg_witness_sat_l φ hc] at eq
  exact eq

end YesMetaZFC.SetTheory.InnerModel.Relative
