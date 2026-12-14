import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck

/-! # 有界初等图在带有限真值表的集合上的限制

真值表可以随图搬运，不需要固定。只固定公式码的传递容器，便能
同时处理所有内部有限程序，不要求背景成员关系在外部良基。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω B D g P L C X R c Y S d J K T U : M.Domain}

variable (k : M.Models KP) in
set_predicate Sft_truth_d / sft_truth_m (ω X R L C J T) in M using k, k.1 :=
  ⟪Sft_fseq_d(ω,X,J) ∧ (∀ p ∈ T, ∃ a ∈ C, ∃ f ∈ J, kpair0_sat_l(p,a,f)) ∧
    ∀ a ∈ C, ∀ p ∈ a, ∀ F ∈ p, ∀ b ∈ ω, ∀ n ∈ ω,
      Fb_program_d(ω,b,n,L,F) → Sft_chart_d(b,n,L,F,X,R,J,C,T)⟫

theoremₛ sft_truth_delta_l {m} (ω X R L C J T : Term m) :
    (sft_truth_m ω X R L C J T).IsDelta0 :=
  .conj (sft_fseq_delta_l ..) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (fb_program_delta_l ..) (sft_chart_delta_l ..))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ sft_truth_exists_l (hw : M.IsOmega ω) (X R L : M.Domain) (codes : Scode_d I ω C) :
    ∃ J T, Sft_truth_d k ω X R L C J T := by
  obtain_dep ⟨J, space⟩ := ZF.fseq_space_exists_l I Z hw X
  obtain_dep ⟨T, bound, table⟩ := sft_table_l Z ω X R C J
  exact ⟨J, T, (sft_fseq_iff_l Z hw).mpr space, bound,
    fun _ _ _ _ _ _ _ _ _ _ prog => sft_chart_l Z hw prog codes space table⟩

variable (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ η : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (η.bound i) g) → (Formula.satisfies ρ φ ↔ Formula.satisfies η φ))
include delta

theoremₛ sft_truth_transfer_l (ww : Rd_entry_d ω ω g) (ll : Rd_entry_d L L g)
    (cc : Rd_entry_d C C g) (xy : Rd_entry_d X Y g) (rs : Rd_entry_d R S g)
    (jk : Rd_entry_d J K g) (tu : Rd_entry_d T U g) :
    Sft_truth_d k ω X R L C J T ↔ Sft_truth_d k ω Y S L C K U := by
  let ρ (x r a b : M.Domain) : Env M 7 := ⟨fun i => [ω,x,r,L,C,a,b].get i, fun _ => ω⟩
  let φ := sft_truth_m (.newest : Term 7) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have sat x r a b : Formula.satisfies (ρ x r a b) φ ↔ Sft_truth_d k ω x r L C a b := sft_truth_sat_l k ..
  have eq := delta (φ := φ) (sft_truth_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ X R J T) (ρ Y S K U) (Fin.cases ww (Fin.cases xy (Fin.cases rs (Fin.cases ll
      (Fin.cases cc (Fin.cases jk (Fin.cases tu (fun i => i.elim0))))))))
  exact (sat X R J T).symm.trans (eq.trans (sat Y S K U))

private theoremₛ sft_tuple_l {b f p q} (inj : M.IsSetInjectionFromTo I g B D)
    (xy) (res : M.IsRestrictionOf I f g X)
    (bb : Rd_entry_d b b g) (fix : ∀ i, M.mem i b → Rd_entry_d i i g)
    (pb : M.mem p B) (fn : Fn0_d b X p) (comp : Cp0_d b X Y p f q) : Rd_entry_d p q g := by
  obtain_dep ⟨t, _, pt⟩ := inj.1.2.2 p pb
  let ρ (A a : M.Domain) : Env M 3 := ⟨Fin.cases b (Fin.cases A (fun _ => a)), fun _ => b⟩
  let φ := fn0_m (.newest : Term 3) (.bound 1) (.bound 2)
  have sat A a : Formula.satisfies (ρ A a) φ ↔ Fn0_d b A a := fn0_sat_l Z.1 ..
  have eq := delta (φ := φ) (fn0_delta_l ..) (fn0_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ X p) (ρ Y t) (Fin.cases bb (Fin.cases xy (fun _ => pt)))
  have ft := (sat Y t).mp (eq.mp ((sat X p).mpr fn))
  have tq : t = q := by
    apply ft.ext_l Z.1 comp.1
    intro i hi
    obtain_dep ⟨a, _, y, _, ia, ay, iy⟩ := comp.2 i hi
    let ξ (x y F : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => F)), fun _ => x⟩
    let ψ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
    have at' x y F : Formula.satisfies (ξ x y F) ψ ↔ Rd_entry_d x y F := rd_entry0_sat_l Z.1 ..
    have move := delta (φ := ψ) (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [ψ])
      (ξ i a p) (ξ i y t) (Fin.cases (fix i hi) (Fin.cases ((res.2 a y).mp ay).2 (fun _ => pt)))
    exact ⟨y, (at' i y t).mp (move.mp ((at' i a p).mpr ia)), iy⟩
  exact tq ▸ pt

include Z in
private theoremₛ sft_test_transfer_l {F r p q} (cc tu) (ff : Rd_entry_d F F g) (rr : Rd_entry_d r r g) (pq : Rd_entry_d p q g) :
    Sft_at_d C T F r p ↔ Sft_at_d C U F r q := by
  let ρ (a b : M.Domain) : Env M 5 := ⟨fun i => [C,a,F,r,b].get i, fun _ => r⟩
  let φ := sft_at_m (.newest : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have sat a b : Formula.satisfies (ρ a b) φ ↔ Sft_at_d C a F r b := sft_at_sat_l Z.1 ..
  have eq := delta (φ := φ) (sft_at_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ T p) (ρ U q) (Fin.cases cc (Fin.cases tu (Fin.cases ff (Fin.cases rr (Fin.cases pq (fun i => i.elim0))))))
  exact (sat T p).symm.trans (eq.trans (sat U q))

/-- 一份原像真值表加上它的实际像足以证明限制图初等。 -/
theoremₛ sft_restriction_l {A} (hw inj) (tb : M.TransitiveSet B)
    (tr : M.TransitiveSet A) (wa : M.mem ω A) (fix : ∀ x, M.mem x A → Rd_entry_d x x g)
    (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes) (la : M.mem L A) (ca : M.mem C A)
    (xy rs jk tu)
    (h : Sft_truth_d k ω X R L C J T) :
    ∃ f, M.IsRestrictionOf I f g X ∧ Smap_d I ω c d X Y f := by
  have t := (sft_truth_transfer_l Z delta (fix ω wa) (fix L la) (fix C ca) xy rs jk tu).mp h
  obtainₛ f, res := ⟪g ↾ X⟫ using I
  have fn := fn0_of_function_l k (res.isSetFunctionFromTo inj.1 (tb X (inj.1.input_mem_of_pairMember xy)))
  have ff : Fn0_d X Y f := by
    apply fn.retarget_l
    intro x y e
    let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have mv := delta (φ := .mem .newest (.bound 1)) (.mem ..) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
      (ρ x X) (ρ y Y) (Fin.cases ((res.2 x y).mp e).2 (fun _ => xy))
    exact mv.mp (fn.bound_l e).1
  refine ⟨f, res, Sft_arrow_d.read_l Z hw prod ops codes src dst (J := J) (K := K)
    (T := T) (U := U) ⟨h.1, t.1, ff, h.2.1, t.2.1, ?_, ?_⟩⟩
  · exact fun x _ y _ z _ xz yz => inj.2 x y z ((res.2 x z).mp xz).2 ((res.2 y z).mp yz).2
  intro a ac v va F fv b bw n nw prog
  have fa := tr v (tr a (tr C ca a ac) v va) F fv
  have ba := tr ω wa b bw
  refine ⟨h.2.2 a ac v va F fv b bw n nw prog, t.2.2 a ac v va F fv b bw n nw prog, ?_⟩
  intro r rn p pj q _ fp comp
  have pq := sft_tuple_l Z delta inj xy res (fix b ba) (fun i hi => fix i (tr b ba i hi))
    (tb J (inj.1.input_mem_of_pairMember jk) p pj) fp comp
  exact sft_test_transfer_l Z delta (fix C ca) tu (fix F fa) (fix r (tr n (tr ω wa n nw) r rn)) pq

end YesMetaZFC.SetTheory.Internal
