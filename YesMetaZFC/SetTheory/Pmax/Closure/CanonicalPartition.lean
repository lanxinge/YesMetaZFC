import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalWellOrder

/-! # 将原条件的 Ulam 正集送入同一个泛型扩张 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

private set_predicate Cl_ulam_grid0_d / cl_ulam_grid0_m (Ω ω J L P F) in M :=
  ⟪(∀ i ∈ Ω, ∀ n ∈ ω, ∃ p ∈ L, kpair0_sat_l(p,i,n)) ∧ Fn0_d(L,P,F) ∧
    (∀ p ∈ L, ∀ A ∈ P, rd_entry0_sat_l(p,A,F) → A ⊆ Ω ∧ ¬ A ∈ J) ∧
    ∀ p ∈ L, ∀ q ∈ L, ∀ A ∈ P, ∀ B ∈ P,
      rd_entry0_sat_l(p,A,F) ∧ rd_entry0_sat_l(q,B,F) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,q) →
        Cl_pair_disjoint_d(A,B)⟫

private theorem cl_ulam_grid0_delta_l {n} (Ω ω J L P F : Term n) : (cl_ulam_grid0_m Ω ω J L P F).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))) <| .conj (fn0_delta_l ..) <|
    .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.conj (.atom ..) (.neg (.mem ..)))))) <|
    .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.neg (.atom ..)))) (.forallMem _ (.neg (.mem ..)))))))

private set_predicate Cl_ulam_column_d / cl_ulam_column_m (i n A F) in M :=
  ⟪∃ p, kpair0_sat_l(p,i,n) ∧ rd_entry0_sat_l(p,A,F)⟫

variable (W : M.Models ZF) (Z : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l K

/-- 某一条泛型原根的 Ulam 矩阵给出 Ω 个实际互不相交的平稳块。 -/
theorem cl_generic_ulam_l {ω Ω z p : M.Domain} {G : M.Domain → Prop} {j : M.Domain → E.Domain}
    {A T Q F H u Y J NS : E.Domain}
    (ji : Function.Injective j) (jf : ∀ x y, E.mem y (j x) ↔ ∃ b, M.mem b x ∧ j b = y)
    (hw : M.IsOmega ω) (ow : E.IsOmega (j ω)) (wΩ : E.mem (j ω) (j Ω))
    (S : Co_pmax_condition_d W ω Ω z p) (root : Co_generic_root_d W Z j G A S T Q F H u Y)
    (jJ : Rd_entry_d (j S.J.val) J u) (trace : Co_ns_trace0_d J Y NS) :
    ∃ f B C, Id_pos_d (j Ω) NS B ∧ Id_pos_d (j Ω) NS C ∧ Cl_pair_disjoint_d B C ∧
      (∀ i, E.mem i (j Ω) → ∃ S, Rd_entry_d i S f) ∧
      (∀ i S, Rd_entry_d i S f → Id_pos_d (j Ω) NS S) ∧
      (∀ i l S T, Rd_entry_d i S f → Rd_entry_d l T f → i ≠ l → Cl_pair_disjoint_d S T) := by
  obtain_dep ⟨L,P,H₀,prod,_,hf,pos,apart⟩ := S.ulam_l W hw
  let N := smdl_structure_l (kp_pair_l k) (R := S.R) S.src.1.2.1
  let e₀ : N.Domain → M.Domain := Subtype.val
  have e₁ : Function.Injective e₀ := fun _ _ h => Subtype.ext h
  have full := smem_full_l (kp_pair_l k) S.src S.transitive
  let e : N.Domain → E.Domain := fun a => j (e₀ a)
  have ei : Function.Injective e := ji.comp e₁
  have ef a y : E.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y := by
    constructor
    · intro h
      obtain ⟨x,xa,rfl⟩ := (jf (e₀ a) y).mp h
      obtain ⟨b,ba,rfl⟩ := (full a x).mp xa
      exact ⟨b,ba,rfl⟩
    · rintro ⟨b,ba,rfl⟩
      exact (jf (e₀ a) _).mpr ⟨e₀ b,(full a (e₀ b)).mpr ⟨b,ba,rfl⟩,rfl⟩
  have old : Cl_ulam_grid0_d S.k S.w S.J L P H₀ := by
    refine ⟨?_,hf,fun p _ A _ pA => pos p A pA |>.1,?_⟩
    · intro a ha n hn
      obtain_dep ⟨p,pair⟩ := (kp_pair_l S.kpD).total a n
      exact ⟨p,(prod p).mpr ⟨a,ha,n,hn,pair⟩,pair⟩
    · exact fun a _ b _ X _ Y _ h => apart a b X Y h.1 h.2.1 h.2.2
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,tr,sm,cone,_,zu,ku,_,_,_⟩ := root.terminal
  have src := image_smem_l j ji jf k K S.src
  have map := cone.elementary _ _ _ _ _ zu root.history.first src.1
  have send (a : N.Domain) := map.1.1.2.2 (e a) ((image_member_l j ji jf).mpr a.property)
  obtain_dep ⟨L',_,aL⟩ := send L
  obtain_dep ⟨P',_,aP⟩ := send P
  obtain_dep ⟨F',_,aF⟩ := send H₀
  have wS : M.mem ω S.D := by simpa only [S.omega_eq] using S.w.property
  have ww : E.mem (j ω) (j S.D) := (image_member_l j ji jf).mpr wS
  have wfix : Rd_entry_d (j ω) (j ω) u := map.omega_l I Z ow (image_transitive_l j jf S.transitive) tr src sm ww
  have kω : Rd_entry_d (e S.w) (j ω) u := by simpa only [e,e₀,S.omega_eq] using wfix
  let ρ : Env N 6 := ⟨Fin.cases S.k (Fin.cases S.w (Fin.cases S.J (Fin.cases L (Fin.cases P (fun _ => H₀))))),fun _ => L⟩
  let η : Env E 6 := ⟨Fin.cases (j Ω) (Fin.cases (j ω) (Fin.cases J (Fin.cases L' (Fin.cases P' (fun _ => F'))))),fun _ => L'⟩
  let φ : Formula 1 6 := cl_ulam_grid0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have moved := smap_delta_l I Z ow (image_transitive_l j jf S.transitive) tr src sm map φ
    (cl_ulam_grid0_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) (cl_ulam_grid0_delta_l ..)
    (image_env_l e ρ) η (Fin.cases ku (Fin.cases kω (Fin.cases jJ (Fin.cases aL (Fin.cases aP (fun _ => aF))))))
  have new : Cl_ulam_grid0_d (j Ω) (j ω) J L' P' F' := (cl_ulam_grid0_sat_l Z.1 η ..).mp
    (moved.mp ((delta0_image_l e ei ef (cl_ulam_grid0_delta_l ..) ρ).mp ((cl_ulam_grid0_sat_l S.kpD.1 ρ ..).mpr old)))
  obtain_dep ⟨grid,fn,positive,disjoint⟩ := new
  obtain_dep ⟨o,empty,ow₀⟩ := ow.1.1
  obtain_dep ⟨n,one,iw⟩ := ow.1.2 o ow₀
  have ωn : E.mem n (j Ω) := root.history.diagram.order.ordinal.transitive (j ω) wΩ n iw
  have ωo : E.mem o (j Ω) := root.history.diagram.order.ordinal.transitive (j ω) wΩ o ow₀
  have distinct : o ≠ n := fun eq => KP.mem_irrefl_d K n (eq ▸ one.predecessor_mem)
  let σ : Env E 2 := ⟨Fin.cases o (fun _ => F'),fun _ => F'⟩
  let ψ : BinarySchema 2 := {code := closedₛ cl_ulam_column_m (.bound 1) (.bound 2) .newest (.bound 3)}
  have read i S : ψ.denote σ i S ↔ ∃ p, KPair_d E p i o ∧ Rd_entry_d p S F' :=
    readₛ cl_ulam_column_sat_l Z.1 ((σ.push i).push S) ..
  obtain_dep ⟨f,ff,readF⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ σ (source := j Ω) (target := P')
    (fun i iΩ => by
      obtain_dep ⟨p,pL,pair⟩ := grid i iΩ o ow₀
      obtain_dep ⟨S,_,pS⟩ := fn.2.1 p pL
      exact ⟨S,(read i S).mpr ⟨p,pair,pS⟩⟩)
    (fun i _ S T is it => by
      obtain_dep ⟨p,pi,ps⟩ := (read i S).mp is
      obtain_dep ⟨q,qi,qt⟩ := (read i T).mp it
      exact (fn0_function_l K fn).1.2 p S T ps (kpair_unique_l E Z.1 pi qi ▸ qt))
    (fun i S _ is => ((read i S).mp is).elim fun _ h => (fn.bound_l h.2).2)
  have recover {i S} (is : Rd_entry_d i S f) := (read i S).mp ((readF i S).mp is).2
  have real {p S} (ps : Rd_entry_d p S F') : Id_pos_d (j Ω) NS S := by
    obtain_dep ⟨pL,sP⟩ := fn.bound_l ps
    obtain ⟨sΩ,nJ⟩ := positive p pL S sP ps
    exact ⟨sΩ,fun sNS => nJ (trace.2 S (rd_entry_transitive_l tr (map.1.1.output_mem_of_pairMember aF) ps).2 sNS)⟩
  have separated {i l S T} (is : Rd_entry_d i S f) (lt : Rd_entry_d l T f) (ne : i ≠ l) : Cl_pair_disjoint_d S T := by
    obtain_dep ⟨p,pi,pS⟩ := recover is
    obtain_dep ⟨q,ql,qT⟩ := recover lt
    obtain_dep ⟨pL,sP⟩ := fn.bound_l pS
    obtain_dep ⟨qL,tP⟩ := fn.bound_l qT
    exact disjoint p pL q qL S sP T tP ⟨pS,qT,fun eq => ne (kpair_injective_l E pi (eq.symm ▸ ql)).1⟩
  obtain_dep ⟨B,_,oB⟩ := ff.2.2 o ωo
  obtain_dep ⟨C,_,nC⟩ := ff.2.2 n ωn
  refine_pack ⟨f,B,C,?_,?_,separated oB nC distinct,fun i hi => (ff.2.2 i hi).imp fun _ h => h.2,?_,fun _ _ _ _ => separated⟩
  · obtain_dep ⟨_,_,h⟩ := recover oB
    exact real h
  · obtain_dep ⟨_,_,h⟩ := recover nC
    exact real h
  · intro i S h
    obtain_dep ⟨_,_,ps⟩ := recover h
    exact real ps

end YesMetaZFC.SetTheory.Pmax
