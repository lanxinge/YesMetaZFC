import YesMetaZFC.SetTheory.Ideal.ClubClosure
import YesMetaZFC.SetTheory.Card.RegularSmallUnion
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 在序数内补齐有限余数窗口 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_omega_window_d / oc_omega_window_m (ω j x) in M using I :=
  ⟪∃ n ∈ ω, ∃ p, Formula.satisfies_isOrdinalMultiplication_iff(p,ω,j) ∧
    Formula.satisfies_isOrdinalAddition_iff(x,p,n)⟫

set_predicate Oc_window_hull_d / oc_window_hull_m (ω α A B) in M using I :=
  ⟪∀ y, y ∈ B ↔ y ∈ α ∧ ∃ x ∈ A, ∃ j, Formula.satisfies_isOrdinal_iff(j) ∧
    Oc_omega_window_d(ω,j,x) ∧ Oc_omega_window_d(ω,j,y)⟫

private set_predicate Oc_window_row_d / oc_window_row_m (ω α x S) in M using I :=
  ⟪∃ j, Formula.satisfies_isOrdinal_iff(j) ∧ Oc_omega_window_d(ω,j,x) ∧
    ∀ y, y ∈ S ↔ y ∈ α ∧ Oc_omega_window_d(ω,j,y)⟫

private set_predicate Oc_window_index_d / oc_window_index_m (ω j y n) in M using I :=
  ⟪n ∈ ω ∧ ∃ p, Formula.satisfies_isOrdinalMultiplication_iff(p,ω,j) ∧
    Formula.satisfies_isOrdinalAddition_iff(y,p,n)⟫

/-- 补齐各点的 ω 窗口仍是小集，并保证后继点的前驱也在其中。 -/
theorem oc_window_hull_l (Z : M.Models ZFC) {ω κ α A μ} (hw : M.IsOmega ω)
    (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (ao : M.IsOrdinal α) (sub : M.MemberSubset A α) (mk : M.mem μ κ) (size : M.CardinalLessOrEqual I A μ) :
    ∃ B, Oc_window_hull_d I ω α A B ∧ M.MemberSubset A B ∧
      (∀ y x, M.mem y B → M.SuccessorOf y x → M.mem x B) ∧
      ∃ a, M.mem a κ ∧ M.CardinalLessOrEqual I B a := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let wo := hw.isOrdinal kp
  obtain ⟨z,_,zw⟩ := hw.1.1
  have div {j x} (jo : M.IsOrdinal j) (hx : Oc_omega_window_d I ω j x) :
      ∃ n, M.IsOrdinalDivision I x ω j n :=
    hx.imp fun n ⟨nw,p,pj,xp⟩ => ⟨jo,nw,p,pj,xp⟩
  have window {x j k} (xo : M.IsOrdinal x) (jo : M.IsOrdinal j) (ko : M.IsOrdinal k)
      (hx : Oc_omega_window_d I ω j x) (hy : Oc_omega_window_d I ω k x) : j = k := by
    obtain ⟨_,_,_,un⟩ := ZF.ordinalDivision_existsUnique_pair h I xo wo ⟨z,zw⟩
    obtain ⟨n,hn⟩ := div jo hx
    obtain ⟨m,hm⟩ := div ko hy
    exact ((un j n hn).1).trans ((un k m hm).1).symm
  let φ : BinarySchema 2 := {code := closedₛ (oc_window_row_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push α
  have sat x S : φ.denote ρ x S ↔ Oc_window_row_d I ω α x S := readₛ oc_window_row_sat_l I h.1 ..
  obtain ⟨_,F,ff,fr⟩ := ZFC.collect_choice_l I Z φ ρ A (by
    intro x ax
    obtain ⟨j,n,⟨jo,nw,p,pj,xp⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair h I (ao.mem (sub x ax)) wo ⟨z,zw⟩
    let ψ : UnarySchema 2 := {code := closedₛ (oc_omega_window_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
    let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push j
    have sat' y : ψ.denote η y ↔ Oc_omega_window_d I ω j y := readₛ oc_omega_window_sat_l I h.1 ..
    obtain ⟨S,ss⟩ := ZF.separation_exists_d h ψ η α
    exact ⟨S,(sat x S).mpr ⟨j,jo,⟨n,nw,p,pj,xp⟩,fun y => (ss y).trans (and_congr_right fun _ => sat' y)⟩⟩)
  have row x S (xs : M.PairMember I x S F) := (sat x S).mp (fr x S xs)
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I ff.1 ff.2.1
  obtain ⟨B,bu⟩ := KP.exists_union kp R
  have view : Oc_window_hull_d I ω α A B := by
    intro y
    constructor
    · intro yb
      obtain ⟨S,sr,ys⟩ := (bu y).mp yb
      obtain ⟨x,xs⟩ := (rr S).mp sr
      obtain ⟨j,jo,xj,ss⟩ := row x S xs
      exact ⟨((ss y).mp ys).1,x,ff.input_mem_of_pairMember xs,j,jo,xj,((ss y).mp ys).2⟩
    · rintro ⟨yα,x,xa,j,jo,xj,yj⟩
      obtain ⟨S,_,xs⟩ := ff.2.2 x xa
      obtain ⟨k,ko,xk,ss⟩ := row x S xs
      have eq := window (ao.mem (sub x xa)) jo ko xj xk
      exact (bu y).mpr ⟨S,(rr S).mpr ⟨x,xs⟩,(ss y).mpr ⟨yα,eq ▸ yj⟩⟩
  refine ⟨B,view,?_,?_,?_⟩
  · intro x xa
    obtain ⟨S,_,xs⟩ := ff.2.2 x xa
    obtain ⟨j,jo,xj,ss⟩ := row x S xs
    exact (bu x).mpr ⟨S,(rr S).mpr ⟨x,xs⟩,(ss x).mpr ⟨sub x xa,xj⟩⟩
  · intro y x yb yx
    obtain ⟨yα,a,aa,j,jo,aj,yj⟩ := (view y).mp yb
    have xα := ao.transitive y yα x yx.predecessor_mem
    obtain ⟨k,n,⟨ko,nw,p,pk,xp⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair h I (ao.mem xα) wo ⟨z,zw⟩
    obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
    have ym := (ZF.ordinalAddition_successor_iff h I (wo.mem nw) mn).mpr ⟨x,xp,yx⟩
    have eq := window (ao.mem yα) ko jo ⟨m,mw,p,pk,ym⟩ yj
    exact (view x).mpr ⟨xα,a,aa,j,jo,aj,eq ▸ ⟨n,nw,p,pk,xp⟩⟩
  · have fR : M.IsSetFunctionFromTo I F A R := ⟨ff.1,ff.2.1,fun x xa => (ff.2.2 x xa).imp fun S h =>
      ⟨(rr S).mpr ⟨x,h.2⟩,h.2⟩⟩
    have rs := ZF.ordinal_image_bound_l I h (reg.isCardinal.1.mem mk) size fR
      (fun S sr => ((rr S).mp sr).imp fun x xs => ⟨ff.input_mem_of_pairMember xs,xs⟩)
    refine ZFC.regular_small_union_l I Z hw wk reg mk rs bu (fun S sr => ⟨ω,wk,?_⟩)
    obtain ⟨x,xs⟩ := (rr S).mp sr
    obtain ⟨j,jo,xj,ss⟩ := row x S xs
    let θ : BinarySchema 2 := {code := closedₛ (oc_window_index_m (𝒞 := 𝒞)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
    let δ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push j
    have sat' y n : θ.denote δ y n ↔ Oc_window_index_d I ω j y n :=
      readₛ oc_window_index_sat_l I h.1 ..
    obtain ⟨g,gf,gr⟩ := ZF.exists_setFunctionFromTo_of_denote h I θ δ (source := S) (target := ω)
      (fun y ys => ((ss y).mp ys).2.imp fun n hn => (sat' y n).mpr hn)
      (fun y ys n n' hn hn' => by
        obtain ⟨nw,p,pj,yp⟩ := (sat' y n).mp hn
        obtain ⟨nw',p',pj',yp'⟩ := (sat' y n').mp hn'
        exact (ZF.ordinalMultiplication_block_coordinates_unique h I wo ⟨z,zw⟩ jo jo pj pj' nw nw' yp yp').2)
      (fun y n _ hn => ((sat' y n).mp hn).1)
    refine ⟨g,gf,fun y v n yn vn => ?_⟩
    obtain ⟨nw,p,pj,yp⟩ := (sat' y n).mp ((gr y n).mp yn).2
    obtain ⟨_,p',pj',vp⟩ := (sat' v n).mp ((gr v n).mp vn).2
    obtain ⟨_,_,un⟩ := ZF.ordinalMultiplication_existsUnique h I ω jo
    have eq := (un p pj).trans (un p' pj').symm
    subst p'
    obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique h I p (wo.mem nw)
    exact (un y yp).trans (un v vp).symm

end YesMetaZFC.SetTheory.Ideal
