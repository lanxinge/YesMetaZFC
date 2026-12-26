import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftRaw
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Los
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftCollapse

/-! # 坍塌后的带谓词一级移位
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' g P P' i x y a b δ A V z h H : M.Domain}
variable {F F' q p u v B B' J L s c' U G N ξ V' H' U' A' ρ τ : M.Domain}
variable {S' π L' G' R' p' q' K J' l e' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift
variable (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s)
    (src : Eu_quot_d k ω c X A R d H P L F G V U J c' A' R' g)
    (dst : Eu_quot_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' h)
    (motion : Ej_motion_d shift L L' s G G' N)
include inj push src dst motion

/-- 比较两对名字的坍塌值，得到相等当且仅当相等。 -/
theoremₛ Ej_motion_d.equal_l (xy : Ew_pair_d J N J' x y) (uv : Ew_pair_d J N J' u v) :
    x = u ↔ y = v := by
  haveₛ⟨p,q,px,pq,qy⟩ := xy
  haveₛ⟨p',q',pu,pq',qv⟩ := uv
  haveₛ⟨_,_,oa,lx,old⟩ := src.order
  haveₛ⟨_,_,ob,ly,new⟩ := dst.order
  have sep := src.source.separates_l Z src.measures oa lx old
  have other := dst.source.separates_l Z dst.measures ob ly new
  have cmp := motion.compare_l Z shift src.measures inj push src.raw dst.raw dst.measures pq pq' true
  exact (src.raw.equal_l Z src.source.omega src.measures sep src.collapse px pu).trans
    (cmp.trans (dst.raw.equal_l Z dst.source.omega dst.measures other dst.collapse qy qv).symm)

/-- 通过两边的一级 Łoś 定理，在坍塌值上比较任意带谓词的一级存在式。 -/
theoremₛ Ej_motion_d.first_l {l : Nat} {φ : Formula 1 l} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    (η : Env (smdl_structure_l I (R := R') src.target.1.2.1) l)
    (ξ : Env (smdl_structure_l I (R := S') dst.target.1.2.1) l)
    (vals : ∀ i, Ew_pair_d J N J' (η.bound i).val (ξ.bound i).val) :
    Formula.satisfies η φ ↔ Formula.satisfies ξ φ := by
  haveₛ⟨ps,left⟩ := ew_tuple_l fun i => vals i
  haveₛ⟨qs,reps⟩ := ew_tuple_l left
  have a i := (reps i).1
  have b i := (reps i).2.2
  have nodes i := (src.raw.node _).mp (src.collapse.function.bound_l (a i)).1
  have next i := (dst.raw.node _).mp (dst.collapse.function.bound_l (b i)).1
  have move i := motion.2 (reps i).2.1
  have form : Rj_form_d shift.src.model shift.dst.model
      (Rs_sat_d src.source.model φ) (Rs_sat_d dst.source.model φ) :=
    ⟨φ,pr,hc,fun ρ => (rs_sat_iff_l src.source.model hc ρ).symm,
      fun ρ => (rs_sat_iff_l dst.source.model hc ρ).symm⟩
  have agree := shift.truth_l Z src.measures inj push nodes next move (form.raise_l Z shift.lang) dst.measures
  exact (src.los_l Z (η := η) (ps := ps) a pr hc).trans
    (agree.trans (dst.los_l Z (η := ξ) (ps := qs) b pr hc).symm)

/-- 坍塌后的移位图按名字取像，双向保持一级存在式。 -/
theoremₛ Ej_motion_d.collapse_l :
    ∃ τ, Ew_square_d J N J' τ ∧ Spred_s1map_d I c' R' e' S' τ src.target.1 dst.target.1 := by
  have same {x y u v} (xy : Ew_pair_d J N J' x y) (uv : Ew_pair_d J N J' u v) :=
    motion.equal_l Z shift inj push src dst xy uv
  obtainₛ τ,fn,read := ⟪x ∈ U ↦ y ∈ U' | Ew_pair_d(J,N,J',x,y)⟫ using I
  case total =>
    intro x xu
    haveₛ⟨p,pg,px⟩ := src.collapse.onto _ xu
    haveₛ⟨q,qg,pq⟩ := motion.1.2.1 _ pg
    haveₛ⟨y,_,qy⟩ := dst.collapse.function.2.1 _ qg
    exact ⟨y,p,q,px,pq,qy⟩
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,qy⟩
    exact (dst.collapse.function.bound_l qy).2
  case unique =>
    intro x _ y z a b
    exact (same a b).mp rfl
  have sq : Ew_square_d J N J' τ := fun x y =>
    (read x y).trans (and_iff_right_of_imp fun ⟨_,_,px,_⟩ => (src.collapse.function.bound_l px).2)
  refine ⟨τ,sq,⟨fn,?_⟩,?_⟩
  · intro x y z xz yz
    exact (same ((sq _ _).mp xz) ((sq _ _).mp yz)).mpr rfl
  intro l φ hc pr η ξ vals
  exact motion.first_l Z shift inj push src dst pr hc η ξ fun i => (sq _ _).mp (vals i)

end YesMetaZFC.SetTheory.LargeCardinal
