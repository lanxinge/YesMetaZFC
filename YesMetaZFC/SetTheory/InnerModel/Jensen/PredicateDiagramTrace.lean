import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratorFixed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramReading

/-! # 从原子图本身认回低值

若 w 是单值名字，则其值为低对象 x 当且仅当第一列对 w 和 x 的
零号名字没有反例。把实际查询行作为存在见证，就只需对原子图取一次否定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rnm_diagram_d.different_l {l : M.Models KP}
    (cv : Rd_closed_d V) (vy : M.MemberSubset V Y) (diag : Rnm_diagram_d l V Y B s E)
    (iv : M.mem i V) (one : Num_d 1 i) (wv : M.mem w V) (uv : M.mem u V)
    (xy : M.mem x Y) (zy : M.mem z Y)
    (name : Rnm_name_d l Y B s w x) (other : Rnm_name_d l Y B s u z)
    (tag : Rd_triple_d r i w u) : M.mem r E ↔ x ≠ z := by
  have row : M.mem r E ↔ Rnm_answer_d E i w u :=
    ⟨fun h => ⟨r,h,tag⟩,fun ⟨v,h,t⟩ => (pn_triple_unique_l l.1 t tag) ▸ h⟩
  refine row.trans ((diag.answer_l cv vy iv wv uv).trans
    ⟨?_,fun ne => ⟨x,xy,z,zy,.inr (.inl ⟨one,ne⟩),name.1,other.1⟩⟩)
  rintro ⟨a,ay,b,by',test,h,g⟩
  rcases test with zero | ⟨_,ne⟩ | ⟨two,_⟩
  · cases num_injective_l l zero one
  · exact name.2 _ ay h ▸ other.2 _ by' g ▸ ne
  · cases num_injective_l l two one

variable (hw : M.IsOmega ω) (tv : M.TransitiveSet V) (cv : Rd_closed_d V) (vy : M.MemberSubset V Y)
    (dst : Spred_d I e V E S) (diag : Rnm_diagram_d k V Y B s E)
    (h : Rw_hull_d k ω e V U)
local_alias "N₀" => smdl_structure_l I (R := S) dst.1.2.1
include hw tv cv vy dst diag h

theoremₛ Rnm_diagram_d.low_l (wu : M.mem w U) (xv : M.mem x V)
    (name : Rnm_name_d k Y B s w x) : M.mem x U := by
  obtain_dep ⟨a,au,zero⟩ := h.2.2.1.numeral_l k wu 0
  obtain_dep ⟨i,iu,one⟩ := h.2.2.1.numeral_l k wu 1
  let η : Env N₀ 3 := ⟨fun j => [⟨a,h.1 _ au⟩,⟨i,h.1 _ iu⟩,⟨w,h.1 _ wu⟩].get j,fun _ => ⟨x,xv⟩⟩
  have inside : ∀ j, M.mem (η.bound j).val U :=
    Fin.cases au (Fin.cases iu (Fin.cases wu (fun j => j.elim0)))
  let q : Formula 1 6 := .conj (kpair0_m (.bound 1) (.bound 3) (.bound 2))
    (rd_triple0_m .newest (.bound 4) (.bound 5) (.bound 1))
  have dq : q.IsDelta0 := .conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)
  have cq : q.FreeClosed := by constructor <;> simp -implicitDefEqProofs
  let φ : Formula 1 4 := .existsE (.existsE (.conj (pr_base_m q) (.neg (.mem .newest .newest))))
  have pr : Pr_sigma1_d φ := .existsE (.existsE (.bounded (.conj (.pure dq) (.neg (.predicate _)))))
  have cf : φ.FreeClosed := ⟨pr_base_closed_l _ cq,rfl,rfl⟩
  have read (y : N₀.Domain) : Formula.satisfies (η.push y) φ ↔ y.val = x := by
    have row (u r : N₀.Domain) :
        Formula.satisfies (((η.push y).push u).push r) (.conj (pr_base_m q) (.neg (.mem .newest .newest))) ↔
          (KPair_d M u.val a y.val ∧ Rd_triple_d r.val i w u.val) ∧ ¬ M.mem r.val E := by
      refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_
        ((Formula.satisfies_neg_iff ..).trans (not_congr ((Formula.satisfies_mem_iff ..).trans
          (spred_read_l I k dst r.val r.val).1))))
      rw [pr_base_sat_l I k dst tv _ _ dq]
      simp only [q,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_triple0_sat_l Z.1]
      rfl
    have diff {u r} (uv : M.mem u V) (code : KPair_d M u a y.val) (tag : Rd_triple_d r i w u) :=
      diag.different_l cv vy (h.1 _ iu) one (h.1 _ wu) uv (vy _ xv) (vy _ y.property) name
        (Ra_tag_d.literal_l k ⟨a,vy _ (h.1 _ au),zero,code⟩) tag
    simp only [φ,Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨u,r,ok⟩
      obtain ⟨⟨code,tag⟩,out⟩ := (row u r).mp ok
      exact (Classical.byContradiction fun ne => out ((diff u.property code tag).mpr ne) : x = y.val).symm
    · intro eq
      obtain_dep ⟨u,uv,code⟩ := cv.pair_l k (h.1 _ au) y.property
      obtain_dep ⟨r,tag⟩ := pc_triple_exists_l k i w u
      have rv := cv .triple i w u (h.1 _ iu) (h.1 _ wu) uv r (rd_triple_value_l Z.1 tag)
      exact ⟨⟨u,uv⟩,⟨r,rv⟩,(row ..).mpr ⟨⟨code,tag⟩,fun rE => (diff uv code tag).mp rE eq.symm⟩⟩
  obtain ⟨y,yu,hit⟩ := h.witnesses_l Z hw dst tv pr cf η inside ⟨⟨x,xv⟩,(read _).mpr rfl⟩
  exact (read y).mp hit ▸ yu

theoremₛ Rnm_diagram_d.pull_l (hull : Rnm_hull_d k Y B s U H) :
    ∀ x, M.mem x V → (M.mem x H ↔ M.mem x U) := by
  intro x xv
  refine ⟨?_,hull.seed_l h.2.2.1 (fun _ t => vy _ (h.1 _ t)) x⟩
  intro xh
  balance [diag.low_l] via [(hull x).mp xh]

end YesMetaZFC.SetTheory.InnerModel
