import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryUpdate

/-! # 保留低级见证的序列解码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R j i x y a b δ A n z h q p u v w α η w' N : M.Domain}
variable {p' q' K : M.Domain}

variable (k : M.Models KP) (o : Bool) in
/-- 解码时只改变默认值的参数部分。整表见证 w 在两边相同。 -/
set_predicate Rz_decode_d / rz_decode_m (x y δ) in M using k,k.1,o :=
  ⟪(KP.ord0_sat_l(y) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
    ∃ a ∈ x, ∃ p ∈ a, ∃ b ∈ x, ∃ w ∈ b, kpair0_sat_l(x,p,w) ∧
      ∃ c ∈ y, ∃ q ∈ c, kpair0_sat_l(y,q,w) ∧ Rz_op_d(p,q,δ)⟫

theoremₛ rz_decode_delta_l {n} (o : Bool) (x y δ : Term n) : (rz_decode_m o x y δ).IsDelta0 := by
  refine .disj (.conj (KP.ord0_delta_l ..) (.atom ..)) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (rz_op_delta_l ..))))

theoremₛ Rz_op_d.shift_l (k : M.Models KP) {o : Bool} (ord : M.IsOrdinal α)
    (op : Rz_op_d o p q δ) (pw : KPair_d M u p w) (qw : KPair_d M v q w) :
    Rp_shift_d (Rz_decode_d o) α δ u v := by
  constructor
  · refine fun z hz x => ⟨?_,fun h => .inl ⟨ord.mem hz,h⟩⟩
    rintro (⟨_,eq⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pair,_⟩)
    · exact eq
    exact (pair.not_transitive_l M (KP.mem_irrefl_d k) (ord.mem hz).transitive).elim
  intro x
  constructor
  · rintro (⟨ov,_⟩ | ⟨_,_,p',_,_,_,w',_,pw',_,_,q',_,qw',other⟩)
    · exact (qw.not_transitive_l M (KP.mem_irrefl_d k) ov.transitive).elim
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qw qw'
    obtain rfl := op.unique_l k other
    exact kpair_unique_l M k.1 pw' pw
  rintro rfl
  haveₛ⟨a,ax,pa⟩ := (kpair_union_l M pw _).mpr (.inl rfl)
  haveₛ⟨b,bx,wb⟩ := (kpair_union_l M pw _).mpr (.inr rfl)
  haveₛ⟨c,cy,qc⟩ := (kpair_union_l M qw _).mpr (.inl rfl)
  exact .inr ⟨a,ax,p,pa,b,bx,w,wb,pw,c,cy,q,qc,qw,op⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rz_reader_l (tr : M.TransitiveSet X) (hs : Spred_d I c X A R) (o : Bool) :
    ∃ φ : Sb_src 3, Sbc_reader_d φ X A (Rz_decode_d o) := by
  let ψ := rz_decode_m o (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have hψ : ψ.IsDelta0 := rz_decode_delta_l ..
  have cψ : ψ.FreeClosed := by closedₛ
  haveₛ⟨p,read⟩ := pr_delta_src_l I k (.pure hψ) (pr_base_closed_l _ cψ)
  refine ⟨p,?_⟩
  intro x y u xx yx ux
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 3 := envₛ[⟨x,xx⟩,⟨y,yx⟩,⟨u,ux⟩]
  have eq : (fun i => (η.bound i).val) = fun j => [x,y,u].get j := by rowₛ
  have ok := read hs tr η
  rw [eq] at ok
  exact ok.trans ((pr_base_sat_l I k hs tr η ψ hψ).trans (rz_decode_sat_l k o _ (.bound 0) (.bound 1) (.bound 2)))

end YesMetaZFC.SetTheory.InnerModel
