import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemPackets
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTarski

/-! # 解释谓词与构造谓词不同时的存在式见证壳

用选中的实际见证包 P 生成单值名字的闭包 H。每次程序调用在 P 上的图
都是单值存在式，故 H 中的输入有解时，H 中已有一个解。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

def Rnm_witnesses_d (l : M.Models KP) (X R H : M.Domain) (ne : ∃ x, M.mem x X) : Prop :=
  ∀ {d} {φ : Formula 1 (d+1)}, Pr_sigma1_d φ → φ.FreeClosed →
    ∀ η : Env (smdl_structure_l (kp_pair_l l) (R := R) ne) d,
      (∀ i, M.mem (η.bound i).val H) → (∃ x, Formula.satisfies (η.push x) φ) →
        ∃ x, M.mem x.val H ∧ Formula.satisfies (η.push x) φ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (sel : Rnm_selection_d k ω c X P G) (sp : Spred_d I e X P S)
    (cv : Rd_closed_d V) (wv : M.MemberSubset ω V) (vx : M.MemberSubset V X)
    (px : M.mem p X) (hull : Rnm_hull_d k X P p V H)
local_alias "N₀" => smdl_structure_l I (R := S) sp.1.2.1
include hw oa lx sel sp cv wv vx px hull

theoremₛ Rnm_selection_d.apply_l (th : M.mem t H) (yx : M.mem y X) (ty : Rd_entry_d t y G) :
    M.mem y H := by
  have tr := ja_value_trans_l K lx
  let test : Formula 1 5 := .conj (kpair0_m .newest (.bound 1) (.bound 2))
    (kpair0_m (.bound 1) (.bound 4) (.bound 3))
  have d : test.IsDelta0 := .conj (kpair0_delta_l ..) (kpair0_delta_l ..)
  have ct : test.FreeClosed := by constructor <;> simp -implicitDefEqProofs
  let φ : Formula 1 2 := .existsE (.existsE (.existsE (.conj (.mem .newest .newest) (pr_base_m test))))
  have sig : Pr_sigma1_d φ := .existsE (.existsE (.existsE (.bounded (.conj (.predicate _) (.pure d)))))
  have cf : φ.FreeClosed := ⟨⟨rfl,rfl⟩,pr_base_closed_l _ ct⟩
  let η : Env N₀ 1 := ⟨fun _ => ⟨t,hull.sub_l _ th⟩,fun _ => ⟨t,hull.sub_l _ th⟩⟩
  apply hull.unique_value_l Z hw oa lx sp sel.closed cv wv vx px sig cf η (fun _ => th) yx
  intro z
  have row (v q w : N₀.Domain) :
      Formula.satisfies ((((η.push z).push v).push q).push w) (.conj (.mem .newest .newest) (pr_base_m test)) ↔
        M.mem w.val P ∧ KPair_d M w.val q.val v.val ∧ KPair_d M q.val t z.val := by
    refine (Formula.satisfies_conj_iff ..).trans (and_congr
      ((Formula.satisfies_mem_iff ..).trans (spred_read_l I k sp w.val w.val).1) ?_)
    rw [pr_base_sat_l I k sp tr _ _ d]
    simp only [test,Formula.satisfies_conj_iff,kpair0_sat_l Z.1]
    rfl
  simp only [φ,Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨v,q,w,h⟩
    have ⟨wp,pack,pair⟩ := (row v q w).mp h
    have qg := (sel.witness q.val).mpr ⟨_,w.property,wp,_,pack⟩
    exact sel.function.2 t z.val y ⟨_,pair,qg⟩ ty
  · intro eq
    obtain_dep ⟨q,pair,qg⟩ := ty
    obtain_dep ⟨w,wx,wp,v,pack⟩ := (sel.witness q).mp qg
    obtain ⟨qx,vy⟩ := pack.mem_l M tr wx
    exact ⟨⟨v,vy⟩,⟨q,qx⟩,⟨w,wx⟩,(row ..).mpr ⟨wp,pack,eq.symm ▸ pair⟩⟩

theoremₛ Rnm_selection_d.witnesses_l (hs : Spred_d I c X B R) :
    Rnm_witnesses_d k X R H hs.1.2.1 := by
  have tr := ja_value_trans_l K lx
  have ch := hull.rud_l Z hw oa lx sp sel.closed cv wv vx px
  have ph := hull.param_l Z hw oa lx sp sel.closed cv wv vx px
  have wh : M.MemberSubset ω H := fun i h => hull.seed_l cv vx _ (wv i h)
  intro d φ pr cf η inside ex
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,read⟩ :=
    pr_s1_query_l Z hw hs tr hull.sub_l ph pr cf η inside
  have ah := rd_sformula_mem_l Z hw ch wh ha.1
  have sh := rd_finite_seq_mem_l Z hw ch ph mw fn
  obtain_dep ⟨t,tag⟩ := rd_quad_exists_l k p a i s
  have th := tag.closed_l k ch ph ah (wh i iw) sh
  have ⟨good,has⟩ := sel.values (hull.sub_l t th) tag ha iw
  obtain ⟨x,hx⟩ := ex
  obtain_dep ⟨y,ty⟩ := has ⟨x.val,x.property,(read x).mpr hx⟩
  have ⟨yx,test⟩ := good _ ty
  exact ⟨⟨y,yx⟩,sel.apply_l Z hw oa lx sp cv wv vx px hull th yx ty,(read _).mp test⟩

end YesMetaZFC.SetTheory.InnerModel
