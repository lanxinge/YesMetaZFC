import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpansion

/-! # 用固定列同时保存原谓词和两张真值图

只有原谓词和两张图的无参数定义参与合并。标号是固定自然数，
故所得谓词仍由一个不带参数的存在式定义。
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

theoremₛ pr_s1_or_l {d} {φ ψ : Formula 1 d}
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) (hg : Pr_sigma1_d ψ) (cg : ψ.FreeClosed) :
    ∃ δ : Formula 1 d, Pr_sigma1_d δ ∧ δ.FreeClosed ∧
      ∀ {N : Structure.{u}} (η : Env N d), Formula.satisfies η δ ↔ Formula.satisfies η φ ∨ Formula.satisfies η ψ := by
  induction hf with
  | bounded h =>
    induction hg with
    | bounded g => exact ⟨_,.bounded (.disj h g),⟨cf,cg⟩,fun _ => Formula.satisfies_disj_iff ..⟩
    | @existsE d ψ g ih =>
      rename_i φ
      obtain ⟨a,ha,ca,read⟩ := ih (show Pr_delta_d φ.weaken from h.bind_l (fun i => .bound i.succ))
        ((Definitional.Formula.freeClosed_weaken φ).mpr cf) cg
      refine ⟨.existsE a,.existsE ha,ca,fun η => ?_⟩
      have row x : Formula.satisfies (η.push x) a ↔ Formula.satisfies η φ ∨ Formula.satisfies (η.push x) ψ := by
        rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
        rfl
      simp only [Formula.satisfies_exists_iff,row]
      exact ⟨fun ⟨x,g⟩ => g.imp_right (fun t => ⟨x,t⟩),
        fun g => g.elim (fun t => ⟨η.free 0,.inl t⟩) (fun ⟨x,t⟩ => ⟨x,.inr t⟩)⟩
  | @existsE d φ h ih =>
    obtain ⟨a,ha,ca,read⟩ := ih (ψ := ψ.weaken) cf (hg.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken ψ).mpr cg)
    refine ⟨.existsE a,.existsE ha,ca,fun η => ?_⟩
    have row x : Formula.satisfies (η.push x) a ↔ Formula.satisfies (η.push x) φ ∨ Formula.satisfies η ψ := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    simp only [Formula.satisfies_exists_iff,row]
    exact ⟨fun ⟨x,g⟩ => g.imp_left (fun t => ⟨x,t⟩),
      fun g => g.elim (fun ⟨x,t⟩ => ⟨x,.inl t⟩) (fun t => ⟨η.free 0,.inr t⟩)⟩

def Rwc_s1_d {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} (hs : Spred_d I c Y B R)
    (P : M.Domain) : Prop :=
  ∃ φ : Formula 1 1, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ η : Env (smdl_structure_l I (R := R) hs.1.2.1) 1,
      Formula.satisfies η φ ↔ M.mem (η.bound 0).val P

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hs : Spred_d I c Y B R)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hs

theoremₛ Rwc_s1_d.union_l (left : Rwc_s1_d hs P) (right : Rwc_s1_d hs Q)
    (join : ∀ x, M.mem x E ↔ M.mem x P ∨ M.mem x Q) : Rwc_s1_d hs E := by
  obtain ⟨φ,hφ,cφ,a⟩ := left
  obtain ⟨ψ,hψ,cψ,b⟩ := right
  obtain ⟨δ,hδ,cδ,read⟩ := pr_s1_or_l hφ cφ hψ cψ
  exact ⟨δ,hδ,cδ,fun η => (read η).trans ((or_congr (a η) (b η)).trans (join _).symm)⟩

variable (ty : M.TransitiveSet Y)
include ty

theoremₛ Rwc_s1_d.tag_l (defP : Rwc_s1_d hs P) (j : Nat) :
    ∃ G, Rwc_s1_d hs G ∧ M.MemberSubset G Y ∧ Rnm_tagged_d j Y P G ∧
      ∀ w, M.mem w G → ∃ v, Ra_tag_d j Y w v := by
  obtainₛ G,cut := ⟪w ∈ Y | rnm_mark_sat_l[j] (Y,P,w)⟫
  refine ⟨G,?_,fun w h => ((cut w).mp h).1,fun v vy w wy tag => (cut w).trans
    ⟨fun ⟨_,_,_,t,h⟩ => (t.unique_l k tag).2 ▸ h,fun h => ⟨wy,v,vy,tag,h⟩⟩,?_⟩
  · obtain ⟨φ,hφ,cφ,read⟩ := defP
    let key : Formula 1 3 := .conj (num0_m j (.bound 1)) (kpair0_m (.bound 2) (.bound 1) .newest)
    have dk : key.IsDelta0 := .conj (num0_delta_l ..) (kpair0_delta_l ..)
    have ck : key.FreeClosed := ⟨by simp -implicitDefEqProofs,kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩
    let arg : Fin 1 → Term 3 := fun _ => .newest
    obtain ⟨ψ,hψ,cψ,test⟩ := pr_s1_guard_l (.pure dk) (pr_base_closed_l _ ck) (hφ.bind_l arg)
      ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cφ)
    refine ⟨_,.existsE (.existsE hψ),cψ,fun η => ?_⟩
    have row (i v : N₀.Domain) : Formula.satisfies ((η.push i).push v) ψ ↔
        (Num_d j i.val ∧ KPair_d M (η.bound 0).val i.val v.val) ∧ M.mem v.val P := by
      let ξ := (η.push i).push v
      refine (test ξ).trans (and_congr ?_ ((Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ ξ .newest arg).trans (read _)))
      exact (pr_base_sat_l I k hs ty ξ key dk).trans ((Formula.satisfies_conj_iff ..).trans
        (and_congr (num0_sat_l Z.1 j _ (.bound 1)) (kpair0_sat_l Z.1 _ (.bound 2) (.bound 1) .newest)))
    simp only [Formula.satisfies_exists_iff,row]
    refine Iff.trans ?_ (cut _).symm
    exact ⟨fun ⟨i,v,h,g⟩ => ⟨(η.bound 0).property,v.val,v.property,⟨i.val,i.property,h⟩,g⟩,
      fun ⟨_,v,vy,⟨i,iy,h⟩,g⟩ => ⟨⟨i,iy⟩,⟨v,vy⟩,h,g⟩⟩
  · intro w wg
    obtain_dep ⟨_,v,_,tag,_⟩ := (cut w).mp wg
    exact ⟨v,tag⟩

theoremₛ Rwc_s1_d.columns_l (left : Rwc_s1_d hs P) (right : Rwc_s1_d hs Q) :
    ∃ E, M.MemberSubset E Y ∧ Rwc_s1_d hs E ∧ Rnm_tagged_d 0 Y B E ∧
      Rnm_tagged_d 1 Y P E ∧ Rnm_tagged_d 2 Y Q E := by
  have base : Rwc_s1_d hs B := ⟨_,.bounded (.predicate .newest),⟨rfl,rfl⟩,fun η =>
    (Formula.satisfies_mem_iff ..).trans (spred_read_l I k hs (η.bound 0).val (η.bound 0).val).1⟩
  obtain_dep ⟨D,d,ds,r,h⟩ := base.tag_l Z hs ty 0
  obtain_dep ⟨F,f,fs,s,g⟩ := left.tag_l Z hs ty 1
  obtain_dep ⟨G,b,gs,t,u⟩ := right.tag_l Z hs ty 2
  obtainₛ W,both := ⟪D ∪ F⟫
  obtainₛ E,all := ⟪W ∪ G⟫
  have law x := (all x).trans (or_congr_left (both x))
  have ne {n m : Nat} {x y H} (tag : Ra_tag_d n Y x y) (read : ∀ w, M.mem w H → ∃ v, Ra_tag_d m Y w v)
      (diff : n ≠ m) : ¬ M.mem x H := fun hx => (read x hx).elim fun _ h => diff (tag.unique_l k h).1
  refine ⟨E,fun x hx => ((law x).mp hx).elim (fun q => q.elim (ds x) (fs x)) (gs x),
    (d.union_l Z hs f both).union_l Z hs b all,?_,?_,?_⟩
  · intro y yy x xy tag
    exact (law x).trans ((or_iff_left (ne tag u (by decide))).trans
      ((or_iff_left (ne tag g (by decide))).trans (r _ yy _ xy tag)))
  · intro y yy x xy tag
    exact (law x).trans ((or_iff_left (ne tag u (by decide))).trans
      ((or_iff_right (ne tag h (by decide))).trans (s _ yy _ xy tag)))
  · intro y yy x xy tag
    exact (law x).trans ((or_iff_right (not_or.mpr ⟨ne tag h (by decide),ne tag g (by decide)⟩)).trans
      (t _ yy _ xy tag))

end YesMetaZFC.SetTheory.InnerModel
