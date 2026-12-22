import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTaggedRelations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedWitnessHull

/-! # 一份见证壳同时对多种查询封闭

给定壳内的有限个实参，若有对象 x 和一个谓词中的记录 w 通过有界检查，
就有这样的 x 属于壳。各个谓词分别带标号，共享同一批种子和同一序数界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

def Rnm_search_d (X H G : M.Domain) : Prop :=
  ∀ {d} (φ : Delta0BinarySchema d) (η : Env M d), (∀ i, M.mem (η.bound i) H) →
    (∃ x, M.mem x X ∧ ∃ w, M.mem w X ∧ M.mem w G ∧ φ.denote η x w) →
    ∃ x, M.mem x H ∧ ∃ w, M.mem w X ∧ M.mem w G ∧ φ.denote η x w

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) (hx : M.MemberSubset H X)
    (witness : Rnm_witnesses_d k X R H hs.1.2.1)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hs tr hx witness

theoremₛ Rnm_witnesses_d.search_l {m : Nat} (cl : Rd_closed_d X)
    (read : Rnm_tagged_d m X G B) : Rnm_search_d X H G := by
  intro d φ η inside
  obtain_dep ⟨u,ux⟩ := hs.1.2.1
  let ξ : Env N₀ d := ⟨fun j => ⟨η.bound j,hx _ (inside j)⟩,fun _ => ⟨u,ux⟩⟩
  let tag : Formula 1 (d+4) := .conj (num0_m m (.bound 1)) (kpair0_m .newest (.bound 1) (.bound 2))
  let δ : Formula 1 (d+4) := tag.conj φ.code.erase.weaken.weaken
  have dt : tag.IsDelta0 := .conj (num0_delta_l ..) (kpair0_delta_l ..)
  have ct : tag.FreeClosed := ⟨num0_closed_l _ _ rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩
  have dd : δ.IsDelta0 := .conj dt ((φ.delta0.bind_l (fun i => .bound i.succ)).bind_l (fun i => .bound i.succ))
  have cd : δ.FreeClosed := ⟨ct,(Definitional.Formula.freeClosed_weaken _).mpr
    ((Definitional.Formula.freeClosed_weaken _).mpr φ.code.closed)⟩
  let ψ : Formula 1 (d+1) := .existsE (.existsE (.existsE (.conj (.mem .newest .newest) (pr_base_m δ))))
  have hψ : Pr_sigma1_d ψ := .existsE (.existsE (.existsE (.bounded (.conj (.predicate _) (.pure dd)))))
  have cψ : ψ.FreeClosed := ⟨⟨rfl,rfl⟩,pr_base_closed_l _ cd⟩
  have test (x : N₀.Domain) : Formula.satisfies (ξ.push x) ψ ↔
      ∃ w, M.mem w X ∧ M.mem w G ∧ φ.denote η x.val w := by
    have row (w t z : N₀.Domain) :
        Formula.satisfies ((((ξ.push x).push w).push t).push z) (.conj (.mem .newest .newest) (pr_base_m δ)) ↔
          M.mem z.val B ∧ (Num_d m t.val ∧ KPair_d M z.val t.val w.val) ∧ φ.denote η x.val w.val := by
      refine (Formula.satisfies_conj_iff ..).trans (and_congr
        ((Formula.satisfies_mem_iff ..).trans (spred_read_l I k hs z.val z.val).1) ?_)
      rw [pr_base_sat_l I k hs tr _ _ dd,Formula.satisfies_conj_iff]
      refine and_congr ?_ ?_
      · simp only [tag,Formula.satisfies_conj_iff,num0_sat_l Z.1,kpair0_sat_l Z.1]
        rfl
      · simp only [Definitional.Formula.weaken,Formula.satisfies_rename,schema_read]
        refine (Formula.closed_env_l _ φ.code.closed ?_).trans (BinarySchema.denote_iff φ.toBinarySchema η x.val w.val).symm
        exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    simp only [ψ,Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨w,t,z,h⟩
      have ⟨zb,tag,ok⟩ := (row w t z).mp h
      exact ⟨_,w.property,(read _ w.property _ z.property ⟨_,t.property,tag⟩).mp zb,ok⟩
    · rintro ⟨w,wx,wg,ok⟩
      obtain_dep ⟨z,zx,t,tx,num,code⟩ := cl.tag_l k m wx
      exact ⟨⟨w,wx⟩,⟨t,tx⟩,⟨z,zx⟩,(row ..).mpr
        ⟨(read w wx z zx ⟨t,tx,num,code⟩).mpr wg,⟨num,code⟩,ok⟩⟩
  rintro ⟨x,xx,h⟩
  obtain ⟨y,yh,yes⟩ := witness hψ cψ ξ inside ⟨⟨x,xx⟩,(test _).mpr h⟩
  exact ⟨y.val,yh,(test y).mp yes⟩

/-- 壳内的序对可以拆成两个仍在壳内的分量。 -/
theoremₛ Rnm_witnesses_d.pair_l (wh : M.mem w H) (tag : KPair_d M w x y) :
    M.mem x H ∧ M.mem y H := by
  obtain ⟨xx,yx⟩ := tag.mem_l M tr (hx _ wh)
  let η : Env N₀ 1 := ⟨fun _ => ⟨w,hx _ wh⟩,fun _ => ⟨w,hx _ wh⟩⟩
  have split {a b} (ax : M.mem a X) (bx : M.mem b X) (φ : Formula 1 3)
      (d : φ.IsDelta0) (cf : φ.FreeClosed)
      (read : ∀ u v : N₀.Domain, Formula.satisfies (pr_env_l I (hs := hs) ((η.push u).push v)) φ ↔
        KPair_d M w u.val v.val) (pair : KPair_d M w a b) : M.mem a H := by
    have row (u : N₀.Domain) : Formula.satisfies (η.push u) (.existsE (pr_base_m φ)) ↔
        ∃ v : N₀.Domain, KPair_d M w u.val v.val := by
      rw [Formula.satisfies_exists_iff]
      exact exists_congr fun v => (pr_base_sat_l I k hs tr _ _ d).trans (read u v)
    obtain ⟨u,uh,h⟩ := witness (.existsE (.bounded (.pure d))) (pr_base_closed_l _ cf) η
      (fun _ => wh) ⟨⟨a,ax⟩,(row _).mpr ⟨⟨b,bx⟩,pair⟩⟩
    obtain ⟨v,other⟩ := (row u).mp h
    exact (kpair_injective_l M other pair).1 ▸ uh
  have fst := split xx yx (kpair0_m (.bound 2) (.bound 1) .newest)
    (kpair0_delta_l ..) (kpair0_m_freeClosed _ _ _ rfl rfl rfl)
    (fun _ _ => kpair0_sat_l Z.1 _ (.bound 2) (.bound 1) .newest) tag
  let φ := kpair0_m (.bound 2 : Term 3) .newest (.bound 1)
  have read (v : N₀.Domain) : Formula.satisfies (η.push v) (.existsE (pr_base_m φ)) ↔
      ∃ u : N₀.Domain, KPair_d M w u.val v.val := by
    rw [Formula.satisfies_exists_iff]
    exact exists_congr fun _ => (pr_base_sat_l I k hs tr _ φ (kpair0_delta_l ..)).trans
      (kpair0_sat_l Z.1 _ (.bound 2) .newest (.bound 1))
  obtain ⟨v,vh,h⟩ := witness (φ := .existsE (pr_base_m φ)) (.existsE (.bounded (.pure (kpair0_delta_l ..))))
    (pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl rfl rfl)) η
    (fun _ => wh) ⟨⟨y,yx⟩,(read _).mpr ⟨⟨x,xx⟩,tag⟩⟩
  obtain ⟨u,other⟩ := (read v).mp h
  exact ⟨fst,(kpair_injective_l M other tag).2 ▸ vh⟩

omit hs tr hx witness in
theoremₛ Rnm_search_d.edge_l (l : M.Models KP) (seek : Rnm_search_d X H G) (ih : M.mem i H)
    (yx : M.mem y X) (wx : M.mem w X) (wg : M.mem w G) (pair : KPair_d M w i y) :
    ∃ z, M.mem z H ∧ Rd_entry_d i z G := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ kpair0_m .newest (.bound 2) (.bound 1)
    delta0 := deltaₛ kpair0_delta_l .. }
  let η : Env M 1 := ⟨fun _ => i,fun _ => X⟩
  have read z q : φ.denote η z q ↔ KPair_d M q i z := readₛ kpair0_sat_l l.1 ..
  obtain_dep ⟨z,zh,q,_,qg,h⟩ :=
    seek φ η (fun _ => ih) ⟨y,yx,w,wx,wg,(read ..).mpr pair⟩
  exact ⟨z,zh,q,(read ..).mp h,qg⟩

omit hs tr hx witness in
theoremₛ Rnm_search_d.triple_l (l : M.Models KP) (seek : Rnm_search_d X H G)
    (ih : M.mem i H) (jh : M.mem j H) (yx : M.mem y X)
    (wx : M.mem w X) (wg : M.mem w G) (tag : Rd_triple_d w i j y) :
    ∃ z, M.mem z H ∧ ∃ q, M.mem q G ∧ Rd_triple_d q i j z := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ rd_triple0_m .newest (.bound 2) (.bound 3) (.bound 1)
    delta0 := deltaₛ rd_triple0_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases i (fun _ => j),fun _ => X⟩
  have read z q : φ.denote η z q ↔ Rd_triple_d q i j z := readₛ rd_triple0_sat_l l.1 ..
  obtain_dep ⟨z,zh,q,_,qg,h⟩ :=
    seek φ η (Fin.cases ih (fun _ => jh)) ⟨y,yx,w,wx,wg,(read ..).mpr tag⟩
  exact ⟨z,zh,q,qg,(read ..).mp h⟩

end YesMetaZFC.SetTheory.InnerModel
