import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockHigherReflection

/-! # 从完整存在块反射一级与低表真值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f i x a b A n z h D q p v w η : M.Domain}
variable {E B T W N ξ ρ τ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 零界的每张表都是空集，不能成为首个缺表见证。 -/
theoremₛ Rth_level_d.nonempty_l (hw : M.IsOmega ω) (ht : Ra_height_d θ X)
    (lim : M.IsLimitOrdinal θ) (lev : Rth_level_d k ω c X θ n D ρ) :
    ∃ i, M.mem i ρ := by
  rcases lev.unfold_l.2.1.1 with eq | ⟨rt,missing⟩
  · exact eq.symm ▸ lim.2.1
  apply Classical.byContradiction
  intro empty
  apply missing
  intro p px
  haveₛ⟨T,tab⟩ := lev.table_l Z hw ρ p
  have same := Z.1.eq_of_same_members T ρ fun z =>
    iff_of_false (fun h => by
      haveₛ⟨_,x,_,_,_,_,_,xr,_⟩ := tab.leaf_l h
      exact empty ⟨x,xr⟩) (fun h => empty ⟨z,h⟩)
  have tx := (show M.mem T X from same.symm ▸ ((ht _).mp rt).1)
  exact ⟨T,tx,(lev.entry_l Z hw lim.1).mpr ⟨rt,px,tx,tab⟩⟩

/-- 让矩阵忽略前三槽。只需存在一份合法输入，即可从单表存在块读一级真值。 -/
theoremₛ Rth_level_d.ignore_l (hw : M.IsOmega ω) (ht : Ra_height_d θ X)
    (lim : M.IsLimitOrdinal θ) (lev : Rth_level_d k ω c X θ n D ρ)
    (sx : Spred_d I c X A R) {l : Nat} {φ : Formula 1 l} (hc : φ.FreeClosed)
    (η : Env (smdl_structure_l I (R := R) sx.1.2.1) l) :
    Rg_block_d sx D ρ (φ.rename fun i => i.succ.succ.succ) (fun i => (η.bound i).val) ↔
      Formula.satisfies η φ := by
  let f : Fin l → Fin (l+3) := fun i => i.succ.succ.succ
  have cl := (Definitional.Formula.freeClosed_rename f φ).mpr hc
  let N := smdl_structure_l I (R := R) sx.1.2.1
  have read (i p T : N.Domain) :
      Rs_sat_d sx (φ.rename f)
        (Fin.cases i.val (Fin.cases p.val (Fin.cases T.val (fun j => (η.bound j).val)))) ↔
        Formula.satisfies η φ := by
    let ξ := ((η.push T).push p).push i
    have eq : (fun j => (ξ.bound j).val) =
        Fin.cases i.val (Fin.cases p.val (Fin.cases T.val (fun j => (η.bound j).val))) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    rw [← eq,rs_sat_iff_l sx cl,Formula.satisfies_rename]
    exact Formula.closed_env_l φ hc (funext fun _ => rfl)
  constructor
  · rintro ⟨T,tx,p,px,i,ix,yes,_,_⟩
    exact (read ⟨i,ix⟩ ⟨p,px⟩ ⟨T,tx⟩).mp yes
  intro yes
  haveₛ⟨i,ir⟩ := lev.nonempty_l Z hw ht lim
  have ix := lev.bound_subset_l ht lim.1 _ ir
  haveₛ⟨T,tx,hit⟩ := lev.unfold_l.2.1.2 i ir i ix
  exact ⟨T,tx,i,ix,i,ix,(read ⟨i,ix⟩ ⟨i,ix⟩ ⟨T,tx⟩).mpr yes,ir,hit⟩

/-- 使三个实参分别等于对应的见证槽，整表存在块便精确判定低界真表。 -/
theoremₛ rgi_true_formula_l :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {c X A R D ρ a p T}, ∀ sx : Spred_d I c X A R, M.TransitiveSet X →
        M.mem a X → M.mem p X → M.mem T X →
        (Rg_block_d sx D ρ φ (fun i => [a,p,T].get i) ↔ M.mem a ρ ∧ Rth_at_d D a p T) := by
  let tag : Formula 1 6 := set! (b q W a p T) ⟪b = a ∧ q = p ∧ W = T⟫
  have dt : tag.IsDelta0 := .conj (.atom ..) (.conj (.atom ..) (.atom ..))
  have ct : tag.FreeClosed := by closedₛ
  have cl := pr_base_closed_l _ ct
  refine ⟨pr_base_m tag,.bounded (.pure dt),cl,?_⟩
  intro c X A R D ρ a p T sx tx ax px mx
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let v : Fin 3 → M.Domain := fun i => [a,p,T].get i
  have test (b q W : N.Domain) :
      Rs_sat_d sx (pr_base_m tag) (Fin.cases b.val (Fin.cases q.val (Fin.cases W.val v))) ↔
        b.val = a ∧ q.val = p ∧ W.val = T := by
    let η : Env N 6 := envₛ[b,q,W,⟨a,ax⟩,⟨p,px⟩,⟨T,mx⟩]
    have eq : (fun i => (η.bound i).val) = Fin.cases b.val (Fin.cases q.val (Fin.cases W.val v)) := by
      rowₛ
    rw [← eq,rs_sat_iff_l sx cl,pr_base_sat_l I k sx tx η _ dt]
    simp only [tag,Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  constructor
  · rintro ⟨W,wx,q,qx,b,bx,ok,br,hit⟩
    have same : b = a ∧ q = p ∧ W = T := (test ⟨b,bx⟩ ⟨q,qx⟩ ⟨W,wx⟩).mp ok
    obtain ⟨rfl,rfl,rfl⟩ := same
    exact ⟨br,hit⟩
  rintro ⟨ar,hit⟩
  exact ⟨T,mx,p,px,a,ax,(test ⟨a,ax⟩ ⟨p,px⟩ ⟨T,mx⟩).mpr ⟨rfl,rfl,rfl⟩,ar,hit⟩

theoremₛ Rg_map_d.lift_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (fn : M.IsSetFunctionFromTo I j X Y)
    (blocks : Rg_map_d sx sy D ρ E τ j) : Rth_lift_d j D ρ E τ := by
  haveₛ⟨φ,pr,cl,read⟩ := rgi_true_formula_l Z
  intro a b p q T W ab pq tw hit
  have left := read (D := D) (ρ := ρ) sx tx (fn.input_mem_of_pairMember ab)
    (fn.input_mem_of_pairMember pq) (fn.input_mem_of_pairMember tw)
  have right := read (D := E) (ρ := τ) sy ty (fn.output_mem_of_pairMember ab)
    (fn.output_mem_of_pairMember pq) (fn.output_mem_of_pairMember tw)
  exact right.mp ((blocks pr cl (v := fun i => [a,p,T].get i) (w := fun i => [b,q,W].get i)
    (by rowₛ)).mp (left.mpr hit))

end YesMetaZFC.SetTheory.InnerModel
