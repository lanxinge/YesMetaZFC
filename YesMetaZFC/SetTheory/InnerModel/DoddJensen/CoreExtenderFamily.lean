import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniform
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverCorePower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal

/-! # K 函数族的分离和逐点选取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ dj_core_stock_l (ck : Dj_core_d k ω κ) (ca : Dj_core_d k ω A) :
    ∃ G, Dj_stock_d κ A G (Dj_core_d k ω) ∧ Dj_core_d k ω G := by
  obtain_dep ⟨G,cg,sp⟩ := dj_function_space_l Z hw ck ca
  exact ⟨G,⟨⟨ck,fun _ cx => cx.sep_l Z hw,fun _ cy => ck.uniform_l C hw cy⟩,
    fun f => (sp f).trans and_comm⟩,cg⟩

omit hw C in
theoremₛ Dj_stock_d.pick_l (Z : M.Models ZF) {P : M.Domain → Prop}
    (s : Dj_stock_d κ A G P) (ca : P A) (a : M.Domain) (aa : M.mem a A) (pa : P a)
    {n} (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    {S} (cs : P S) (sk : M.MemberSubset S κ)
    {φ : Formula 1 (n+1)} (d : φ.IsDelta0) (c : φ.FreeClosed)
    (total : ∀ i, M.mem i S → ∃ v, M.mem v A ∧ ∃ w : Fin n → M.Domain,
      (∀ t, Rd_entry_d i (w t) (h t)) ∧ Formula.satisfies ((⟨w,fun _ => i⟩ : Env M n).push v) φ) :
    ∃ g, M.mem g G ∧ ∀ i, M.mem i S → Dj_point_d (Fin.cases g h) φ i := by
  let ρ : Env M (n+3) := ⟨Fin.cases S (Fin.cases a (Fin.cases A h)),fun _ => a⟩
  have bound i v t (iv : Rd_entry_d i v (h t)) := (((s.read _).mp (hg t)).1.bound_l iv).2
  obtain_dep ⟨ψ,read⟩ := dj_choice_schema_l (ZF.modelsKP Z) (S := S) (D := a) h bound φ d c
  obtain_dep ⟨g,cg,fn,pick⟩ := s.select ca ψ ρ
    (Fin.cases cs (Fin.cases pa (Fin.cases ca (fun t => ((s.read _).mp (hg t)).2)))) (by
      intro i ik
      by_cases hi : M.mem i S
      · obtain_dep ⟨v,va,w,hw',val⟩ := total i hi
        exact ⟨v,va,(read v i).mpr (.inl ⟨hi,w,hw',val⟩)⟩
      · exact ⟨a,aa,(read a i).mpr (.inr ⟨hi,rfl⟩)⟩)
  refine ⟨g,(s.read g).mpr ⟨fn,cg⟩,fun i hi => ?_⟩
  obtain_dep ⟨v,_,iv⟩ := fn.2.1 i (sk i hi)
  obtain_dep ⟨_,w,row,sat⟩ := ((read v i).mp (pick i v iv)).resolve_right (fun t => t.1 hi)
  exact ⟨Fin.cases v w,Fin.cases iv row,(Formula.closed_env_l _ c
    (funext (Fin.cases rfl (fun _ => rfl)))).mp sat⟩

variable (s : Dj_stock_d κ A G (Dj_core_d k ω)) (ca : Dj_core_d k ω A)
  (ta : M.TransitiveSet A) (ka : M.mem κ A)
include s ca ta ka
omit hw in
theoremₛ Dj_stock_d.choice_l (full : ∀ x, Dj_core_d k ω x → M.MemberSubset x κ → M.mem x X) :
    Dj_choice_d κ X G := by
  have trace {n} {φ : Formula 1 n} h hg (d : φ.IsDelta0) (c : φ.FreeClosed) :=
    s.trace_l Z ca (fun _ m => m) h hg d c
  constructor
  · intro n h hg φ d c
    obtain_dep ⟨S,cs,read⟩ := trace h hg d c
    exact ⟨S,full S cs (fun i hi => ((read i).mp hi).1),read⟩
  intro n h hg t ht φ d c
  obtain_dep ⟨S,cs,read⟩ := trace h hg (.existsMem t d) ((Formula.existsMem_freeClosed ..).mpr ⟨ht,c⟩)
  let ψ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
  have cl : ψ.FreeClosed := ⟨⟨rfl,(Definitional.Term.freeSupport_weaken _).trans ht⟩,c⟩
  obtain_dep ⟨g,gg,pick⟩ := s.pick_l Z ca κ ka s.index h hg cs
    (fun i hi => ((read i).mp hi).1) (φ := ψ) (.conj (.mem ..) d) cl (by
      intro i hi
      obtain_dep ⟨w,row,sat⟩ := ((read i).mp hi).2
      obtain_dep ⟨v,vt,yes⟩ := (Formula.satisfies_existsMem_iff ..).mp sat
      let ρ : Env M n := ⟨w,fun _ => i⟩
      have tv : M.mem (t.eval ρ) A := by
        cases t with
        | free => cases ht
        | bound u => exact (((s.read _).mp (hg u)).1.bound_l (row u)).2
      refine ⟨v,ta _ tv v vt,w,row,?_⟩
      simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
        Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
      exact ⟨vt,yes⟩)
  exact ⟨g,gg,fun i ik sat => pick i ((read i).mpr ⟨ik,sat⟩)⟩

omit hw in
theoremₛ Dj_stock_d.distinguish_l : Dj_distinguish_d G := by
  intro f g fg gg
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  have hg : ∀ r, M.mem (h r) G := Fin.cases fg (fun _ => gg)
  have fn r := ((s.read _).mp (hg r)).1
  let φ : Formula 1 3 := .imp (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
    (Formula.extensionalEq (.bound 1) (.bound 2))
  have read (i v : M.Domain) (w : Fin 2 → M.Domain) :
      Formula.satisfies ((⟨w,fun _ => i⟩ : Env M 2).push v) φ ↔
        ((M.mem v (w 0) ↔ M.mem v (w 1)) → w 0 = w 1) := by
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have cl : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  obtain_dep ⟨r,rg,sel⟩ := s.pick_l Z ca κ ka s.index h hg s.index (fun _ hi => hi)
    (φ := φ) (.imp (.iff (.mem ..) (.mem ..)) (.atom ..)) cl (by
      intro i ik
      obtain_dep ⟨w,hw'⟩ := dj_point_coords_l fn ik
      have val l := ((fn l).bound_l (hw' l)).2
      by_cases eq : w 0 = w 1
      · exact ⟨κ,ka,w,hw',(read i κ w).mpr (fun _ => eq)⟩
      apply Classical.byContradiction
      intro miss
      have same z (za : M.mem z A) : M.mem z (w 0) ↔ M.mem z (w 1) :=
        Classical.byContradiction fun bad => miss ⟨z,za,w,hw',(read i z w).mpr fun t => (bad t).elim⟩
      exact eq (Z.1.eq_of_same_members _ _ fun z =>
        ⟨fun a => (same z (ta _ (val 0) z a)).mp a,fun b => (same z (ta _ (val 1) z b)).mpr b⟩))
  refine ⟨r,rg,fun i x y z ix iy iz => ?_⟩
  let w : Fin 2 → M.Domain := Fin.cases x (fun _ => y)
  have p := sel i ((fn 0).bound_l ix).1
  have row : ∀ t, Rd_entry_d i (Fin.cases z w t) (Fin.cases r h t) :=
    Fin.cases iz (Fin.cases ix (fun _ => iy))
  have all : ∀ t, Fn0_d κ A (Fin.cases r h t) := Fin.cases ((s.read _).mp rg).1 fn
  have sat := (dj_point_env_l all ((fn 0).bound_l ix).1 _ row φ).mp p
  exact (read i z w).mp ((Formula.closed_env_l _ cl
    (funext (Fin.cases rfl (fun _ => rfl)))).mp sat)

end YesMetaZFC.SetTheory.InnerModel
