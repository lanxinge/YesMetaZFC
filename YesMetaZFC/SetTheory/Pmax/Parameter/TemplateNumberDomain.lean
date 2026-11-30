import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedShell
import YesMetaZFC.Model.SetTheory.Relations.NumericFormula
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

/-! # 有界实参数公式的固定数字载体 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 同一个地面载体保留旧遗传有限集的双射和每个自由槽的独立编号。 -/
structure Kq_num_domain_d (ω : M.Domain) (n : Nat) where
  V : M.Domain
  H : M.Domain
  B : M.Domain
  D : M.Domain
  tag : Fin n → M.Domain
  rank : V_d I ω V
  decode : M.IsSetBijectionFromTo I H B V
  numeric : M.MemberSubset D ω
  cover : ∀ x, M.mem x D ↔ M.mem x B ∨ ∃ i, tag i = x
  separate : ∀ i, ¬ M.mem (tag i) B
  distinct : Function.Injective tag

private theorem kq_fixed_digit_l {ω N t : M.Domain} (digits : Npair_d I ω N) (tw : M.mem t ω) :
    ∃ g, M.IsSetInjectionFromTo I g ω ω ∧ ∀ a b, Rd_entry_d a b g ↔ Np_d I N t a b := by
  let ρ : Env M 2 := ⟨fun i => [t,N].get i,fun _ => t⟩
  let φ : BinarySchema 2 := {code := closedₛ np_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat a b : φ.denote ρ a b ↔ Np_d I N t a b := readₛ np_sat_l I ..
  obtain ⟨g,fg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
    (fun a aw => by
      obtain ⟨b,_,h⟩ := np_total_l I digits tw aw
      exact ⟨b,(sat a b).mpr h⟩)
    (fun a _ b c h h' => np_unique_l I digits ((sat a b).mp h) ((sat a c).mp h'))
    (fun a b _ h => (np_type_l I digits ((sat a b).mp h)).2.2)
  have spec a b : Rd_entry_d a b g ↔ Np_d I N t a b :=
    (read a b).trans ((and_congr_right fun _ => sat a b).trans
      (and_iff_right_of_imp fun h => (np_type_l I digits h).2.1))
  exact ⟨g,⟨fg,fun a b c h h' => (np_injective_l I digits ((spec a c).mp h) ((spec b c).mp h')).2⟩,spec⟩

theorem kq_num_domain_l (CM : M.Models ZFC) {ω N : M.Domain}
    (hw : M.IsOmega ω) (digits : Npair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω N)
    (n : Nat) : Nonempty (Kq_num_domain_d (ZFC.models_zf_l CM) ω n) := by
  let z := ZFC.models_zf_l CM
  let k := ZF.modelsKP z
  let J := kp_pair_l k
  obtain ⟨o,zero,ow⟩ := hw.1.1
  obtain ⟨a,oa,aw⟩ := hw.1.2 o ow
  have ne : o ≠ a := fun h => zero o (h.symm ▸ oa.predecessor_mem)
  obtain ⟨V,rank⟩ := ZF.v_exists_l J z (hw.isOrdinal k)
  obtain ⟨j,ij⟩ := ZFC.v_omega_countable_l CM hw rank
  obtain ⟨f,ifn,readf⟩ := kq_fixed_digit_l z digits ow
  obtain ⟨g,fg,comp⟩ := ZF.fseq_compose_l J z ifn.1 ij.1
  have injective : M.IsSetInjective J g := by
    intro x y b hx hy
    obtain ⟨i,xi,ib⟩ := (comp.2 x b).mp hx
    obtain ⟨j,yj,jb⟩ := (comp.2 y b).mp hy
    exact ij.2 x y i xi ((ifn.2 i j b ib jb).symm ▸ yj)
  obtain ⟨B,range⟩ := ZF.exists_range_of_setFunction z J fg.1 fg.2.1
  have subB b (hb : M.mem b B) : M.mem b ω := by
    obtain ⟨x,xb⟩ := (range b).mp hb
    exact fg.output_mem_of_pairMember xb
  have bg : M.IsSetBijectionFromTo J g V B :=
    ⟨⟨⟨fg.1,fg.2.1,fun x hx => by
      obtain ⟨b,_,xb⟩ := fg.2.2 x hx
      exact ⟨b,(range b).mpr ⟨x,xb⟩,xb⟩⟩,injective⟩,fun b hb => by
      obtain ⟨x,xb⟩ := (range b).mp hb
      exact ⟨x,fg.input_mem_of_pairMember xb,xb⟩⟩
  obtain ⟨H,bH⟩ := ZF.exists_inverseBijection z J bg
  have make (i : Fin n) : ∃ w b, Num_d i.val w ∧ M.mem b ω ∧ Np_d J N a w b := by
    obtain ⟨w,nw⟩ := num_exists_l k i.val
    obtain ⟨b,bw,ab⟩ := np_total_l J digits aw (num_mem_l z.1 hw nw)
    exact ⟨w,b,nw,bw,ab⟩
  have codes (i : Fin n) : ∃ t : M.Domain × M.Domain,
      Num_d i.val t.1 ∧ M.mem t.2 ω ∧ Np_d J N a t.1 t.2 := by
    obtain ⟨w,b,h⟩ := make i
    exact ⟨(w,b),h⟩
  obtain ⟨t,tag⟩ := Classical.axiomOfChoice codes
  let p (i : Fin n) := (t i).1
  let q (i : Fin n) := (t i).2
  have sep i (h : M.mem (q i) B) : False := by
    obtain ⟨x,xq⟩ := (range (q i)).mp h
    obtain ⟨k,_,h⟩ := (comp.2 x (q i)).mp xq
    exact ne ((np_injective_l J digits ((readf k (q i)).mp h) (tag i).2.2).1)
  have inj : Function.Injective q := by
    intro i j e
    have qj : Np_d J N a (p j) (q j) := (tag j).2.2
    have same : p i = p j := (np_injective_l J digits (tag i).2.2 (e.symm ▸ qj)).2
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | lt
    · have h : M.mem (p i) (p j) := num_lt_l z.1 (tag i).1 (tag j).1 lt
      exact (KP.mem_irrefl_d k (p i) ((congrArg (M.mem (p i)) same).mpr h)).elim
    · exact eq
    · have h : M.mem (p j) (p i) := num_lt_l z.1 (tag j).1 (tag i).1 lt
      exact (KP.mem_irrefl_d k (p j) ((congrArg (M.mem (p j)) same).mp h)).elim
  obtain ⟨m,mn⟩ := num_exists_l k n
  obtain ⟨s,seq⟩ := wt_seq_exists_l J k q
  have fs := seq.function_l J k mn (fun i => (tag i).2.1)
  obtain ⟨T,rng⟩ := ZF.exists_range_of_setFunction z J fs.1 fs.2.1
  have read x : M.mem x T ↔ ∃ i, q i = x := by
    refine (rng x).trans ⟨fun ⟨b,bx⟩ => ?_,fun ⟨i,e⟩ => ?_⟩
    · obtain ⟨i,_,e⟩ := (seq.entries b x).mp bx
      exact ⟨i,e⟩
    · exact ⟨p i,(seq.entries (p i) x).mpr ⟨i,(tag i).1,e⟩⟩
  obtain ⟨D,union⟩ := KP.exists_unionOfTwo k B T
  have cover x := (union x).trans (or_congr_right (read x))
  exact ⟨⟨V,H,B,D,q,rank,bH,fun x h => ((cover x).mp h).elim (subB x)
    (fun ⟨i,e⟩ => e ▸ (tag i).2.1),cover,sep,inj⟩⟩

end YesMetaZFC.SetTheory.Pmax
