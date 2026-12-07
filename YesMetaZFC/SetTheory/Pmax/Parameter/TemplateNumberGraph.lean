import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedShell
import YesMetaZFC.Model.SetTheory.Relations.NumericFormula
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

section _merged_0_TemplateNumberDomain
/-! # 有界实参数公式的固定数字载体 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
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
  obtain_dep ⟨g,fg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
    (fun a aw => by
      obtain_dep ⟨b,_,h⟩ := np_total_l I digits tw aw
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
  obtain_dep ⟨o,zero,ow⟩ := hw.1.1
  obtain_dep ⟨a,oa,aw⟩ := hw.1.2 o ow
  have ne : o ≠ a := fun h => zero o (h.symm ▸ oa.predecessor_mem)
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l J z (hw.isOrdinal k)
  obtain_dep ⟨j,ij⟩ := ZFC.v_omega_countable_l CM hw rank
  obtain_dep ⟨f,ifn,readf⟩ := kq_fixed_digit_l z digits ow
  obtain_dep ⟨g,fg,comp⟩ := ZF.fseq_compose_l J z ifn.1 ij.1
  have injective : M.IsSetInjective J g := by
    intro x y b hx hy
    obtain_dep ⟨i,xi,ib⟩ := (comp.2 x b).mp hx
    obtain_dep ⟨j,yj,jb⟩ := (comp.2 y b).mp hy
    exact ij.2 x y i xi ((ifn.2 i j b ib jb).symm ▸ yj)
  obtain_dep ⟨B,range⟩ := ZF.exists_range_of_setFunction z J fg.1 fg.2.1
  have subB b (hb : M.mem b B) : M.mem b ω := by
    obtain_dep ⟨x,xb⟩ := (range b).mp hb
    exact fg.output_mem_of_pairMember xb
  have bg : M.IsSetBijectionFromTo J g V B :=
    ⟨⟨⟨fg.1,fg.2.1,fun x hx => by
      obtain_dep ⟨b,_,xb⟩ := fg.2.2 x hx
      exact ⟨b,(range b).mpr ⟨x,xb⟩,xb⟩⟩,injective⟩,fun b hb => by
      obtain_dep ⟨x,xb⟩ := (range b).mp hb
      exact ⟨x,fg.input_mem_of_pairMember xb,xb⟩⟩
  obtain_dep ⟨H,bH⟩ := ZF.exists_inverseBijection z J bg
  have make (i : Fin n) : ∃ w b, Num_d i.val w ∧ M.mem b ω ∧ Np_d J N a w b := by
    obtain_dep ⟨w,nw⟩ := num_exists_l k i.val
    obtain_dep ⟨b,bw,ab⟩ := np_total_l J digits aw (num_mem_l z.1 hw nw)
    exact ⟨w,b,nw,bw,ab⟩
  have codes (i : Fin n) : ∃ t : M.Domain × M.Domain,
      Num_d i.val t.1 ∧ M.mem t.2 ω ∧ Np_d J N a t.1 t.2 := by
    obtain_dep ⟨w,b,h⟩ := make i
    exact ⟨(w,b),h⟩
  obtain_dep ⟨t,tag⟩ := Classical.axiomOfChoice codes
  let p (i : Fin n) := (t i).1
  let q (i : Fin n) := (t i).2
  have sep i (h : M.mem (q i) B) : False := by
    obtain_dep ⟨x,xq⟩ := (range (q i)).mp h
    obtain_dep ⟨k,_,h⟩ := (comp.2 x (q i)).mp xq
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
  obtain_dep ⟨m,mn⟩ := num_exists_l k n
  obtain_dep ⟨s,seq⟩ := wt_seq_exists_l J k q
  have fs := seq.function_l J k mn (fun i => (tag i).2.1)
  obtain_dep ⟨T,rng⟩ := ZF.exists_range_of_setFunction z J fs.1 fs.2.1
  have read x : M.mem x T ↔ ∃ i, q i = x := by
    refine (rng x).trans ⟨fun ⟨b,bx⟩ => ?_,fun ⟨i,e⟩ => ?_⟩
    · obtain_dep ⟨i,_,e⟩ := (seq.entries b x).mp bx
      exact ⟨i,e⟩
    · exact ⟨p i,(seq.entries (p i) x).mpr ⟨i,(tag i).1,e⟩⟩
  obtain_dep ⟨D,union⟩ := KP.exists_unionOfTwo k B T
  have cover x := (union x).trans (or_congr_right (read x))
  exact ⟨⟨V,H,B,D,q,rank,bH,fun x h => ((cover x).mp h).elim (subB x)
    (fun ⟨i,e⟩ => e ▸ (tag i).2.1),cover,sep,inj⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TemplateNumberDomain

section _merged_1_TemplateNumberGraph
/-! # 实数列在固定数字载体上的实际成员图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Kq_old_link_d / kq_old_link_m (V H a b) in M :=
  ⟪∃ x ∈ V, ∃ y ∈ V, rd_entry0_sat_l(a,x,H) ∧ rd_entry0_sat_l(b,y,H) ∧ x ∈ y⟫

set_predicate Kq_slot_link_d / kq_slot_link_m (V H r a) in M :=
  ⟪∃ x ∈ V, rd_entry0_sat_l(a,x,H) ∧ x ∈ r⟫

set_predicate Kq_address_d / kq_address_m (V H a k b) in M :=
  ⟪∃ x ∈ V, rd_entry0_sat_l(a,x,H) ∧ kpair0_sat_l(x,k,b)⟫

theorem kq_old_link_delta_l {d} (V H a b : Term d) : (kq_old_link_m V H a b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

theorem kq_address_delta_l {d} (V H a k b : Term d) : (kq_address_m V H a k b).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))

/-- 新参数图中每个旧编号到自由槽的边只需要读取源实数的一个字母。 -/
theorem kq_slot_link_read_l {ω V H a f r x : M.Domain}
    (fr : Fn0_d ω ω r) (fx : Fn0_d ω ω x) (slot : Fseq_recode_d I f x r) :
    Kq_slot_link_d V H r a ↔ ∃ k b d, M.mem k ω ∧ M.mem b ω ∧ M.mem d ω ∧
      Kq_address_d V H a k b ∧ Rd_entry_d k d x ∧ Rd_entry_d d b f := by
  constructor
  · rintro ⟨p,pV,ap,pr⟩
    obtain_dep ⟨k,b,kb⟩ := (fn0_function_l K fr).1.1 p pr
    obtain_dep ⟨d,kd,db⟩ := (slot.2 k b).mp ⟨p,kb,pr⟩
    exact_pack ⟨k,b,d,(fr.bound_l ⟨p,kb,pr⟩).1,(fr.bound_l ⟨p,kb,pr⟩).2,(fx.bound_l kd).2,
      ⟨p,pV,ap,kb⟩,kd,db⟩
  · rintro ⟨k,b,d,_,_,_,⟨p,pV,ap,kb⟩,kd,db⟩
    obtain_dep ⟨q,tag,qr⟩ := (slot.2 k b).mpr ⟨d,kd,db⟩
    exact ⟨p,pV,ap,kpair_unique_l M Z.1 tag kb ▸ qr⟩

/-- 旧编号之间读取原固定边，参数槽的入边读取该槽实数图。
    整张新边图由有限次实际分离得到。 -/
theorem kq_number_graph_l {V H D : M.Domain} {n : Nat} (t r : Fin n → M.Domain) :
    ∃ R, M.IsSetRelationOn I R D ∧ ∀ a b, Rd_entry_d a b R ↔
      M.mem a D ∧ M.mem b D ∧ (Kq_old_link_d V H a b ∨ ∃ i, b = t i ∧ Kq_slot_link_d V H (r i) a) := by
  induction n with
  | zero =>
    let ρ : Env M 2 := ⟨fun i => [V,H].get i,fun _ => V⟩
    let φ : BinarySchema 2 := {code := closedₛ kq_old_link_m (.bound 2) (.bound 3) (.bound 1) .newest}
    obtain_dep ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ D
    have sat a b : φ.denote ρ a b ↔ Kq_old_link_d V H a b := readₛ kq_old_link_sat_l Z.1 ..
    exact ⟨R,rel,fun a b => (read a b).trans (and_congr_right fun _ => and_congr_right fun _ =>
      (sat a b).trans ⟨Or.inl,fun h => h.elim id (fun ⟨i,_⟩ => Fin.elim0 i)⟩)⟩
  | succ n ih =>
    obtain_dep ⟨S,_,old⟩ := ih (fun i => t i.succ) (fun i => r i.succ)
    let ρ : Env M 5 := ⟨fun i => [S,V,H,r 0,t 0].get i,fun _ => V⟩
    let φ : BinarySchema 5 := {code := closedₛ (.disj (rd_entry0_m (.bound 1) .newest (.bound 2))
      (.conj (Formula.extensionalEq .newest (.bound 6))
        (kq_slot_link_m (.bound 3) (.bound 4) (.bound 5) (.bound 1))))}
    have sat a b : φ.denote ρ a b ↔ Rd_entry_d a b S ∨ b = t 0 ∧ Kq_slot_link_d V H (r 0) a := by
      apply (BinarySchema.read_open _ _ ρ a b).trans
      exact (Formula.satisfies_disj_iff ..).trans (or_congr (rd_entry0_sat_l Z.1 ..)
        ((Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
          (kq_slot_link_sat_l Z.1 ..))))
    obtain_dep ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ D
    refine ⟨R,rel,fun a b => (read a b).trans (and_congr_right fun aD => and_congr_right fun bD =>
      (sat a b).trans ?_)⟩
    constructor
    · rintro (h | h)
      · exact ((old a b).mp h).2.2.imp id (fun ⟨i,hi⟩ => ⟨i.succ,hi⟩)
      · exact .inr ⟨0,h⟩
    · rintro (h | ⟨i,hi⟩)
      · exact .inl ((old a b).mpr ⟨aD,bD,.inl h⟩)
      · exact Fin.cases (motive := fun i => b = t i ∧ Kq_slot_link_d V H (r i) a → _)
          Or.inr (fun i h => .inl ((old a b).mpr ⟨aD,bD,.inr ⟨i,h⟩⟩)) i hi

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateNumberGraph
