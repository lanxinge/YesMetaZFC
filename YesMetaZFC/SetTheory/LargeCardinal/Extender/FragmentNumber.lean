import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFragment
import YesMetaZFC.Model.SetTheory.Source.PresentationIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OrdinalPresentation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorSupport

/-! # 由较晚测度表压小旧行号

先截取实际出现的测度，再对低函数名字取统一编号。
若两行相容，只需持有其中一行，且只需较小支撑上的答案。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d d' γ g x a δ A V n z h F F' q p : M.Domain}
variable {α β η χ μ B L T U W N Y' ρ L' : M.Domain}

section
private set_predicate Eg_read_hit_d / eg_read_hit_m (ω χ F U a x) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, Co_inj0_d(n,χ,a) ∧ ∃ z ∈ U, rd_entry0_sat_l(a,z,F) ∧ x ∈ z⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 只用两次并取出实际出现的支撑和测度的共同上界。
整个支撑空间无需属于源。 -/
theoremₛ eg_owned_piece_l (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (code : Smem_d I c N S)
    (th : Sc_theory_d I ω N S) (wn : M.mem ω N) (cn : M.mem χ N)
    (fn : M.mem F N) (vn : M.mem V N) :
    ∃ R, M.mem R N ∧ Eg_piece_d ω χ F V R := by
  haveₛ⟨U,un,bound⟩ := (th.algebra_l I k tn code).envelope_l fn
  let φ : BinarySchema 4 := {
    code := closedₛ set! (x a ω χ F U) ⟪⌜eg_read_hit_m⌝ₚ(ω,χ,F,U,a,x)⟫ }
  let ρ := envₛ[ω,χ,F,U]
  have sat a x : φ.denote ρ a x ↔ Eg_read_hit_d ω χ F U a x := readₛ eg_read_hit_sat_l Z.1 ..
  haveₛ⟨R,rn,shape,read⟩ := sc_relation_source_l Z hw tn code th φ (by
    simp only [schema_read,φ,eg_read_hit_m]
    exact .existsMem _ (.conj (co_inj0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))) ρ (by rowₛ) un vn
  refine ⟨R,rn,fun p => ⟨?_,?_⟩⟩
  · intro pr
    haveₛ⟨a,x,tag⟩ := shape p pr
    obtain ⟨_,xv,h⟩ := (read a x).mp ⟨p,tag,pr⟩
    haveₛ⟨n,nw,inj,z,_,az,xz⟩ := (sat _ _).mp h
    exact ⟨n,nw,a,inj,x,xv,tag,z,az,xz⟩
  · rintro ⟨n,nw,a,inj,x,xv,tag,z,az,xz⟩
    obtain ⟨au,zu⟩ := bound _ _ az
    haveₛ⟨q,key,qr⟩ := (read a x).mpr ⟨au,xv,(sat _ _).mpr ⟨n,nw,inj,z,zu,az,xz⟩⟩
    exact I.unique key tag ▸ qr

/-- 两行只需在给定测试池、给定支撑上相容。 -/
theoremₛ Eg_piece_d.replace_l (piece : Eg_piece_d ω χ F V R)
    (same : ∀ n, M.mem n ω → ∀ a, Co_inj0_d n χ a → ∀ x, M.mem x V →
      (Eg_hit_d F a x ↔ Eg_hit_d F' a x)) : Eg_piece_d ω χ F' V R := by
  intro p
  refine (piece p).trans ⟨?_,?_⟩
  · rintro ⟨n,nw,a,inj,x,xv,tag,hit⟩
    exact ⟨n,nw,a,inj,x,xv,tag,(same _ nw _ inj _ xv).mp hit⟩
  · rintro ⟨n,nw,a,inj,x,xv,tag,hit⟩
    exact ⟨n,nw,a,inj,x,xv,tag,(same _ nw _ inj _ xv).mpr hit⟩

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)
    (agree : Ra_agree_d d V X) (edge : Eg_edge_d k ω X Y j d L F)
    (lim : M.IsLimitOrdinal α) (lu : InnerModel.Ja_value_d B α U) (ht : Ra_height_d ρ U)
    (vu : M.mem V U) (cp : M.mem χ ρ)
    (tn : M.TransitiveSet N) (code : Smem_d I c N S) (th : Sc_theory_d I ω N S)
    (coll : Sc_collapse_d I N S) (un : M.MemberSubset U N) (pn : M.mem ρ N)
    (pl : M.MemberSubset ρ L)
include hw ob lv agree edge lim lu ht vu cp tn code th coll un pn pl

/-- ρ 高的旧段包含低函数层 V 和支撑界 χ。若完整低表也在较大的 N 中，
则在 N 中能将 ρ 单射入一个严格更小的序数。无需假设 ρ 处的整行已在 N 中。 -/
theoremₛ Eg_edge_d.fragment_number_l (bound : Eg_bound_d ω X j d L χ)
    (rn : M.mem R N) (piece : Eg_piece_d ω χ F V R) :
    ∃ μ, M.mem μ ρ ∧ Ra_number_d μ N ρ := by
  haveₛ⟨d',crit,ld⟩ := edge.critical
  have op := (ht.nonempty_limit_l Z lim.1 lu vu).1
  have cu := ((ht _).mp cp).1
  have cl := (ja_value_closed_l K₀ lim.1 lu).1
  haveₛ⟨z,zu,pair⟩ := cl.exists_l k .pair vu cu vu
  haveₛ⟨γ,ga,T,lt,zt⟩ := (ja_limit_l K₀ lim lu z).mp zu
  have tt := ja_value_trans_l K₀ lt
  have vt := tt _ zt _ ((pair V).mpr (.inl rfl))
  have ct := tt _ zt _ ((pair χ).mpr (.inr rfl))
  have dt := tt _ vt _ agree.index
  have wt := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z edge.map)) tt dt
  have tu := ja_value_mem_l K₀ ga lt lu
  haveₛ⟨W,μ,p,_,tw,tw',mp,pu,num⟩ := ja_earlier_number_l Z hw lim lu ht tu
  have idx := (Sc_index_d.of_injection_l k (op.mem mp) num).mono_l (tw T tw')
  have sub : M.MemberSubset χ L := edge.length.transitive _ (pl _ cp)
  have cd : M.MemberSubset χ d' := fun _ h => ld _ (sub _ h)
  obtain ⟨_,small⟩ := edge.ordinal_image_l Z hw ob lv agree crit cd bound tn code th
    (un _ tu) wt vt tt (ja_value_closed_l K₀ (lim.1.mem ga) lt).1 ct (op.mem cp) sub piece rn
    coll (tn _ pn _ mp) (un _ pu) idx
  haveₛ⟨g,gn,inj⟩ := small ρ pn (fun _ h => ld _ (pl _ h))
  exact ⟨μ,mp,g,gn,(co_inj0_iff_l k).mpr inj⟩

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {j' : M.Domain}
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)
    (agree : Ra_agree_d d V X)
    (lim : M.IsLimitOrdinal α) (lu : InnerModel.Ja_value_d B α U) (ht : Ra_height_d ρ U)
    (vu : M.mem V U) (cp : M.mem χ ρ)
    (tn : M.TransitiveSet N) (code : Smem_d I c N S) (th : Sc_theory_d I ω N S)
    (coll : Sc_collapse_d I N S) (un : M.MemberSubset U N) (pn : M.mem ρ N)
    (pl : M.MemberSubset ρ L)
include hw ob lv agree lim lu ht vu cp tn code th coll un pn pl

/-- 两行共享低函数层。在本模型中只给出第二张测度表。
若较短支撑来自第一行，按测试相容性改读第一行。
否则第二行已经能用较短支撑生成所需的全部序数。 -/
theoremₛ Eg_compatible_d.number_l (left : Eg_edge_d k ω X Y j d L F) (right : Eg_edge_d k ω X Y' j' d L' F')
    (supp : Eg_support_d ω X j d L χ) (supp' : Eg_support_d ω X j' d L' δ)
    (both : Eg_compatible_d ω X χ δ F F')
    (pl' : M.MemberSubset ρ L') (fn : M.mem F' N) :
    ∃ μ, M.mem μ ρ ∧ Ra_number_d μ N ρ := by
  haveₛ⟨η,which,sub,_,test⟩ := both
  have op := (ht.nonempty_limit_l Z lim.1 lu vu).1
  have oe : M.IsOrdinal η := which.elim (fun eq => eq.symm ▸ supp.ordinal)
    (fun eq => eq.symm ▸ supp'.ordinal)
  have ep := KP.ordinal_mem_transitive_of_subset_l k oe supp.ordinal sub op.transitive cp
  have vn := un _ vu
  haveₛ⟨_,crit,_⟩ := left.critical
  have wn := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z left.map)) tn (tn _ vn _ agree.index)
  haveₛ⟨R,rn,piece⟩ := eg_owned_piece_l Z hw tn code th wn (tn _ pn _ ep) fn vn
  rcases which with rfl | rfl
  · have old : Eg_piece_d ω η F V R := piece.replace_l
      fun n nw a inj x xv => (test n nw a inj x (agree.sub _ xv)).symm
    exact left.fragment_number_l Z hw ob lv agree lim lu ht vu ep tn code th coll un pn pl
      (fun x xl gen => (supp.read x).mpr ⟨x,xl,gen,.inr rfl⟩) rn old
  · exact right.fragment_number_l Z hw ob lv agree lim lu ht vu ep tn code th coll un pn pl'
      (fun x xl gen => (supp'.read x).mpr ⟨x,xl,gen,.inr rfl⟩) rn piece

end

end YesMetaZFC.SetTheory.LargeCardinal
