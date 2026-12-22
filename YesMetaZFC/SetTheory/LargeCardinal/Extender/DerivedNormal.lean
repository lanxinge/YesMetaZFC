import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedCoherence

/-! # 低段导出测度的源内正规性

把回归函数的整张图收进低层，在像支撑上取回归值，再把它接到支撑末尾。
新支撑上统一检验这一图的末坐标，故所用的大集仍在同一低层。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}

private set_predicate Eg_regress_d / eg_regress_m (d f i A) in M :=
  ⟪∀ s ∈ A, ∀ x ∈ d, ∀ y ∈ d, rd_entry0_sat_l(s,x,f) → rd_entry0_sat_l(i,y,s) → x ∈ y⟫

private set_predicate Eg_last_d / eg_last_m (n d A f E B) in M :=
  ⟪∀ s ∈ E, s ∈ B ↔ En_graph_d(n,d,A,f,s)⟫

private theoremₛ eg_regress_delta_l {l} (d f i A : Term l) :
    (eg_regress_m d f i A).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.mem ..)))))

private theoremₛ eg_last_delta_l {l} (n d A f E B : Term l) :
    (eg_last_m n d A f E B).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (en_graph_delta_l ..))

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d P β V)
    (agree : Ra_agree_d d V X) (cx : Rd_closed_d X)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
include hw ob lv agree cx map dz seq fam

theoremₛ Es_family_d.normal_l : En_source_d ω d ζ X F := by
  have low := ja_generated_source_l Z hw ob lv agree.index
  have wv := low.closed.naturals_l Z hw agree.index
  intro n a U D f i α A nw ha au sp fx fn ia hit lt
  have fv := agree.low_function_l Z hw ob lv cx nw sp fx fn
  obtain_dep ⟨D₀,D',_,old,dd,new⟩ := low.spaces_l Z hw map dz nw
  have eq := Z.1.eq_of_same_members D₀ D fun x => (old x).trans (sp x).symm
  subst D₀
  obtain_dep ⟨f',_,ff⟩ := map.inject.1.2.2 f fv
  have func : Fn0_d D' ζ f' := by
    transferₛ from fn via map.delta using [dd,dz,ff,fn0_delta_l] reading fn0_sat_l
  obtain_dep ⟨δ,ds,ad⟩ := func.2.1 a ((new a).mpr ha)
  obtain_dep ⟨_,A',aa,high⟩ := (fam.filter_l Z sp ha au A).mp hit
  have iw := (hw.isOrdinal k).transitive n nw i (ha.bound_l ia).1
  have ii := map.natural_l Z hw low.transitive iw (wv i iw)
  have nn := map.natural_l Z hw low.transitive nw (wv n nw)
  have reg : Eg_regress_d d f i A := fun s h x _ y _ => lt s h x y
  have reg' : Eg_regress_d ζ f' i A' := by
    transferₛ from reg via map.delta using [dz,ff,ii,aa,eg_regress_delta_l] reading eg_regress_sat_l
  have da := reg' a high δ ds α (ha.bound_l ia).2 ad ia
  obtain_dep ⟨m,b,mw,hb,last⟩ := ZF.fseq_end_exists_l I Z hw nw (fn0_function_l k ha) ds
  have ab := last.subset_l I
  have final := (last.entries_l I Z.1 (fn0_function_l k ha).2.1 n δ).mpr (.inr ⟨rfl,rfl⟩)
  have succ : M.SuccessorOf m n := by
    obtain_dep ⟨u,v,t⟩ := last
    obtain rfl := t.source.2.2.2.eq Z.1 hb.2.1
    obtain rfl := t.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l k ha).2.1
    exact t.length_successor
  obtain_dep ⟨E,E',ev,pow,ee,image⟩ := low.spaces_l Z hw map dz mw
  obtain_dep ⟨R,br⟩ := (fam.2.1 b).mp ((seq b).mpr ⟨m,mw,hb⟩)
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ en_graph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ en_graph_delta_l .. }
  let η : Env M 4 := ⟨fun r => [n,d,A,f].get r,fun _ => V⟩
  have sat s : φ.denote η s ↔ En_graph_d n d A f s := readₛ en_graph_sat_l Z.1 ..
  have av := map.inject.1.input_mem_of_pairMember aa
  obtain_dep ⟨B,bv,read⟩ := ja_separation_l Z ob lv ev φ η
    (Fin.cases (wv _ nw) (Fin.cases agree.index (Fin.cases av (Fin.cases fv (fun t => t.elim0)))))
  have small : M.MemberSubset B E := fun t h => ((read t).mp h).1
  obtain_dep ⟨B',_,bb⟩ := map.inject.1.2.2 B bv
  have law : Eg_last_d n d A f E B := fun s se => (read s).trans ((and_iff_right se).trans (sat s))
  have lift : Eg_last_d n ζ A' f' E' B' := by
    transferₛ from law via map.delta using [nn,dz,aa,ff,ee,bb,eg_last_delta_l] reading eg_last_sat_l
  have seed := fn0_of_function_l k hb
  have yes := (lift b ((image b).mpr seed)).mpr ⟨a,high,ab,δ,ds,ad,final⟩
  exact ⟨m,b,R,δ,B,mw,succ,seed,ab,final,da,br,
    (fam.filter_l Z pow seed br B).mpr ⟨small,B',bb,yes⟩,fun t h => (sat t).mp ((read t).mp h).2⟩

omit seq fam in
/-- 全部支撑共用一张集合图，导出嵌入只在 V 上给定。 -/
theoremₛ eg_derived_family_l :
    ∃ S F, Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      Em_source_d ω d ζ X F ∧ Ec_source_d I ω d ζ X F ∧ En_source_d ω d ζ X F ∧
      Eg_trace_d ω d ζ V π F := by
  obtain_dep ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw ζ
  obtain_dep ⟨F,fam⟩ := es_family_exists_l I Z hw seq π d
  have low := ja_generated_source_l Z hw ob lv agree.index
  have powers := agree.powers_l Z hw ob lv cx
  exact ⟨S,F,seq,fam,(fam.measures_l Z map hw low dz seq).transfer_l powers,
    (fam.compatible_l Z hw ob lv map dz).transfer_l Z powers,
    fam.normal_l Z hw ob lv agree cx map dz seq,fam.trace_l Z seq V⟩

end YesMetaZFC.SetTheory.LargeCardinal
