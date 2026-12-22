import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFamily

/-! # 长测度族对任意内部有限重排的协调性

位置表允许投影、重复和重排。先在低层形成逆像集，再把有界判定
送到目标。两个支撑上的大集判断由投影值唯一性识别。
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

private set_predicate Eg_project_d / eg_project_m (m n d q A s) in M :=
  ⟪∃ t ∈ A, Cp0_d(m,n,d,q,s,t)⟫

private theoremₛ eg_project_delta_l {l} (m n d q A s : Term l) :
    (eg_project_m m n d q A s).IsDelta0 := .existsMem _ (cp0_delta_l ..)

private set_predicate Eg_preimage_d / eg_preimage_m (m n d q A E B) in M :=
  ⟪∀ s ∈ E, s ∈ B ↔ Eg_project_d(m,n,d,q,A,s)⟫

private theoremₛ eg_preimage_delta_l {l} (m n d q A E B : Term l) :
    (eg_preimage_m m n d q A E B).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (eg_project_delta_l ..))

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d P β V)
    (agree : Ra_agree_d d V X) (cx : Rd_closed_d X)
include Z hw ob lv agree cx

theoremₛ _root_.YesMetaZFC.SetTheory.InnerModel.Ra_agree_d.powers_l : Ea_agree_d ω d V X := by
  intro n D A nw sp ad
  obtain_dep ⟨E,ev,s⟩ := (ja_generated_source_l Z hw ob lv agree.index).space n nw
  have dv := Z.1.eq_of_same_members E D (fun t => (s t).trans (sp t).symm) ▸ ev
  exact ⟨agree.sub A,fun h => agree.subset_l k (ja_value_closed_l K ob lv).1 cx dv h ad⟩

theoremₛ _root_.YesMetaZFC.SetTheory.InnerModel.Ra_agree_d.low_function_l (nw : M.mem n ω) (sp : Ep_space_d d n D)
    (fx : M.mem f X) (fn : Fn0_d D d f) : M.mem f V := by
  have cv := (ja_value_closed_l K ob lv).1
  obtain_dep ⟨E,ev,s⟩ := (ja_generated_source_l Z hw ob lv agree.index).space n nw
  have dv := Z.1.eq_of_same_members E D (fun t => (s t).trans (sp t).symm) ▸ ev
  obtain_dep ⟨Q,qv,prod⟩ := ja_prod_l k cv dv agree.index
  exact agree.subset_l k cv cx qv fx (fun p h => (prod p).mpr (fn.1 p h))

variable (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (fam : Es_family_d I π d ζ S F)
include map dz fam

omit agree cx in
theoremₛ Es_family_d.compatible_l : Ec_source_d I ω d ζ V F := by
  intro m n q a b U R A mw nw av fn ha hb ar bu ok
  have dv := map.inject.1.input_mem_of_pairMember dz
  have low := ja_generated_source_l Z hw ob lv dv
  have wx := low.closed.naturals_l Z hw dv
  have mm := map.natural_l Z hw low.transitive mw (wx m mw)
  have nn := map.natural_l Z hw low.transitive nw (wx n nw)
  have qv := rd_finite_seq_mem_l Z hw low.closed dv mw
    (fn0_function_l k (fn.mono_target_l (low.transitive n (wx n nw))))
  have qq := map.positions_l Z hw low.transitive wx mw nw qv fn
  obtain_dep ⟨D,_,_,sp,_,_⟩ := low.spaces_l Z hw map dz mw
  obtain_dep ⟨E,E',ev,sq,ee,sq'⟩ := low.spaces_l Z hw map dz nw
  obtain_dep ⟨A',_,aa⟩ := map.inject.1.2.2 A av
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ eg_project_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ eg_project_delta_l .. }
  let η : Env M 5 := ⟨fun i => [m,n,d,q,A].get i,fun _ => V⟩
  have sat s : φ.denote η s ↔ Eg_project_d m n d q A s := readₛ eg_project_sat_l Z.1 ..
  obtain_dep ⟨B,bv,sep⟩ := ja_separation_l Z ob lv ev φ η
    (Fin.cases (wx _ mw) (Fin.cases (wx _ nw) (Fin.cases dv (Fin.cases qv (Fin.cases av (fun i => i.elim0))))))
  obtain_dep ⟨B',_,bb⟩ := map.inject.1.2.2 B bv
  have law : Eg_preimage_d m n d q A E B := fun s se =>
    (sep s).trans ((and_iff_right se).trans (sat s))
  have lift : Eg_preimage_d m n ζ q A' E' B' := by
    transferₛ from law via map.delta using [mm,nn,dz,qq,aa,ee,bb,eg_preimage_delta_l] reading eg_preimage_sat_l
  have ad : M.MemberSubset A D := fun t h => (sp t).mpr (ok t h)
  have be : M.MemberSubset B E := fun s h => ((sep s).mp h).1
  refine ⟨B,fun s => (sep s).trans (and_congr (sq s) (sat s)),?_⟩
  rw [ed_filter_member_l I map.inject.1.1 (fam.filter_l Z sq ha ar) be bb,
    ed_filter_member_l I map.inject.1.1 (fam.filter_l Z sp hb.1 bu) ad aa]
  exact (lift a ((sq' a).mpr ha)).trans
    ⟨fun ⟨t,h,g⟩ => cp0_unique_l Z.1 fn ha g hb ▸ h,fun h => ⟨b,h,hb⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
