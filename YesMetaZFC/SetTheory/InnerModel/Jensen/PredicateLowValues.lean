import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalHereditary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 把一张高函数图的全部低值收回旧层

只要求定义域属于 V，不限制其他输出。保留值在 V 中的边。
新图的每条边属于 V，投影到第一坐标在本层内是单射，故整图属于 V。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
set_predicate Rdg_low_d / rdg_low_m (D V f R) in M :=
  ⟪R ⊆ f ∧ ∀ p ∈ f, p ∈ R ↔ ∃ i ∈ D, ∃ y ∈ V, kpair0_sat_l(p,i,y)⟫

theoremₛ rdg_low_delta_l {l} (D V f R : Term l) : (rdg_low_m D V f R).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))

theoremₛ Rdg_low_d.entry_l (cut : Rdg_low_d D V f R) (fn : Fn0_d D X f) :
    Rd_entry_d i y R ↔ Rd_entry_d i y f ∧ M.mem y V := by
  constructor
  · rintro ⟨p,tag,pr⟩
    have pf := cut.1 p pr
    obtain_dep ⟨_,_,_,yv,key⟩ := (cut.2 p pf).mp pr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ⟨⟨p,tag,pf⟩,yv⟩
  · rintro ⟨⟨p,tag,pf⟩,yv⟩
    exact ⟨p,tag,(cut.2 p pf).mpr ⟨i,(fn.bound_l ⟨p,tag,pf⟩).1,y,yv,tag⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include Z hw ld lb lv ht db num cut

theoremₛ Ra_power_cut_d.low_values_l (dv : M.mem D V) (fx : M.mem f X) (fn : Fn0_d D X f) :
    ∃ R, M.mem R V ∧ Rdg_low_d D V f R := by
  rcases KP.ordinal_trichotomy_l k lb.1 cut.ordinal with eq | lt | gt
  · obtain rfl := ja_value_unique_l K (eq ▸ lv) cut.level
    exact ⟨f,fx,fun _ h => h,fun _ pf => iff_of_true pf (fn.1 _ pf)⟩
  · have vx := ja_value_mem_l K lt lv cut.level
    have tx := ja_value_trans_l K cut.level
    have tv := ja_value_trans_l K lv
    have cv := (ja_value_closed_l K lb.1 lv).1
    have dx := tx _ vx _ dv
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
        (kpair0_m (.bound 2) (.bound 1) .newest))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
    let ρ : Env M 2 := ⟨Fin.cases D (fun _ => V),fun _ => X⟩
    have sat p : φ.denote ρ p ↔ ∃ i, M.mem i D ∧ ∃ y, M.mem y V ∧ KPair_d M p i y := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
      rfl
    obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z cut.ordinal cut.level fx φ ρ (Fin.cases dx (fun _ => vx))
    have cap : Rdg_low_d D V f R :=
      ⟨fun p h => ((read p).mp h).1,fun p pf => (read p).trans ((and_iff_right pf).trans (sat p))⟩
    have row p (pr : M.mem p R) := (cap.2 p (cap.1 _ pr)).mp pr
    have old : M.MemberSubset R V := by
      intro p pr
      obtain_dep ⟨i,id',y,yv,tag⟩ := row p pr
      have iv := tv D dv i id'
      exact cv .opair i y i iv yv iv p (rd_opair_value_l Z.1 tag)
    let ψ : Delta0BinarySchema 1 := {
      code := closedₛ Formula.existsMem (.bound 2) (kpair0_m (.bound 1) (.bound 2) .newest)
      delta0 := deltaₛ .existsMem _ (kpair0_delta_l ..) }
    let η : Env M 1 := ⟨fun _ => V,fun _ => X⟩
    have fst p i : ψ.denote η i p ↔ ∃ y, M.mem y V ∧ KPair_d M p i y := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
      rfl
    obtain_dep ⟨g,gx,fg,proj⟩ := ja_uniform_l Z cut.ordinal cut.level rx dx ψ η (fun _ => vx)
      (fun p pr => (row p pr).imp fun i h => ⟨h.1,(fst p i).mpr h.2⟩)
    have inj : M.IsSetInjectionFromTo I g R D := by
      refine ⟨fn0_function_l k fg,?_⟩
      intro p q i pi qi
      obtain_dep ⟨y,_,py⟩ := (fst p i).mp (proj p i pi)
      obtain_dep ⟨z,_,qz⟩ := (fst q i).mp (proj q i qi)
      have iy : Rd_entry_d i y f := ⟨p,py,cap.1 _ (fg.bound_l pi).1⟩
      have iz : Rd_entry_d i z f := ⟨q,qz,cap.1 _ (fg.bound_l qi).1⟩
      obtain rfl := (fn0_function_l k fn).1.2 _ _ _ iy iz
      exact I.unique py qz
    obtain_dep ⟨T,h,_,tr,dt,hv,num'⟩ := ja_container_l Z hw lb lv ht db num dv
    have ix := tx V vx d ((ht d).mp db).1
    obtain_dep ⟨v,vx',vi⟩ := ja_restrict_injection_l Z cut.ordinal cut.level (tx _ vx _ hv) dx ix num' (tr D dt)
    obtain_dep ⟨w,wx,wi⟩ := ja_comp_inj_l Z cut.ordinal cut.level rx dx ix gx vx' inj vi
    exact ⟨R,cut.small_l Z hw ld lb lv ht db num rx old wx wi,cap⟩
  · exact (KP.mem_irrefl_d k β (cut.above _ gt)).elim

omit hw ld lb lv ht db num cut in
theoremₛ Rdg_low_d.image_l (map : Ra_delta_map_d k X Y j)
    (ends : (V = X ∧ W = Y) ∨ Rd_entry_d V W j) (dd : Rd_entry_d D D' j)
    (fg : Rd_entry_d f g j) (rr : Rd_entry_d R R' j)
    (fn : Fn0_d D X f) (gn : Fn0_d D' Y g) (cap : Rdg_low_d D V f R) :
    Rdg_low_d D' W g R' := by
  rcases ends with ⟨rfl,rfl⟩ | vw
  · have eq := Z.1.eq_of_same_members R f fun p =>
      ⟨cap.1 p,fun pf => (cap.2 p pf).mpr (fn.1 _ pf)⟩
    subst R
    obtain rfl := map.inject.1.1.2 _ _ _ rr fg
    exact ⟨fun _ h => h,fun _ pf => iff_of_true pf (gn.1 _ pf)⟩
  · transferₛ from cap via map.delta using [dd,vw,fg,rr,rdg_low_delta_l] reading rdg_low_sat_l

end YesMetaZFC.SetTheory.InnerModel
