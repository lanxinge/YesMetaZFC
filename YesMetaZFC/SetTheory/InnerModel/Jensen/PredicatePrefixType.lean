import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalImage

/-! # 满射的初段序型

对 f : d → γ 及 t < d，将 f[t] 按序编号。每个秩可在 t 中取一个原像，
所以当 d 是层内基数时，这个序型严格小于 d。证书只检查序关系和两侧的覆盖。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
variable {d δ f' g' h' β' i' : M.Domain}

set_predicate Ra_prefix_type_d / ra_prefix_type_m (γ f t δ r) in M :=
  ⟪(∀ i ∈ t, ∀ x ∈ γ, rd_entry0_sat_l(i,x,f) → ∃ a ∈ δ, rd_entry0_sat_l(x,a,r)) ∧
    (∀ a ∈ δ, ∃ i ∈ t, ∃ x ∈ γ, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(x,a,r)) ∧
    ∀ x ∈ γ, ∀ y ∈ γ, ∀ a ∈ δ, ∀ b ∈ δ,
      rd_entry0_sat_l(x,a,r) → rd_entry0_sat_l(y,b,r) → (x ∈ y ↔ a ∈ b)⟫

theoremₛ ra_prefix_type_delta_l {n} (γ f t δ r : Term n) : (ra_prefix_type_m γ f t δ r).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (.mem ..)))))))))

set_predicate Ra_types_d / ra_types_m (d γ f g P) in M :=
  ⟪∀ t ∈ d, ∃ δ ∈ d, rd_entry0_sat_l(t,δ,g) ∧ ∃ r ∈ P, Ra_prefix_type_d(γ,f,t,δ,r)⟫

theoremₛ ra_types_delta_l {n} (d γ f g P : Term n) : (ra_types_m d γ f g P).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (ra_prefix_type_delta_l ..))))

private set_predicate Ra_rank_pick_d / ra_rank_pick_m (D f r i b) in M :=
  ⟪∃ x ∈ D, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(x,b,r)⟫

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (card : Ra_card_d d X)
    (og : M.IsOrdinal γ) (gx : M.mem γ X) (fx : M.mem f X) (fn : M.IsSetFunctionFromTo I f d γ)
include Z oa lx card og gx fx fn

theoremₛ ja_prefix_type_l (coll : ∀ B, M.mem B X → Ra_collect_d X B) (td : M.mem t d) :
    ∃ r, M.mem r X ∧ ∃ δ, M.mem δ d ∧ Ra_prefix_type_d γ f t δ r := by
  have tr := ja_value_trans_l K lx
  have tx := tr d card.1 t td
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let e : Env M 2 := ⟨Fin.cases t (fun _ => f),fun _ => X⟩
  have read y : φ.denote e y ↔ ∃ i, M.mem i t ∧ Rd_entry_d i y f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dx,cap⟩ := ja_separation_l Z oa lx gx φ e (Fin.cases tx (fun _ => fx))
  have im x : M.mem x D ↔ ∃ i, M.mem i t ∧ Rd_entry_d i x f :=
    (cap x).trans ((and_congr_right fun _ => read x).trans
      ⟨And.right,fun h => ⟨h.elim fun _ v => fn.output_mem_of_pairMember v.2,h⟩⟩)
  obtain_dep ⟨δ,r,δx,rx,rank⟩ := ja_subset_rank_l Z oa lx (coll D dx) dx og (fun x h => ((cap x).mp h).1)
  have bij := rank.2.1
  have onto b (bd : M.mem b δ) :
      ∃ i, M.mem i t ∧ ∃ x, M.mem x D ∧ Rd_entry_d i x f ∧ Rd_entry_d x b r := by
    obtain_dep ⟨x,xd,xb⟩ := bij.2 b bd
    obtain_dep ⟨i,it,ix⟩ := (im x).mp xd
    exact ⟨i,it,x,xd,ix,xb⟩
  have short : M.mem δ d := by
    let ψ : Delta0BinarySchema 3 := {
      code := closedₛ ra_rank_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
      delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
    let σ : Env M 3 := ⟨fun i => [D,f,r].get i,fun _ => X⟩
    have sat i b : ψ.toBinarySchema.denote σ i b ↔ Ra_rank_pick_d D f r i b := readₛ ra_rank_pick_sat_l Z.1 ..
    obtain_dep ⟨g,hx,h,choice⟩ := ja_uniform_l Z oa lx δx tx ψ σ
      (Fin.cases dx (Fin.cases fx (Fin.cases rx (fun i => i.elim0))))
      (fun b bd => (onto b bd).imp fun i hi => ⟨hi.1,(sat i b).mpr hi.2⟩)
    have inj : M.IsSetInjectionFromTo I g δ t := by
      refine ⟨fn0_function_l k h,?_⟩
      intro b c i bi ci
      obtain_dep ⟨x,_,ix,xb⟩ := (sat i b).mp (choice b i bi)
      obtain_dep ⟨y,_,iy,yc⟩ := (sat i c).mp (choice c i ci)
      obtain rfl := fn.1.2 i x y ix iy
      exact bij.1.1.1.2 x b c xb yc
    have no (le : M.MemberSubset d δ) : False := by
      obtain_dep ⟨u,ux,h⟩ := ja_restrict_injection_l Z oa lx hx card.1 tx inj le
      exact card.2.2 t td ⟨u,ux,(co_inj0_iff_l k).mpr h⟩
    rcases KP.ordinal_trichotomy_l k rank.1 card.2.1 with eq | lt | gt
    · exact (no (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (no (rank.1.transitive d gt)).elim
  refine ⟨r,rx,δ,short,fun i it x _ ix => bij.1.1.2.2 x ((im x).mpr ⟨i,it,ix⟩),?_,?_⟩
  · intro b bd
    obtain_dep ⟨i,it,x,xd,ix,xb⟩ := onto b bd
    exact ⟨i,it,x,((cap x).mp xd).1,ix,xb⟩
  · intro x _ y _ b _ c _ xb yc
    refine ⟨fun xy => (rank.2.2 y c yc b).mpr ⟨x,bij.1.1.input_mem_of_pairMember xb,xy,xb⟩,?_⟩
    intro bc
    obtain_dep ⟨z,_,zy,zb⟩ := (rank.2.2 y c yc b).mp bc
    exact bij.1.2 z x b zb xb ▸ zy

/-- 把 t ↦ otp(f[t]) 与所有计算证书同时放进原层。 -/
theoremₛ ja_prefix_types_l (ne : Nonempty {x // M.mem x X}) (kp : (rt_model_l X ne).Models KP) :
    ∃ g P, M.mem g X ∧ M.mem P X ∧ Fn0_d d d g ∧ Ra_types_d d γ f g P := by
  have collect := rt_collect_l (ja_value_trans_l K lx) ne kp
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (ra_prefix_type_m (.bound 4) (.bound 5) (.bound 2) .newest (.bound 1))
    delta0 := deltaₛ .existsMem _ (ra_prefix_type_delta_l ..) }
  let e : Env M 3 := ⟨fun j => [d,γ,f].get j,fun _ => X⟩
  have sat t r : φ.denote e t r ↔ ∃ δ, M.mem δ d ∧ Ra_prefix_type_d γ f t δ r := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,ra_prefix_type_sat_l Z.1]
    rfl
  obtain_dep ⟨P,px,all'⟩ := collect d card.1 (fun _ h => h) φ e
    (Fin.cases card.1 (Fin.cases gx (Fin.cases fx (fun i => i.elim0))))
    (fun t td => (ja_prefix_type_l Z oa lx card og gx fx fn (fun D _ => collect D) td).imp
      fun r h => ⟨h.1,(sat t r).mpr h.2⟩)
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (ra_prefix_type_m (.bound 4) (.bound 5) (.bound 1) (.bound 2) .newest)
    delta0 := deltaₛ .existsMem _ (ra_prefix_type_delta_l ..) }
  let σ : Env M 3 := ⟨fun j => [P,γ,f].get j,fun _ => X⟩
  have read δ t : ψ.toBinarySchema.denote σ δ t ↔ ∃ r, M.mem r P ∧ Ra_prefix_type_d γ f t δ r := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,ra_prefix_type_sat_l Z.1]
    rfl
  obtain_dep ⟨g,hx,hg,pick⟩ := ja_uniform_l Z oa lx card.1 card.1 ψ σ
    (Fin.cases px (Fin.cases gx (Fin.cases fx (fun i => i.elim0)))) (by
      intro t td
      obtain_dep ⟨r,rp,pr⟩ := all' t td
      obtain_dep ⟨δ,dd,rank⟩ := (sat t r).mp pr
      exact ⟨δ,dd,(read δ t).mpr ⟨r,rp,rank⟩⟩)
  exact ⟨g,P,hx,px,hg,fun t td => (hg.2.1 t td).imp
    fun δ h => ⟨h.1,h.2,(read δ t).mp (pick t δ h.2)⟩⟩

end YesMetaZFC.SetTheory.InnerModel
