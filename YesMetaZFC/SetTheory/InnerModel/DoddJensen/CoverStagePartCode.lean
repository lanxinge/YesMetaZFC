import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageNoTrace

/-! # 在同一遗传片段上给每个传递元编码

κ 的子集记编号域，κ × κ 的子集记拉回的隶属。由 E 的有界分离在
同一遗传片段内取逆图，不先假设 E 的所有子集都属于 E。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
variable (ext : Extensional M) in
private set_predicate Dj_part_edge_d / dj_part_edge_m (D H f p) in M using ext :=
  ⟪∃ i ∈ D, ∃ i' ∈ D, kpair0_sat_l(p,i,i') ∧ ∃ x ∈ H, ∃ y ∈ H,
    rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(y,i',f) ∧ x ∈ y⟫

include hw inf hd bad g

namespace Dj_reduction_d

theoremₛ part_inverse_l {D₀ H f p} (de : M.mem D₀ E) (he : M.mem H E)
    (fe : M.mem f E) (fn : Fn0_d D₀ H p)
    (inv : ∀ a x, Rd_entry_d a x p ↔ Rd_entry_d x a f) : M.mem p E := by
  have cl := g.part_closed_l C hw inf hd bad
  obtain_dep ⟨W,we,prod⟩ := ja_prod_l k cl de he
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (rd_entry0_m .newest (.bound 1) (.bound 5)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ : Env M 3 := ⟨Fin.cases D₀ (Fin.cases H (fun _ => f)),fun _ => f⟩
  have read q : φ.denote ρ q ↔ ∃ i, M.mem i D₀ ∧ ∃ x, M.mem x H ∧ KPair_d M q i x ∧ Rd_entry_d x i f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨P₀,pe,sep⟩ := g.part_separation_l C hw inf hd bad we φ ρ
    (Fin.cases de (Fin.cases he (fun _ => fe)))
  have eq : P₀ = p := by
    apply Z.1.eq_of_same_members
    intro q
    constructor
    · intro h
      obtain_dep ⟨i,_,x,_,tag,xi⟩ := (read q).mp ((sep q).mp h).2
      obtain_dep ⟨z,tag',zp⟩ := (inv i x).mpr xi
      exact kpair_unique_l M Z.1 tag' tag ▸ zp
    · intro qp
      obtain_dep ⟨i,di,x,xh,tag⟩ := fn.1 q qp
      exact (sep q).mpr ⟨(prod q).mpr ⟨i,di,x,xh,tag⟩,
        (read q).mpr ⟨i,di,x,xh,tag,(inv i x).mp ⟨q,tag,qp⟩⟩⟩
  exact eq ▸ pe

theoremₛ part_code_l {H f} (he : M.mem H E) (tr : M.TransitiveSet H)
    (fe : M.mem f E) (inj : M.IsSetInjectionFromTo I f H κ) :
    ∃ S₀ R p, M.mem S₀ E ∧ M.MemberSubset S₀ κ ∧ M.mem R E ∧ M.MemberSubset R Q ∧
      M.mem p E ∧ Wc_iso_d S₀ R H p := by
  have cl := g.part_closed_l C hw inf hd bad
  obtain_dep ⟨S₀,se,ran⟩ := cl.exists_l k .range fe fe fe
  have fn := fn0_of_function_l k inj.1
  have fd := fn.retarget_l (C := S₀) (fun x y xy => (ran y).mpr ⟨x,xy⟩)
  have sub : M.MemberSubset S₀ κ := fun y ys =>
    ((ran y).mp ys).elim fun _ xy => (fn.bound_l xy).2
  obtain_dep ⟨p,fp,edge⟩ := fn0_inverse_l k fd inj.2 (fun y ys => (ran y).mp ys)
  obtain_dep ⟨Q₀,qe,sq⟩ := ja_prod_l k cl g.critical g.critical
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_part_edge_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  let ρ : Env M 3 := ⟨Fin.cases S₀ (Fin.cases H (fun _ => f)),fun _ => f⟩
  have read z : φ.denote ρ z ↔ Dj_part_edge_d S₀ H f z := readₛ dj_part_edge_sat_l Z.1 ..
  obtain_dep ⟨R,re,cut⟩ := g.part_separation_l C hw inf hd bad qe φ ρ
    (Fin.cases se (Fin.cases he (fun _ => fe)))
  have iso : Wc_iso_d S₀ R H p := by
    refine ⟨tr,fp,?_,?_,?_⟩
    · intro x xh
      obtain_dep ⟨i,ids,xi⟩ := fd.2.1 x xh
      exact ⟨i,ids,(edge i x).mpr xi⟩
    · intro i _ j' _ x _ ix jx
      exact inj.1.1.2 x i j' ((edge i x).mp ix) ((edge j' x).mp jx)
    · intro i iS n nS x xh y yh ix ny
      constructor
      · rintro ⟨z,tag,zr⟩
        obtain_dep ⟨a,_,b,_,tag',u,_,v,_,ua,vb,uv⟩ := (read z).mp ((cut z).mp zr).2
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
        exact inj.2 u x i ua ((edge i x).mp ix) ▸ inj.2 v y n vb ((edge n y).mp ny) ▸ uv
      · intro xy
        obtain_dep ⟨z,tag⟩ := I.total i n
        exact ⟨z,tag,(cut z).mpr ⟨(sq z).mpr ⟨i,sub i iS,n,sub n nS,tag⟩,
          (read z).mpr ⟨i,iS,n,nS,tag,x,xh,y,yh,(edge i x).mp ix,(edge n y).mp ny,xy⟩⟩⟩
  have pa := g.part_inverse_l C hw inf hd bad se he fe fp edge
  exact ⟨S₀,R,p,se,sub,re,fun z zr => (g.square z).mpr ((sq z).mp ((cut z).mp zr).1),pa,iso⟩

theoremₛ part_decode_l
    (next : D.IsHartogsNumber J t ⟨δ,dj_core_ordinal_l Z _ hd.1⟩)
    {H V} (he : M.mem H E) (tr : M.TransitiveSet H) (hv : Rd_entry_d H V j) :
    ∃ S₀ R s r p, M.mem S₀ E ∧ M.MemberSubset S₀ κ ∧ M.mem R E ∧ M.MemberSubset R Q ∧
      Rd_entry_d S₀ s j ∧ Rd_entry_d R r j ∧ Dj_core_d k ω p ∧ Wc_iso_d s r V p := by
  obtain_dep ⟨f,fe,inj⟩ := g.index_l Z hw hd.1 bad.ordinal ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) next he
  obtain_dep ⟨S₀,R,p,se,sk,re,rq,pa,iso⟩ := g.part_code_l C hw inf hd bad he tr fe inj
  have m := g.toLr_map_d
  obtain_dep ⟨s,ss⟩ := m.value_l (g.subLevel _ (g.subPart _ se))
  obtain_dep ⟨r,rr⟩ := m.value_l (g.subLevel _ (g.subPart _ re))
  obtain_dep ⟨q,pq⟩ := m.value_l (g.subLevel _ (g.subPart _ pa))
  exact ⟨S₀,R,s,r,q,se,sk,re,rq,ss,rr,g.target _ _ (g.subPart _ pa) pq,
    g.toDj_lift_d.iso_image_l Z hw ss rr hv pq iso⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
