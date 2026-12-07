import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck
import YesMetaZFC.SetTheory.KP.Sigma1Graph

/-! # KP 内的约化幂类、投影与商关系 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Rp_class0_d / rp_class0_m (Q U G f B) in M using (Extensional M) :=
  ⟪B ⊆ G ∧ ∀ g ∈ G, g ∈ B ↔ Rp_eq_d(Q,U,f,g)⟫

/-- 类由有界分离给出，KP 收集实际投影及其值域。 -/
theorem rp_map_kp_l (K : M.Models KP) {D Q U G : M.Domain}
    (hG : ∀ f, M.mem f G → Fn0_d D Q f) : ∃ p C, Rp_map_d (kp_pair_l K) D Q U G p C := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ rp_class0_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (rp_eq_delta_l ..))) }
  let ψ := S1_binary.of_delta0 φ
  let ρ : Env M 3 := ⟨fun i => [G,U,Q].get i,fun _ => Q⟩
  have read f B : ψ.schema.denote ρ f B ↔ Rp_class_d Q U G f B := by
    apply (S1_binary.of_delta0_sat_l φ ρ f B).trans
    apply (BinarySchema.read_open _ _ ρ f B).trans
    exact (rp_class0_sat_l K.1 ..).trans
      ⟨fun h g => ⟨fun hg => ⟨h.1 g hg,(h.2 g (h.1 g hg)).mp hg⟩,fun ⟨hg,eq⟩ => (h.2 g hg).mpr eq⟩,
        fun h => ⟨fun g hg => ((h g).mp hg).1,fun g hg => (h g).trans (and_iff_right hg)⟩⟩
  have total f : ∃ B, Rp_class_d Q U G f B := by
    let χ : Delta0UnarySchema 3 := {
      code := closedₛ rp_eq_m (.bound 3) (.bound 2) (.bound 1) .newest
      delta0 := deltaₛ rp_eq_delta_l ..}
    let η : Env M 3 := ⟨fun i => [f,U,Q].get i,fun _ => Q⟩
    obtain_dep ⟨B,cut⟩ := KP.separation_exists_d K χ η G
    exact ⟨B,fun g => (cut g).trans (and_congr_right fun _ => readₛ rp_eq_sat_l K.1 ..)⟩
  obtain_dep ⟨p,graph⟩ := KP.s1_graph_l K ψ ρ G
    (fun f _ => (total f).imp fun B h => (read f B).mpr h)
    (fun f _ B C hb hc => K.1.eq_of_same_members B C (fun g => ((read f B).mp hb g).trans ((read f C).mp hc g).symm))
  obtain_dep ⟨C,range⟩ := rd_fun_exists_l K .range p p p
  have cls f B : Rd_entry_d f B p ↔ M.mem f G ∧ Rp_class_d Q U G f B := by
    constructor
    · rintro ⟨q,tag,qp⟩
      obtain_dep ⟨g,gG,A,h,tag'⟩ := (graph q).mp qp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨gG,(read _ _).mp h⟩
    · rintro ⟨fG,c⟩
      obtain_dep ⟨q,tag⟩ := (kp_pair_l K).total f B
      exact ⟨q,tag,(graph q).mpr ⟨f,fG,B,(read f B).mpr c,tag⟩⟩
  have fn : Fn0_d G C p := by
    refine ⟨?_,?_,fun f _ B _ A _ fb fa => K.1.eq_of_same_members B A (fun g =>
      (((cls f B).mp fb).2 g).trans (((cls f A).mp fa).2 g).symm)⟩
    · intro q qp
      obtain_dep ⟨f,fG,B,_,tag⟩ := (graph q).mp qp
      exact ⟨f,fG,B,(range B).mpr ⟨f,q,tag,qp⟩,tag⟩
    · intro f fG
      obtain_dep ⟨B,b⟩ := total f
      have fb := (cls f B).mpr ⟨fG,b⟩
      exact ⟨B,(range B).mpr ⟨f,fb⟩,fb⟩
  exact_pack ⟨p,C,hG,fn0_function_l K fn,range,cls⟩

private set_predicate Rp_edge0_d / rp_edge0_m (Q U R G p C t) in M using (Extensional M) :=
  ⟪∃ B ∈ C, ∃ E ∈ C, kpair0_sat_l(t,B,E) ∧ ∃ f ∈ G, ∃ g ∈ G,
    rd_entry0_sat_l(f,B,p) ∧ rd_entry0_sat_l(g,E,p) ∧ Rp_rel0_d(Q,U,R,f,g)⟫

/-- 同一规范类投影上的商关系由有界分离构造。 -/
theorem rp_model_kp_l (K : M.Models KP) {D Q U G R : M.Domain} (base : FilterZF.Base_d (ℳ := M) D U)
    (fs : ∀ f, M.mem f G → Fn0_d D Q f) (ne : ∃ f, M.mem f G) :
    ∃ c p C T, Rp_model_d (kp_pair_l K) D Q U R c G p C T := by
  let I := kp_pair_l K
  obtain_dep ⟨p,C,hp⟩ := rp_map_kp_l K (U := U) fs
  obtain_dep ⟨f,fG⟩ := ne
  obtain_dep ⟨B,bC,_⟩ := hp.projection.2.2 f fG
  obtain_dep ⟨A,prod⟩ := KP.kprod_exists_l K C C
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ rp_edge0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rp_rel0_delta_l ..))))))) }
  let ρ : Env M 6 := ⟨fun i => [Q,U,R,G,p,C].get i,fun _ => Q⟩
  obtain_dep ⟨T,cut⟩ := KP.separation_exists_d K φ ρ A
  have sat t : M.mem t T ↔ Rp_edge0_d Q U R G p C t :=
    (cut t).trans ((and_congr_right fun _ => readₛ rp_edge0_sat_l K.1 ..).trans
      ⟨And.right,fun h => by
        obtain_dep ⟨X,xC,Y,yC,tag,read⟩ := h
        exact ⟨(prod t).mpr ⟨X,xC,Y,yC,tag⟩,X,xC,Y,yC,tag,read⟩⟩)
  obtain_dep ⟨c,tag⟩ := I.total C T
  have mdl : Smdl0_d c C T := ⟨tag,⟨B,bC,trivial⟩,fun t tt => by
    obtain_dep ⟨X,xC,Y,yC,pair,_⟩ := (sat t).mp tt
    exact ⟨X,xC,Y,yC,pair⟩⟩
  refine_pack ⟨c,p,C,T,hp,(smdl0_iff_l K).mp mdl,fun f g X Y fx gy => ⟨?_,?_⟩⟩
  · rintro ⟨t,xy,tt⟩
    obtain_dep ⟨X',_,Y',_,tag,f',fG,g',gG,fx',gy',hit⟩ := (sat t).mp tt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy tag
    exact rp_rel_transport_l I base (fs f' fG) (fs g' gG)
      ((rp_kernel_l I K.1 base hp fx' fx).mp rfl) ((rp_kernel_l I K.1 base hp gy' gy).mp rfl) hit
  · intro hit
    obtain_dep ⟨t,xy⟩ := I.total X Y
    exact ⟨t,xy,(sat t).mpr ⟨X,hp.projection.output_mem_of_pairMember fx,
      Y,hp.projection.output_mem_of_pairMember gy,xy,f,hp.projection.input_mem_of_pairMember fx,
      g,hp.projection.input_mem_of_pairMember gy,fx,gy,hit⟩⟩

end YesMetaZFC.SetTheory.Internal
