import YesMetaZFC.Model.Forcing.Names.PairConstruction

/-! # 弱地模型的实际解释扩张中的分离与并集 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SmallGraph
universe u v
variable {M : Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (kp : M.Models KP) (sep : Sep_schema_d M)
variable (wf : _root_.WellFounded M.mem) (like : Setlike_d.{u,v} M) (empty : ∃ t, Name_d M B t)

local_alias "N" => name_domain_l M wf like B empty
local_alias "E" => ext_structure_l N U

private theorem weak_val_cover_l (x : (E).Domain) : ∃ t, Val_d M B U t x.val :=
  (ext_iff_l M wf like B empty U x.val).mp x.property

private theorem weak_val_object_l {t} {x : SG_set.{v}} (h : Val_d M B U t x) : Ext_l N U x :=
  (ext_iff_l M wf like B empty U x).mpr ⟨t,h⟩

private theorem weak_lift_env_l {n} (η : Env E n) :
    ∃ ρ : Env M n, ∀ t : Term n, Val_d M B U (t.eval ρ) (t.eval η).val := by
  obtain_dep ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => weak_val_cover_l wf like empty (η.bound i))
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice (fun i => weak_val_cover_l wf like empty (η.free i))
  exact ⟨⟨b,f⟩,fun t => match t with | .bound i => hb i | .free i => hf i⟩

include kp sep in
private theorem supported_rows_l {n} (φ : BinarySchema n) (ρ : Env M n)
    {S : M.Domain} (support : Supp_d M B S) :
    ∃ t, Name_d M B t ∧ ∀ s p, Entry_d M s p t ↔ M.mem s S ∧ M.mem p B ∧ φ.denote ρ s p := by
  obtain_dep ⟨t,ht,read⟩ := name_rows_l M kp sep φ ρ B S
  refine ⟨t,name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) support ?_,read⟩
  intro v hv
  obtain_dep ⟨s,p,hs,hp,c,_⟩ := (ht v).mp hv
  exact ⟨s,p,c,hs,hp⟩

variable (O : Cond_order_d M B R z) (g : Generic_d M B R z U)

include kp sep O g in
/-- 在原名称的一个闭支撑上分离全部权行，给出实际扩张的全分离模式。 -/
theorem val_separation_l : Sep_schema_d E := by
  intro n φ η A
  obtain ⟨ρ,hρ⟩ := weak_lift_env_l wf like empty η
  obtain_dep ⟨t,hA⟩ := weak_val_cover_l wf like empty A
  obtain_dep ⟨S,htS,hS⟩ := hA.elim fun _ h => h.1.1
  let δ := (((ρ.push t).push B).push R).push z
  let e : Fin (n + 1) → Term (n + 6) := Fin.cases (.bound 1) (fun i => .bound ⟨i.val + 6, by omega⟩)
  let ψ : BinarySchema (n + 4) := {
    code := closedₛ[by
      have he : ∀ i, (e i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
      simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,he,φ.code.closed]] .conj (source_m (.bound 3) (.bound 5) (.bound 1) (.bound 0))
      (force_at_m φ.code.erase e (.bound 4) (.bound 3) (.bound 2) (.bound 0)) }
  have sat s p : ψ.denote δ s p ↔ Source_d M R t s p ∧ Forces_d M B R z φ.code.erase (ρ.push s) p := by
    have he : (⟨fun i => (e i).eval ((δ.push s).push p), ((δ.push s).push p).free⟩ : Env M (n + 1)) = ρ.push s := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
    simp only [schema_eval,ψ,Formula.satisfies_conj_iff,source_sat_l M kp.1,force_at_sat_l,he]
    rfl
  obtain_dep ⟨q,hq,read⟩ := supported_rows_l kp sep ψ δ hS
  obtain_dep ⟨C,hC,_⟩ := val_exists_unique_l M wf like B U hq
  refine ⟨⟨C,weak_val_object_l wf like empty hC⟩,fun x => ?_⟩
  have truth {s} (hs : Val_d M B U s x.val) :=
    val_formula_eval_l O kp sep g wf like empty φ.code.erase φ.code.closed (ρ.push s) (η.push x)
      (fun t => match t with | .bound i => Fin.cases hs (fun j => hρ (.bound j)) i | .free i => hρ (.free i))
  constructor
  · intro hx
    obtain_dep ⟨s,p,sp,hp,hs⟩ := (val_mem_l M hC).mp hx
    obtain_dep ⟨⟨r,sr,pr⟩,forces⟩ := (sat s p).mp ((read s p).mp sp).2.2
    exact ⟨(val_mem_l M hA).mpr ⟨s,r,sr,g.upward p r hp (supp_entry_l M hS htS sr).2 pr,hs⟩,
      (UnarySchema.denote_iff φ η x).mpr ((truth hs).2.mp ⟨p,hp,forces⟩)⟩
  · rintro ⟨hx,hφ⟩
    obtain_dep ⟨s,p,sp,hp,hs⟩ := (val_mem_l M hA).mp hx
    obtain_dep ⟨q,hq,f⟩ := (truth hs).2.mpr ((UnarySchema.denote_iff φ η x).mp hφ)
    obtain_dep ⟨r,hr,rp,rq⟩ := g.directed p q hp hq
    have rQ := g.proper r hr
    exact (val_mem_l M hC).mpr ⟨s,r,(read s r).mpr ⟨(supp_entry_l M hS htS sp).1,rQ.1,
      (sat s r).mpr ⟨⟨p,sp,rp⟩,(truth hs).1.1 q r (g.proper q hq).1 ⟨rQ.1,rQ.2,rq⟩ f⟩⟩,hr,hs⟩

include kp g in
/-- 原配对名的所有权均可用，实际求值只含给定的两个值。 -/
theorem val_pair_l (a b : (E).Domain) : ∃ c : (E).Domain, Pair_d E c a b := by
  obtain_dep ⟨s,hs⟩ := weak_val_cover_l wf like empty a
  obtain_dep ⟨t,ht⟩ := weak_val_cover_l wf like empty b
  obtain_dep ⟨d,hd⟩ := npair_weak_l M kp B s t
  have dn := npair_name_weak_l M kp (hs.elim fun _ h => h.1.1) (ht.elim fun _ h => h.1.1) hd
  obtain_dep ⟨c,hc,_⟩ := val_exists_unique_l M wf like B U dn
  have rows := npair_entry_l M kp.1 (KP.exists_pair kp) hd
  refine ⟨⟨c,weak_val_object_l wf like empty hc⟩,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨v,p,vp,_,hv⟩ := (val_mem_l M hc).mp hx
    rcases ((rows v p).mp vp).2 with rfl | rfl
    · exact Or.inl (Subtype.ext (val_unique_l hv hs))
    · exact Or.inr (Subtype.ext (val_unique_l hv ht))
  · intro hx
    obtain_dep ⟨p,hp⟩ := g.inhabited
    rcases hx with rfl | rfl
    · exact (val_mem_l M hc).mpr ⟨s,p,(rows s p).mpr ⟨(g.proper p hp).1,.inl rfl⟩,hp,hs⟩
    · exact (val_mem_l M hc).mpr ⟨t,p,(rows t p).mpr ⟨(g.proper p hp).1,.inr rfl⟩,hp,ht⟩

include kp sep g in
/-- 同时加强两层权重，解释为扩张中给定集合的并。 -/
theorem val_union_l (a : (E).Domain) : ∃ w : (E).Domain, ∀ x : (E).Domain,
    (E).mem x w ↔ ∃ y : (E).Domain, (E).mem y a ∧ (E).mem x y := by
  obtain_dep ⟨t,ht⟩ := weak_val_cover_l wf like empty a
  obtain_dep ⟨S,htS,hS⟩ := ht.elim fun _ h => h.1.1
  let ρ : Env M 2 := (⟨fun _ => t,fun _ => t⟩ : Env M 1).push R
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (source_m (.bound 3) (.bound 4) .newest (.bound 1))
      (source_m (.bound 3) .newest (.bound 2) (.bound 1))) }
  have sat s p : φ.denote ρ s p ↔ ∃ d, Source_d M R t d p ∧ Source_d M R d s p := by
    simp only [schema_eval,φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,source_sat_l M kp.1]
    rfl
  obtain_dep ⟨q,hq,read⟩ := supported_rows_l kp sep φ ρ hS
  obtain_dep ⟨w,hw,_⟩ := val_exists_unique_l M wf like B U hq
  refine ⟨⟨w,weak_val_object_l wf like empty hw⟩,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨s,p,sp,hp,hs⟩ := (val_mem_l M hw).mp hx
    obtain_dep ⟨d,⟨b,db,pb⟩,c,sc,pc⟩ := (sat s p).mp ((read s p).mp sp).2.2
    obtain_dep ⟨dS,bB⟩ := supp_entry_l M hS htS db
    obtain_dep ⟨y,hy,_⟩ := val_exists_unique_l M wf like B U (show Name_d M B d from ⟨S,dS,hS⟩)
    exact ⟨⟨y,weak_val_object_l wf like empty hy⟩,(val_mem_l M ht).mpr ⟨d,b,db,g.upward p b hp bB pb,hy⟩,
      (val_mem_l M hy).mpr ⟨s,c,sc,g.upward p c hp (supp_entry_l M hS dS sc).2 pc,hs⟩⟩
  · rintro ⟨y,hy,hx⟩
    obtain_dep ⟨d,b,db,hb,hd⟩ := (val_mem_l M ht).mp hy
    obtain_dep ⟨s,c,sc,hc,hs⟩ := (val_mem_l M hd).mp hx
    obtain_dep ⟨p,hp,pb,pc⟩ := g.directed b c hb hc
    have sS := (supp_entry_l M hS (supp_entry_l M hS htS db).1 sc).1
    exact (val_mem_l M hw).mpr ⟨s,p,(read s p).mpr ⟨sS,(g.proper p hp).1,(sat s p).mpr
      ⟨d,⟨b,db,pb⟩,c,sc,pc⟩⟩,hp,hs⟩

end YesMetaZFC.Model.Forcing.Internal
