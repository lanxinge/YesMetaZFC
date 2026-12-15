import YesMetaZFC.Model.Forcing.Names.PairConstruction
import YesMetaZFC.Tactic.Witness.Let

/-! # 弱地模型的实际解释扩张中的分离与并集 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SmallGraph
universe u v
variable {M : Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (kp : M.Models KP) (sep : Sep_schema_d M)
variable (wf : _root_.WellFounded M.mem) (like : Setlike_d.{u,v} M) (empty : ∃ t, Name_d M B t)

local_alias "N" => name_domain_l M wf like B empty
local_alias "E" => ext_structure_l N U

private theoremₛ weak_val_cover_l (x : (E).Domain) : ∃ t, Val_d M B U t x.val := by
  balance [Iff.mp, ext_iff_l, x.val, x.property]

private theoremₛ weak_val_object_l {t} {x} (h : Val_d M B U t x) : Ext_l N U x :=
  (ext_iff_l M wf like B empty U x).mpr ⟨t, h⟩

private theoremₛ weak_elem_l {t} (ht : Name_d M B t) : ∃ x : (E).Domain, Val_d M B U t x.val := by
  obtain_dep ⟨x, hx, _⟩ := val_exists_unique_l M wf like B U ht
  exact ⟨⟨x, weak_val_object_l wf like empty hx⟩, hx⟩

private theoremₛ weak_lift_env_l {n} (η : Env E n) :
    ∃ ρ : Env M n, ∀ t : Term n, Val_d M B U (t.eval ρ) (t.eval η).val := by
  obtain_dep ⟨b, hb⟩ := Classical.axiomOfChoice (fun i => weak_val_cover_l wf like empty (η.bound i))
  obtain_dep ⟨f, hf⟩ := Classical.axiomOfChoice (fun i => weak_val_cover_l wf like empty (η.free i))
  exact ⟨⟨b, f⟩, fun t => match t with | .bound i => hb i | .free i => hf i⟩

section
variable {n : Nat} (φ : UnarySchema n)

private set_predicate Weak_sep_row_d / weak_sep_row_m (e:assign[n] B R z t s p) in M :=
  ⟪source_sat_l(R, t, s, p) ∧ force_at_sat_l[φ.code.erase] (consₛ(s, e), B, R, z, p)⟫

end

variable (O : Cond_order_d M B R z) (g : Generic_d M B R z U)

include kp sep O g in
/-- 在原名称的一个闭支撑上分离全部权行，给出实际扩张的全分离模式。 -/
theoremₛ val_separation_l : Sep_schema_d E := by
  intro n φ η A
  obtain_dep ⟨ρ, hρ⟩ := weak_lift_env_l wf like empty η
  obtain_dep ⟨t, hA⟩ := weak_val_cover_l wf like empty A
  obtain_dep ⟨S, htS, hS⟩ := hA.elim fun _ h => h.1.1
  let δ := (((ρ.push t).push B).push R).push z
  let ψ : BinarySchema (n + 4) := {
    code := closedₛ weak_sep_row_m φ (fun i => .bound ⟨i.val + 6, by omega⟩)
      (.bound 4) (.bound 3) (.bound 2) (.bound 5) (.bound 1) .newest }
  have sat s p : ψ.denote δ s p ↔ Source_d M R t s p ∧ Forces_d M B R z φ.code.erase (ρ.push s) p := by
    have read : ψ.denote δ s p ↔ Source_d M R t s p ∧ Forces_d M B R z φ.code.erase
        ⟨fun i => Surface.sp_cons s (fun j => ρ.bound j) i, ((δ.push s).push p).free⟩ p :=
      readₛ weak_sep_row_sat_l (hExt := kp.1) φ ..
    have he : (⟨fun i => Surface.sp_cons s (fun j => ρ.bound j) i, ((δ.push s).push p).free⟩ : Env M (n + 1)) = ρ.push s :=
      congrArg (fun b => Env.mk b _) (funext (Fin.cases rfl (fun _ => rfl)))
    exact he ▸ read
  obtain_dep ⟨q, hq, read⟩ := name_rows_l M kp sep ψ δ B S
  have hqN : Name_d M B q := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) hS (fun v hv => by balance via [hq])
  obtain_dep ⟨C, hC⟩ := weak_elem_l wf like empty hqN
  refine ⟨C, fun x => ?_⟩
  have truth {s} (hs : Val_d M B U s x.val) :=
    val_formula_eval_l O kp sep g wf like empty φ.code.erase φ.code.closed (ρ.push s) (η.push x)
      (fun t => match t with | .bound i => Fin.cases hs (fun j => hρ (.bound j)) i | .free i => hρ (.free i))
  constructor
  · intro hx
    obtain_dep ⟨s, p, sp, hp, hs⟩ := (val_mem_l M hC).mp hx
    obtain_dep ⟨⟨r, sr, pr⟩, forces⟩ := (sat s p).mp ((read s p).mp sp).2.2
    exact ⟨(val_mem_l M hA).mpr ⟨s, r, sr, g.upward p r hp (supp_entry_l M hS htS sr).2 pr, hs⟩,
      (UnarySchema.denote_iff φ η x).mpr ((truth hs).2.mp ⟨p, hp, forces⟩)⟩
  · rintro ⟨hx, hφ⟩
    obtain_dep ⟨s, p, sp, hp, hs⟩ := (val_mem_l M hA).mp hx
    obtain_dep ⟨q, hq, f⟩ := (truth hs).2.mpr ((UnarySchema.denote_iff φ η x).mp hφ)
    obtain_dep ⟨r, hr, rp, rq⟩ := g.directed p q hp hq
    exact (val_mem_l M hC).mpr ⟨s, r, (read s r).mpr ⟨(supp_entry_l M hS htS sp).1, (g.proper r hr).1,
      (sat s r).mpr ⟨⟨p, sp, rp⟩, (truth hs).1.1 q r (g.proper q hq).1 ⟨(g.proper r hr).1, (g.proper r hr).2, rq⟩ f⟩⟩, hr, hs⟩

include kp g in
/-- 原配对名的所有权均可用，实际求值只含给定的两个值。 -/
theoremₛ val_pair_l (a b : (E).Domain) : ∃ c : (E).Domain, Pair_d E c a b := by
  obtain_dep ⟨s, hs⟩ := weak_val_cover_l wf like empty a
  obtain_dep ⟨t, ht⟩ := weak_val_cover_l wf like empty b
  obtain_dep ⟨d, hd⟩ := npair_weak_l M kp B s t
  have dn := npair_name_weak_l M kp (hs.elim fun _ h => h.1.1) (ht.elim fun _ h => h.1.1) hd
  obtain_dep ⟨c, hc⟩ := weak_elem_l wf like empty dn
  have rows := npair_entry_l M kp.1 (KP.exists_pair kp) hd
  refine ⟨c, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain_dep ⟨v, p, vp, _, hv⟩ := (val_mem_l M hc).mp hx
    rcases ((rows v p).mp vp).2 with rfl | rfl
    · exact Or.inl (Subtype.ext (val_unique_l hv hs))
    · exact Or.inr (Subtype.ext (val_unique_l hv ht))
  · intro hx
    obtain_dep ⟨p, hp⟩ := g.inhabited
    rcases hx with rfl | rfl
    · exact (val_mem_l M hc).mpr ⟨s, p, (rows s p).mpr ⟨(g.proper p hp).1, .inl rfl⟩, hp, hs⟩
    · exact (val_mem_l M hc).mpr ⟨t, p, (rows t p).mpr ⟨(g.proper p hp).1, .inr rfl⟩, hp, ht⟩

include kp sep g in
/-- 同时加强两层权重，解释为扩张中给定集合的并。 -/
theoremₛ val_union_l (a) : ∃ w : (E).Domain, ∀ x : (E).Domain,
    (E).mem x w ↔ ∃ y : (E).Domain, (E).mem y a ∧ (E).mem x y := by
  obtain_dep ⟨t, ht⟩ := weak_val_cover_l wf like empty a
  obtain_dep ⟨S, htS, hS⟩ := ht.elim fun _ h => h.1.1
  letₛ q := ⟪v ∈ S ×ₖ B | ∃ s ∈ S, ∃ p ∈ B, kpair0_sat_l(v, s, p) ∧
    ∃ d, source_sat_l(R, t, d, p) ∧ source_sat_l(R, d, s, p)⟫
  have hqN : Name_d M B q := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) hS (fun v hv => by
    obtain_dep ⟨⟨s, hs, p, hp, hv⟩, _⟩ := (hq v).mp hv; exact ⟨s, p, hv, hs, hp⟩)
  obtain_dep ⟨w, hw⟩ := weak_elem_l wf like empty hqN
  refine ⟨w, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain_dep ⟨s, p, ⟨v, hv, hvq⟩, hp, hs⟩ := (val_mem_l M hw).mp hx
    obtain_dep ⟨_, s', _, p', _, hv', d, ⟨b, db, pb⟩, c, sc, pc⟩ := (hq v).mp hvq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    obtain_dep ⟨dS, bB⟩ := supp_entry_l M hS htS db
    obtain_dep ⟨y, hy⟩ := weak_elem_l wf like empty (show Name_d M B d from ⟨S, dS, hS⟩)
    exact ⟨y, (val_mem_l M ht).mpr ⟨d, b, db, g.upward p b hp bB pb, hy⟩,
      (val_mem_l M hy).mpr ⟨s, c, sc, g.upward p c hp (supp_entry_l M hS dS sc).2 pc, hs⟩⟩
  · rintro ⟨y, hy, hx⟩
    obtain_dep ⟨d, b, db, hb, hd⟩ := (val_mem_l M ht).mp hy
    obtain_dep ⟨s, c, sc, hc, hs⟩ := (val_mem_l M hd).mp hx
    obtain_dep ⟨p, hp, pb, pc⟩ := g.directed b c hb hc
    have sS := (supp_entry_l M hS (supp_entry_l M hS htS db).1 sc).1
    have hpB := (g.proper p hp).1
    obtain_dep ⟨v, hv⟩ := (kpair_interpretation_l M kp.1 (KP.exists_pair kp)).total s p
    exact (val_mem_l M hw).mpr ⟨s, p, ⟨v, hv, (hq v).mpr
      ⟨⟨s, sS, p, hpB, hv⟩, s, sS, p, hpB, hv, d, ⟨b, db, pb⟩, c, sc, pc⟩⟩, hp, hs⟩

end YesMetaZFC.Model.Forcing.Internal
