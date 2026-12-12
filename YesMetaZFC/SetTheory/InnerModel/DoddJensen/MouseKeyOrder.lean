import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKeyTransport

/-! # 比较数据的字典良序

在一个比较数据集合内，依次取最小 Jensen 高度、最小生成界和最小有限序数参数。
三个候选集都由原三元组精确分离得到。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem rd_triple_injective_l {s a ρ p b σ q : M.Domain}
    (x : Rd_triple_d s a ρ p) (y : Rd_triple_d s b σ q) : a = b ∧ ρ = σ ∧ p = q := by
  obtain_dep ⟨u,up,su⟩ := x
  obtain_dep ⟨v,vq,sv⟩ := y
  obtain ⟨ab,rfl⟩ := kpair_injective_l M su sv
  exact ⟨ab,kpair_injective_l M up vq⟩

theorem rd_triple_mem_l {s a ρ p T : M.Domain} (h : Rd_triple_d s a ρ p)
    (tr : M.TransitiveSet T) (hs : M.mem s T) : M.mem a T ∧ M.mem ρ T ∧ M.mem p T := by
  obtain_dep ⟨u,up,su⟩ := h
  obtain ⟨ha,hu⟩ := su.mem_l M tr hs
  exact ⟨ha,up.mem_l M tr hu⟩

variable (k : M.Models KP) in
set_predicate Dj_key_tuple_d / dj_key_tuple_m (ω s) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ a ρ p, Rd_triple_d(s,a,ρ,p) ∧ KP.ord0_sat_l(a) ∧ KP.ord0_sat_l(ρ) ∧ Finite_d(ω,p) ∧
    ∀ x ∈ p, KP.ord0_sat_l(x)⟫

variable (e : Extensional M) in
set_predicate Dj_tuple_lt_d / dj_tuple_lt_m (s t) in M using e :=
  ⟪∃ a ρ p b σ q, Rd_triple_d(s,a,ρ,p) ∧ Rd_triple_d(t,b,σ,q) ∧ Dj_key_lt_d(a,ρ,p,b,σ,q)⟫

theorem dj_tuple_lt_read_l {s t a ρ p b σ q : M.Domain}
    (x : Rd_triple_d s a ρ p) (y : Rd_triple_d t b σ q) : Dj_tuple_lt_d s t ↔ Dj_key_lt_d a ρ p b σ q := by
  refine ⟨?_,fun h => ⟨a,ρ,p,b,σ,q,x,y,h⟩⟩
  rintro ⟨a',ρ',p',b',σ',q',x',y',h⟩
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l x x'
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l y y'
  exact h

theorem Dj_tuple_lt_d.irrefl_l (k : M.Models KP) {s : M.Domain} : ¬ Dj_tuple_lt_d s s := by
  rintro ⟨a,ρ,p,b,σ,q,x,y,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l x y
  rcases h with h | ⟨_,h⟩
  · exact KP.mem_irrefl_d k a h
  · exact h.elim (KP.mem_irrefl_d k ρ) (fun h => Op_lt_d.irrefl_l h.2)

theorem Dj_tuple_lt_d.trans_l (Z : M.Models ZF) {ω s t u : M.Domain}
    (ht : Dj_key_tuple_d (ZF.modelsKP Z) ω t) (hu : Dj_key_tuple_d (ZF.modelsKP Z) ω u)
    (st : Dj_tuple_lt_d s t) (tu : Dj_tuple_lt_d t u) : Dj_tuple_lt_d s u := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨a,ρ,p,b,σ,q,sx,ty,st⟩ := st
  obtain_dep ⟨c,τ,r,uz,oc,oτ,_,or⟩ := hu
  obtain_dep ⟨b',σ',q',ty',_,_,_,oq⟩ := ht
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l ty ty'
  have h := (dj_tuple_lt_read_l ty uz).mp tu
  refine (dj_tuple_lt_read_l sx uz).mpr ?_
  rcases st with ab | ⟨rfl,g⟩
  · exact .inl (h.elim (fun bc => oc.transitive b bc a ab) (fun h => h.1 ▸ ab))
  rcases h with bc | ⟨rfl,h⟩
  · exact .inl bc
  refine .inr ⟨rfl,?_⟩
  rcases g with lt | ⟨rfl,g⟩
  · exact .inl (h.elim (fun στ => oτ.transitive σ στ ρ lt) (fun h => h.1 ▸ lt))
  rcases h with lt | ⟨rfl,h⟩
  · exact .inl lt
  refine .inr ⟨rfl,?_⟩
  obtain_dep ⟨B,hB⟩ := KP.exists_pair k q r
  obtain_dep ⟨T,tr,bT⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) B
  obtain_dep ⟨δ,od,hδ⟩ := KP.ordinal_part_l k tr
  have qT := tr B bT q ((hB q).mpr (.inl rfl))
  have rT := tr B bT r ((hB r).mpr (.inr rfl))
  exact g.trans_l k od (fun z zq => (hδ z).mpr ⟨tr q qT z zq,oq z zq⟩)
    (fun z zr => (hδ z).mpr ⟨tr r rT z zr,or z zr⟩) h

private set_predicate Dj_height_in_d / dj_height_in_m (C a) in M :=
  ⟪∃ s ∈ C, ∃ ρ p, Rd_triple_d(s,a,ρ,p)⟫

private set_predicate Dj_projectum_in_d / dj_projectum_in_m (C a ρ) in M :=
  ⟪∃ s ∈ C, ∃ p, Rd_triple_d(s,a,ρ,p)⟫

private set_predicate Dj_parameter_in_d / dj_parameter_in_m (C a ρ p) in M :=
  ⟪∃ s ∈ C, Rd_triple_d(s,a,ρ,p)⟫

/-- 任意非空的实际比较数据族都有最小元。 -/
theorem dj_tuple_least_l (Z : M.Models ZF) {ω C : M.Domain} (hw : M.IsOmega ω)
    (hne : ∃ s, M.mem s C) (fam : ∀ s, M.mem s C → Dj_key_tuple_d (ZF.modelsKP Z) ω s) :
    ∃ s, M.mem s C ∧ ∀ t, M.mem t C → s = t ∨ Dj_tuple_lt_d s t := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T,tr,cT⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) C
  obtain_dep ⟨δ,od,hδ⟩ := KP.ordinal_part_l k tr
  have inside {s a ρ p} (sC : M.mem s C) (x : Rd_triple_d s a ρ p) :
      M.mem a δ ∧ M.mem ρ δ ∧ M.mem p T ∧ Finite_d I ω p ∧ M.MemberSubset p δ := by
    obtain_dep ⟨b,σ,q,y,ob,oσ,f,o⟩ := fam s sC
    obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l x y
    obtain ⟨aT,ρT,pT⟩ := rd_triple_mem_l x tr (tr C cT s sC)
    exact ⟨(hδ a).mpr ⟨aT,ob⟩,(hδ ρ).mpr ⟨ρT,oσ⟩,pT,f,fun x xp => (hδ x).mpr ⟨tr p pT x xp,o x xp⟩⟩
  let φ : UnarySchema 1 := {code := closedₛ dj_height_in_m (.bound 1) .newest}
  let ρ₀ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  have sφ a : φ.denote ρ₀ a ↔ Dj_height_in_d C a := readₛ dj_height_in_sat_l Z.1 ..
  obtain_dep ⟨A,hA⟩ := ZF.separation_exists_d Z φ ρ₀ δ
  have aA a : M.mem a A ↔ Dj_height_in_d C a :=
    ((hA a).trans (and_congr_right fun _ => sφ a)).trans ⟨And.right,fun h =>
      ⟨h.elim fun s ⟨sC,_,_,x⟩ => (inside sC x).1,h⟩⟩
  obtain_dep ⟨u,uC⟩ := hne
  obtain_dep ⟨b,σ,q,x,_,_,_,_⟩ := fam u uC
  obtain_dep ⟨a,ha,leastA⟩ := od.least_eq_l Z.1 (fun b hb => ((hA b).mp hb).1)
    ⟨b,(aA b).mpr ⟨u,uC,σ,q,x⟩⟩
  obtain_dep ⟨v,vC,ν,r,y⟩ := (aA a).mp ha
  let ψ : UnarySchema 2 := {code := closedₛ dj_projectum_in_m (.bound 2) (.bound 1) .newest}
  let η := ρ₀.push a
  have sψ ρ : ψ.denote η ρ ↔ Dj_projectum_in_d C a ρ := readₛ dj_projectum_in_sat_l Z.1 ..
  obtain_dep ⟨B,hB⟩ := ZF.separation_exists_d Z ψ η δ
  have bB ρ : M.mem ρ B ↔ Dj_projectum_in_d C a ρ :=
    ((hB ρ).trans (and_congr_right fun _ => sψ ρ)).trans ⟨And.right,fun h =>
      ⟨h.elim fun s ⟨sC,_,x⟩ => (inside sC x).2.1,h⟩⟩
  obtain_dep ⟨ρ,hρ,leastB⟩ := od.least_eq_l Z.1 (fun b hb => ((hB b).mp hb).1)
    ⟨ν,(bB ν).mpr ⟨v,vC,r,y⟩⟩
  obtain_dep ⟨w,wC,q',z⟩ := (bB ρ).mp hρ
  let χ : UnarySchema 3 := {code := closedₛ dj_parameter_in_m (.bound 3) (.bound 2) (.bound 1) .newest}
  let θ := η.push ρ
  have sχ p : χ.denote θ p ↔ Dj_parameter_in_d C a ρ p := readₛ dj_parameter_in_sat_l Z.1 ..
  obtain_dep ⟨P,hP⟩ := ZF.separation_exists_d Z χ θ T
  have pP p : M.mem p P ↔ Dj_parameter_in_d C a ρ p :=
    ((hP p).trans (and_congr_right fun _ => sχ p)).trans ⟨And.right,fun h =>
      ⟨h.elim fun s ⟨sC,x⟩ => (inside sC x).2.2.1,h⟩⟩
  obtain_dep ⟨p,hp,leastP⟩ := op_least_l Z I hw od ⟨q',(pP q').mpr ⟨w,wC,z⟩⟩ (fun q hq => by
    obtain_dep ⟨s,sC,t⟩ := (pP q).mp hq
    exact (inside sC t).2.2.2)
  obtain_dep ⟨s,sC,sx⟩ := (pP p).mp hp
  refine ⟨s,sC,fun t tC => ?_⟩
  obtain_dep ⟨b,σ,q,tx,_,_,_,_⟩ := fam t tC
  rcases leastA b ((aA b).mpr ⟨t,tC,σ,q,tx⟩) with rfl | lt
  · rcases leastB σ ((bB σ).mpr ⟨t,tC,q,tx⟩) with rfl | lt
    · rcases leastP q ((pP q).mpr ⟨t,tC,tx⟩) with rfl | lt
      · exact .inl (rd_fun_unique_l Z.1 (rd_triple_value_l Z.1 sx) (rd_triple_value_l Z.1 tx))
      · exact .inr ((dj_tuple_lt_read_l sx tx).mpr (.inr ⟨rfl,.inr ⟨rfl,lt⟩⟩))
    · exact .inr ((dj_tuple_lt_read_l sx tx).mpr (.inr ⟨rfl,.inl lt⟩))
  · exact .inr ((dj_tuple_lt_read_l sx tx).mpr (.inl lt))

theorem dj_tuple_compare_l (Z : M.Models ZF) {ω s t : M.Domain} (hw : M.IsOmega ω)
    (hs : Dj_key_tuple_d (ZF.modelsKP Z) ω s) (ht : Dj_key_tuple_d (ZF.modelsKP Z) ω t) :
    s = t ∨ Dj_tuple_lt_d s t ∨ Dj_tuple_lt_d t s := by
  obtain_dep ⟨B,hB⟩ := KP.exists_pair (ZF.modelsKP Z) s t
  have sB := (hB s).mpr (.inl rfl)
  have tB := (hB t).mpr (.inr rfl)
  obtain_dep ⟨v,vB,least⟩ := dj_tuple_least_l Z hw ⟨s,sB⟩ (fun u hu => ((hB u).mp hu).elim
    (fun eq => eq.symm ▸ hs) (fun eq => eq.symm ▸ ht))
  rcases (hB v).mp vB with rfl | rfl
  · exact (least t tB).imp id Or.inl
  · exact (least s sB).imp Eq.symm Or.inr

end YesMetaZFC.SetTheory.InnerModel
