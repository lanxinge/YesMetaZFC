import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredSpan

/-! # 元素首次进入程序壳的时刻

任意三份已有计算都落在某个共同的后继壳，故非空初段的后继壳之并封闭。
于是一个未在给定初段出现的元素，有首次引入它的列值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n s q N i j l A C x : M.Domain}

variable (k : M.Models KP) in
private set_predicate Ra_after_d / ra_after_m (W P n s q N j x) in M using k,k.1 :=
  ⟪∃ r B, KP.succ0_sat_l(r,j) ∧ Ra_mspan_d(W,P,n,s,q,N,r,B) ∧ x ∈ B⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ Ra_mspan_d.shorten_l (c : Ra_mspan_d W P n s q N l C) (il : M.MemberSubset i l) :
    ∃ A, Ra_mspan_d W P n s q N i A := by
  have h := c.1.short_l il
  have sub := c.2.1.1
  exact t.span_l Z ⟨fun x xs => sub _ (h.1 x xs),sub _ h.2.1,fun j ji z jz => sub _ (h.2.2 j ji z jz)⟩

omit t in
private theoremₛ Ra_after_d.into_l (e : Extensional M) {r B}
    (a : Ra_after_d W P n s q N j x) (h : Ra_mspan_d W P n s q N r B)
    (or' : M.IsOrdinal r) (jr : M.mem j r) : M.mem x B := by
  obtain_dep ⟨_,_,step,c,xc⟩ := a
  exact c.mono_l h (fun y hy => ((step y).mp hy).elim (or'.transitive _ jr _)
    (fun he => (e.eq_of_same_members _ _ he).symm ▸ jr)) _ xc

private theoremₛ Ra_mspan_d.bounded_l (ol : M.IsOrdinal l) (ne : ∃ j, M.mem j l)
    (c : Ra_mspan_d W P n s q N l C) (xc : M.mem x C) :
    ∃ j, M.mem j l ∧ Ra_after_d W P n s q N j x := by
  obtainₛ D,read := ⟪x ∈ W | ∃ j ∈ l, Ra_after_d(W,P,n,s,q,N,j,x)⟫
  have next j (jl : M.mem j l) : ∃ r B, M.IsOrdinal r ∧ M.SuccessorOf r j ∧ Ra_mspan_d W P n s q N r B := by
    obtain_dep ⟨r,or',jr⟩ := KP.ordinal_successor_l k (ol.mem jl)
    obtain_dep ⟨B,h⟩ := c.shorten_l Z t (i := r) fun y hy =>
      ((jr y).mp hy).elim (ol.transitive j jl y) (fun e => (Z.1.eq_of_same_members _ _ e).symm ▸ jl)
    exact ⟨r,B,or',jr,h⟩
  have get {y} (yd : M.mem y D) := ((read y).mp yd).2
  have put {j r B y} (jl : M.mem j l) (jr : M.SuccessorOf r j)
      (h : Ra_mspan_d W P n s q N r B) (yb : M.mem y B) :=
    (read y).mpr ⟨h.2.1.1 y yb,j,jl,r,B,jr,h,yb⟩
  have sd : Ra_mseeds_d s q N l D := by
    obtain_dep ⟨j,jl⟩ := ne
    obtain_dep ⟨_,_,_,jr,h⟩ := next j jl
    refine ⟨fun y ys => put jl jr h (h.1.1 _ ys),put jl jr h h.1.2.1,?_⟩
    intro i il z iz
    obtain_dep ⟨_,_,_,ir,h⟩ := next i il
    exact put il ir h (h.1.2.2 i ir.predecessor_mem z iz)
  have join {i j} (a : M.mem i l) (b : M.mem j l) :
      ∃ r, M.mem r l ∧ (i = r ∨ M.mem i r) ∧ (j = r ∨ M.mem j r) := by
    rcases ol.compare_eq_l Z.1 a b with rfl | lt | gt
    · exact ⟨_,a,.inl rfl,.inl rfl⟩
    · exact ⟨_,b,.inr lt,.inl rfl⟩
    · exact ⟨_,a,.inl rfl,.inr gt⟩
  have cl : Ra_mclosed_d W P n D := by
    refine ⟨fun x xd => ((read x).mp xd).1,?_,?_⟩
    · intro o a b c ad bd cd y val
      obtain_dep ⟨i,il,u⟩ := get ad
      obtain_dep ⟨j,jl,v⟩ := get bd
      obtain_dep ⟨m,ml,w⟩ := get cd
      obtain_dep ⟨p,pl,ip,jp⟩ := join il jl
      obtain_dep ⟨e,el,pe,me⟩ := join pl ml
      obtain_dep ⟨r,B,or',er,h⟩ := next e el
      have le {a b} (br : M.mem b r) (ab : a = b ∨ M.mem a b) :=
        ab.elim (fun eq => eq.symm ▸ br) (or'.transitive _ br _)
      have pr := le er.predecessor_mem pe
      exact put el er h (h.2.1.2.1 o _ _ _ (u.into_l Z.1 h or' (le pr ip))
        (v.into_l Z.1 h or' (le pr jp)) (w.into_l Z.1 h or' (le er.predecessor_mem me)) _ val)
    · intro F nf a ad y ay
      obtain_dep ⟨j,jl,_,_,jr,h,ab⟩ := get ad
      exact put jl jr h (h.2.1.2.2 F nf a ab y ay)
  exact get (c.2.2 _ sd cl _ xc)

/-- 在极限处，每个元素已属于某个严格较早的壳。 -/
theoremₛ Ra_mspan_d.earlier_l (lim : M.IsLimitOrdinal l) (c : Ra_mspan_d W P n s q N l C)
    (xc : M.mem x C) : ∃ i A, M.mem i l ∧ Ra_mspan_d W P n s q N i A ∧ M.mem x A := by
  obtain_dep ⟨j,jl,i,A,ji,a,xa⟩ := c.bounded_l Z t lim.1 lim.2.1 xc
  exact ⟨i,A,oc_succ_in_lim_l k lim jl ji,a,xa⟩

theoremₛ Ra_mspan_d.first_l (ol : M.IsOrdinal l) (il : M.mem i l)
    (a : Ra_mspan_d W P n s q N i A) (c : Ra_mspan_d W P n s q N l C)
    (xc : M.mem x C) (out : ¬ M.mem x A) :
    ∃ j r B D, M.mem j l ∧ (i = j ∨ M.mem i j) ∧ M.SuccessorOf r j ∧
      Ra_mspan_d W P n s q N j B ∧ Ra_mspan_d W P n s q N r D ∧ M.mem x D ∧ ¬ M.mem x B := by
  obtain_dep ⟨m,ml,u⟩ := c.bounded_l Z t ol ⟨i,il⟩ xc
  obtainₛ H,read := ⟪j ∈ l | Ra_after_d(W,P,n,s,q,N,j,x)⟫
  obtain_dep ⟨j,jh,min⟩ := KP.mem_minimal_exists_d k ⟨m,(read m).mpr ⟨ml,u⟩⟩
  obtain ⟨jl,hit⟩ := (read j).mp jh
  have ij := (ol.compare_eq_l Z.1 il jl).imp_right fun h =>
    h.resolve_right fun ji => out (hit.into_l Z.1 a (ol.mem il) ji)
  obtain_dep ⟨r,D,jr,hd,xd⟩ := hit
  obtain_dep ⟨B,hb⟩ := c.shorten_l Z t (ol.transitive j jl)
  refine ⟨j,r,B,D,jl,ij,jr,hb,hd,xd,?_⟩
  intro xb
  by_cases ne : ∃ p, M.mem p j
  · obtain_dep ⟨p,pj,v⟩ := hb.bounded_l Z t (ol.mem jl) ne xb
    exact min p ((read p).mpr ⟨ol.transitive _ jl _ pj,v⟩) pj
  · exact out (hb.mono_l a (fun p pj => (ne ⟨p,pj⟩).elim) x xb)

end YesMetaZFC.SetTheory.InnerModel
