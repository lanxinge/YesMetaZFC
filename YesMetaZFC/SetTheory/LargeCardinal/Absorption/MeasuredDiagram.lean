import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRun
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredLimit

/-! # 返像包含所决定的高层迭代图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_range_model_d / nm_range_model_m (ω e U A c τ) in M using Z,I,Z.1 :=
  ⟪∃ X R, Smem_d(c,X,R) ∧ Formula.satisfies_isTransitive_iff(X) ∧
    smap_sat_l(ω,c,e,X,U,τ) ∧ Formula.satisfies_isRange_iff(A,τ)⟫

set_predicate Nm_range_factor_d / nm_range_factor_m (s t f) in M :=
  ⟪(∀ p ∈ f, ∃ x y, eb_pair(p,x,y)) ∧
    (∀ x y, esp_entry(x,y,f) ↔ (∃ z, esp_entry(x,z,s) ∧ esp_entry(y,z,t)))⟫

private theorem nm_range_factor_l {ω c d e X Y U A B s t : M.Domain}
    (left : Smap_d I ω c e X U s) (right : Smap_d I ω d e Y U t)
    (sa : M.IsRangeOf I A s) (tb : M.IsRangeOf I B t) (incl : M.MemberSubset A B) :
    ∃ f, Smap_d I ω c d X Y f ∧ Nm_range_factor_d s t f := by
  let ρ : Env M 2 := ⟨Fin.cases s (fun _ => t),fun _ => s⟩
  let φ : BinarySchema 2 :=
    { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4))) }
  have sat x y : φ.denote ρ x y ↔ ∃ z, Rd_entry_d x z s ∧ Rd_entry_d y z t := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f,hf,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := Y)
    (fun x hx => by
      obtain_dep ⟨z,_,xz⟩ := left.1.1.2.2 x hx
      obtain_dep ⟨y,yz⟩ := (tb z).mp (incl z ((sa z).mpr ⟨x,xz⟩))
      exact ⟨y,(sat x y).mpr ⟨z,xz,yz⟩⟩)
    (fun x _ y y' hy hy' => by
      obtain_dep ⟨z,xz,yz⟩ := (sat x y).mp hy
      obtain_dep ⟨z',xz',yz'⟩ := (sat x y').mp hy'
      exact right.1.2 y y' z yz ((left.1.1.1.2 x z' z xz' xz) ▸ yz'))
    (fun x y _ h => ((sat x y).mp h).elim fun _ h => right.1.1.input_mem_of_pairMember h.2)
  have read x y := (fs x y).trans ((and_congr_right fun _ => sat x y).trans
    ⟨And.right,fun h => ⟨h.elim fun _ h => left.1.1.input_mem_of_pairMember h.1,h⟩⟩)
  exact ⟨f,smap_factor_l I Z left right hf (fun x y z xy yz => by
    obtain_dep ⟨v,xv,yv⟩ := (read x y).mp xy
    exact right.1.1.1.2 y v z yv yz ▸ xv),hf.1.1,read⟩

/-- 对每个已经实现的返回像取其唯一传递表示。两张内部表保存模型码
和返回图；因子图完全由同一目标里的像包含决定。 -/
theorem nm_range_diagram_l
    {ω T B e U S H : M.Domain} (hw : M.IsOmega ω)
    (order : It_order_d ω T) (branch : It_branch_d ω T B)
    (mt : Smem_d I e U S) (seq : M.IsSequenceOfLength I H ω)
    (rows : ∀ i A, Rd_entry_d i A H → ∃ c τ, Nm_range_model_d Z ω e U A c τ)
    (included : ∀ i j A B, Rd_entry_d i j T → Rd_entry_d i A H → Rd_entry_d j B H → M.MemberSubset A B) :
    ∃ Q G P, It_diagram_d I ω ω T Q G ∧ It_embedding_d I ω B Q G e U S P ∧
      ∀ i A c τ, Rd_entry_d i A H → Rd_entry_d i c Q → Rd_entry_d i τ P →
        Nm_range_model_d Z ω e U A c τ := by
  have total i (hi : M.mem i ω) : ∃ A c τ, Rd_entry_d i A H ∧ Nm_range_model_d Z ω e U A c τ := by
    obtain_dep ⟨A,ia⟩ := (seq.2.2 i).mp hi
    obtain_dep ⟨c,τ,model⟩ := rows i A ia
    exact ⟨A,c,τ,ia,model⟩
  have unique {i A A' c τ d σ} (ia : Rd_entry_d i A H) (ib : Rd_entry_d i A' H)
      (a : Nm_range_model_d Z ω e U A c τ) (b : Nm_range_model_d Z ω e U A' d σ) :
      c = d ∧ τ = σ := by
    have eq := seq.2.1.2 i A' A ib ia
    subst A'
    obtain_dep ⟨X,R,mx,xt,ex,sa⟩ := a
    obtain_dep ⟨Y,S,my,yt,ey,tb⟩ := b
    obtain_dep ⟨xy,ts⟩ := nm_range_return_unique_l Z hw mx my mt xt yt ex ey sa tb
    subst Y
    exact ⟨(smem_unique_l I Z.1 mx my).1,ts⟩
  let ρ : Env M 4 := ⟨fun i => [ω,e,U,H].get i,fun _ => ω⟩
  let φ : BinarySchema 4 := {
    code := closedₛ .existsE (.existsE (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
      (nm_range_model_m (.bound 4) (.bound 5) (.bound 6) (.bound 1) (.bound 2) .newest))) }
  let ψ : BinarySchema 4 := {
    code := closedₛ .existsE (.existsE (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
      (nm_range_model_m (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest (.bound 2)))) }
  have cs i c : φ.denote ρ i c ↔ ∃ A τ, Rd_entry_d i A H ∧ Nm_range_model_d Z ω e U A c τ := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,nm_range_model_sat_l Z]
    rfl
  have ps i τ : ψ.denote ρ i τ ↔ ∃ A c, Rd_entry_d i A H ∧ Nm_range_model_d Z ω e U A c τ := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,nm_range_model_sat_l Z]
    rfl
  have ctotal i (hi : M.mem i ω) : ∃ c, φ.denote ρ i c := by
    obtain_dep ⟨A,c,τ,ia,model⟩ := total i hi
    exact ⟨c,(cs i c).mpr ⟨A,τ,ia,model⟩⟩
  have ptotal i (hi : M.mem i ω) : ∃ τ, ψ.denote ρ i τ := by
    obtain_dep ⟨A,c,τ,ia,model⟩ := total i hi
    exact ⟨τ,(ps i τ).mpr ⟨A,c,ia,model⟩⟩
  have cu i (_ : M.mem i ω) c d (hc : φ.denote ρ i c) (hd : φ.denote ρ i d) : c = d := by
    obtain_dep ⟨_,_,ia,ma⟩ := (cs i c).mp hc
    obtain_dep ⟨_,_,ib,mb⟩ := (cs i d).mp hd
    exact (unique ia ib ma mb).1
  have pu i (_ : M.mem i ω) s t (hs : ψ.denote ρ i s) (ht : ψ.denote ρ i t) : s = t := by
    obtain_dep ⟨_,_,ia,ma⟩ := (ps i s).mp hs
    obtain_dep ⟨_,_,ib,mb⟩ := (ps i t).mp ht
    exact (unique ia ib ma mb).2
  obtain_dep ⟨D,ds⟩ := ZF.exists_functionalImageOn Z φ ρ ω ctotal cu
  obtain_dep ⟨Q,qf,qs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ ctotal cu
    (fun i c hi hc => (ds c).mpr ⟨i,hi,hc⟩)
  obtain_dep ⟨A,as⟩ := ZF.exists_functionalImageOn Z ψ ρ ω ptotal pu
  obtain_dep ⟨P,pf,pres⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ ptotal pu
    (fun i t hi ht => (as t).mpr ⟨i,hi,ht⟩)
  have model i A c t (ia : Rd_entry_d i A H) (ic : Rd_entry_d i c Q) (it : Rd_entry_d i t P) :
      Nm_range_model_d Z ω e U A c t := by
    obtain_dep ⟨A',d,ib,mb⟩ := (ps i t).mp ((pres i t).mp it).2
    obtain_dep ⟨A'',s,ix,mx⟩ := (cs i c).mp ((qs i c).mp ic).2
    have eq := seq.2.1.2 i A' A ib ia
    have cd := (unique ix ib mx mb).1
    subst A' d
    exact mb
  -- 各树边在同一真实目标的两个返回图之间取相同的值。
  let θ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  let χ : BinarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (kpair0_m (.bound 5) (.bound 3) (.bound 2)) (.conj
        (rd_entry0_m (.bound 3) (.bound 1) (.bound 6)) (.conj
          (rd_entry0_m (.bound 2) .newest (.bound 6)) (nm_range_factor_m (.bound 1) .newest (.bound 4)))))))) }
  have read p f : χ.denote θ p f ↔ ∃ i j s t, KPair_d M p i j ∧
      Rd_entry_d i s P ∧ Rd_entry_d j t P ∧ Nm_range_factor_d s t f := by
    simp only [χ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,nm_range_factor_sat_l Z.1]
    rfl
  have factor i j s t c d X Y R S (ij : Rd_entry_d i j T)
      (is : Rd_entry_d i s P) (jt : Rd_entry_d j t P) (ic : Rd_entry_d i c Q) (jd : Rd_entry_d j d Q)
      (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) :
      ∃ f, Smap_d I ω c d X Y f ∧ Nm_range_factor_d s t f := by
    obtain_dep ⟨A,ia⟩ := (seq.2.2 i).mp (order.bound i j ij).1
    obtain ⟨B₀,jb⟩ := (seq.2.2 j).mp (order.bound i j ij).2
    obtain_dep ⟨X',R',mc,_,es,sa⟩ := model i A c s ia ic is
    obtain_dep ⟨Y',S',md,_,et,tb⟩ := model j B₀ d t jb jd jt
    obtain_dep ⟨ex,er⟩ := smdl_unique_l I mc.1 mx
    obtain ⟨ey,es₀⟩ := smdl_unique_l I md.1 my
    subst X' R' Y' S'
    exact nm_range_factor_l Z es et sa tb (included i j A B₀ ij ia jb)
  have gtotal p (hp : M.mem p T) : ∃ f, χ.denote θ p f := by
    obtain_dep ⟨i,j,pair⟩ := order.relation p hp
    have ij : Rd_entry_d i j T := ⟨p,pair,hp⟩
    obtain_dep ⟨_,is⟩ := (pf.2.1 i).mp (order.bound i j ij).1
    obtain_dep ⟨_,jt⟩ := (pf.2.1 j).mp (order.bound i j ij).2
    obtain_dep ⟨c,ic⟩ := (qf.2.1 i).mp (order.bound i j ij).1
    obtain_dep ⟨d,jd⟩ := (qf.2.1 j).mp (order.bound i j ij).2
    obtain_dep ⟨A,ia⟩ := (seq.2.2 i).mp (order.bound i j ij).1
    obtain ⟨B₀,jb⟩ := (seq.2.2 j).mp (order.bound i j ij).2
    obtain_dep ⟨X,R,mx,_⟩ := model i A c _ ia ic is
    obtain_dep ⟨Y,S,my,_⟩ := model j B₀ d _ jb jd jt
    obtain_dep ⟨f,_,spec⟩ := factor i j _ _ c d X Y R S ij is jt ic jd mx.1 my.1
    exact ⟨f,(read p f).mpr ⟨i,j,_,_,pair,is,jt,spec⟩⟩
  have same {s t f g} (a : Nm_range_factor_d s t f) (b : Nm_range_factor_d s t g) : f = g :=
    (show M.IsSetRelation I f from a.1).eq_of_pairMember_iff Z.1 b.1
      (fun x y => (a.2 x y).trans (b.2 x y).symm)
  have gu p (_ : M.mem p T) f g (hf : χ.denote θ p f) (hg : χ.denote θ p g) : f = g := by
    obtain_dep ⟨i,j,s,t,hp,is,jt,fs⟩ := (read p f).mp hf
    obtain_dep ⟨i',j',s',t',hp',is',jt',gs⟩ := (read p g).mp hg
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hp'
    have es := pf.1.2 i s' s is' is
    have et := pf.1.2 j t' t jt' jt
    subst s' t'
    exact same fs gs
  obtain_dep ⟨Zs,zs⟩ := ZF.exists_functionalImageOn Z χ θ T gtotal gu
  obtain_dep ⟨G,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I χ θ gtotal gu
    (fun p f hp hf => (zs f).mpr ⟨p,hp,hf⟩)
  have spec {i j f s t} (ij : It_map_d G i j f) (is : Rd_entry_d i s P) (jt : Rd_entry_d j t P) :
      Nm_range_factor_d s t f := by
    obtain_dep ⟨p,pair,pf₀⟩ := ij
    obtain_dep ⟨i',j',s',t',pair',is',jt',read'⟩ := (read p f).mp ((gs p f).mp pf₀).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    have es := pf.1.2 i s' s is' is
    have et := pf.1.2 j t' t jt' jt
    subst s' t'
    exact read'
  have comm {i j f s t x y z} (ij : It_map_d G i j f) (is : Rd_entry_d i s P) (jt : Rd_entry_d j t P)
      (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z t) : Rd_entry_d x z s := by
    obtain_dep ⟨w,xw,yw⟩ := ((spec ij is jt).2 x y).mp xy
    obtain_dep ⟨A,ja⟩ := (seq.2.2 j).mp (pf.2.1 j |>.mpr ⟨t,jt⟩)
    obtain_dep ⟨c,jc⟩ := (qf.2.1 j).mp (pf.2.1 j |>.mpr ⟨t,jt⟩)
    obtain_dep ⟨_,_,_,_,em,_⟩ := model j A c t ja jc jt
    exact em.1.1.1.2 y w z yw yz ▸ xw
  have diag : It_diagram_d I ω ω T Q G := by
    refine_pack ⟨order,qf.1,qf.2.1,?_,gf.1,gf.2.1,?_,?_,?_⟩
    · intro i c ic
      have hi := qf.input_mem_of_pairMember ic
      obtain_dep ⟨A,ia⟩ := (seq.2.2 i).mp hi
      obtain_dep ⟨t,it⟩ := (pf.2.1 i).mp hi
      obtain_dep ⟨X,R,mx,_⟩ := model i A c t ia ic it
      exact ⟨X,R,mx.1⟩
    · intro i j f c X R d Y S ij ic jd mx my
      obtain_dep ⟨s,is⟩ := (pf.2.1 i).mp (qf.input_mem_of_pairMember ic)
      obtain_dep ⟨t,jt⟩ := (pf.2.1 j).mp (qf.input_mem_of_pairMember jd)
      obtain_dep ⟨g,em,sg⟩ := factor i j s t c d X Y R S
        (by obtain_dep ⟨p,hp,hg⟩ := ij; exact ⟨p,hp,gf.input_mem_of_pairMember hg⟩) is jt ic jd mx my
      exact (same sg (spec ij is jt)) ▸ em
    · intro i f ii x y xy
      have edge := ii
      obtain_dep ⟨p,hp,fp⟩ := edge
      have hi := (order.bound i i ⟨p,hp,gf.input_mem_of_pairMember fp⟩).1
      obtain_dep ⟨s,is⟩ := (pf.2.1 i).mp hi
      obtain_dep ⟨c,ic⟩ := (qf.2.1 i).mp hi
      obtain_dep ⟨A,ia⟩ := (seq.2.2 i).mp hi
      obtain_dep ⟨_,_,_,_,em,_⟩ := model i A c s ia ic is
      obtain_dep ⟨z,xz,yz⟩ := ((spec ii is is).2 x y).mp xy
      exact em.1.2 x y z xz yz
    · intro i j k f g h ij jk ik x y z xy yz
      have first := ij
      have next := jk
      obtain_dep ⟨p,hp,fp⟩ := first
      obtain_dep ⟨q,hq,gq⟩ := next
      obtain_dep ⟨s,is⟩ := (pf.2.1 i).mp (order.bound i j ⟨p,hp,gf.input_mem_of_pairMember fp⟩).1
      obtain_dep ⟨t,jt⟩ := (pf.2.1 j).mp (order.bound i j ⟨p,hp,gf.input_mem_of_pairMember fp⟩).2
      obtain_dep ⟨u,ku⟩ := (pf.2.1 k).mp (order.bound j k ⟨q,hq,gf.input_mem_of_pairMember gq⟩).2
      obtain_dep ⟨v,yv,zv⟩ := ((spec jk jt ku).2 y z).mp yz
      exact ((spec ik is ku).2 x z).mpr ⟨v,comm ij is jt xy yv,zv⟩
  obtain ⟨P₀,rest⟩ := ZF.exists_restriction Z I P B
  have p₀ := rest.isSetFunctionFromTo pf (fun i hi => branch.subset i hi)
  have output : It_embedding_d I ω B Q G e U S P₀ := by
    refine ⟨mt.1,p₀.1,p₀.2.1,?_,?_⟩
    · intro i t c X R it ic mx
      obtain_dep ⟨A,ia⟩ := (seq.2.2 i).mp (qf.input_mem_of_pairMember ic)
      obtain_dep ⟨X',R',m,_,em,_⟩ := model i A c t ia ic ((rest.2 i t).mp it).2
      obtain_dep ⟨ex,er⟩ := smdl_unique_l I m.1 mx
      subst X' R'
      exact em
    · intro i j f s t ij is jt x y z xy yz
      exact comm ij ((rest.2 i s).mp is).2 ((rest.2 j t).mp jt).2 xy yz
  exact_pack ⟨Q,G,P₀,diag,output,fun i A c t ia ic it => model i A c t ia ic ((rest.2 i t).mp it).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
