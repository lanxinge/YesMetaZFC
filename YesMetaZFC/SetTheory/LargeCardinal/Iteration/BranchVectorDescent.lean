import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorImage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorBound

/-! # 把各结点的实际枝函数送进同一个下降秩的像 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_vvalue_d / it_vvalue_m (o G H F i a) in M using Z.1 :=
  ⟪∃ k u D f v E, it_map_sat_l(G,o,i,k) ∧ rd_entry0_sat_l(i,u,H) ∧ kpair0_sat_l(u,D,f) ∧
    kpair0_sat_l(v,i,f) ∧ rd_entry0_sat_l(F,E,k) ∧ rd_entry0_sat_l(v,a,E)⟫

/-- 同一根秩函数在每个实际复制结点求值，得到一张内部 `ω` 长的严格下降序数图。 -/
theorem it_vector_descent_l (CM : M.Models ZFC)
    {ω T Q G B δ H A o z W S τ P K γ C R θ F : M.Domain}
    (vectors : It_desc_vectors_d Z ω T Q G B δ H A) (diagram : It_diagram_d I ω ω T Q G)
    (root : Ep_source_d I ω ω K W S) (mW : Smem_d I z W S) (oz : Rd_entry_d o z Q)
    (cl : Ec_closed_d τ W) (power : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ)
    (tW : M.mem T W) (bW : M.mem B W)
    (cW : M.mem C W) (rW : M.mem R W) (θW : M.mem θ W) (fW : M.mem F W)
    (ordθ : M.IsOrdinal θ) (rank : Fn0_d C θ F)
    (carrier : ∀ u, M.mem u C ↔ It_vector_d ω γ B u)
    (rel : ∀ u v, Rd_entry_d u v R ↔ M.mem u C ∧ M.mem v C ∧ It_vector_lt_d T B u v)
    (strict : ∀ u v a b, Rd_entry_d u v R → Rd_entry_d u a F → Rd_entry_d v b F → M.mem a b)
    (nodes : ∀ i c, Rd_entry_d i c Q → ∃ X R K, Smem_d I c X R ∧ Ep_source_d I ω ω K X R ∧ Ec_closed_d τ X)
    (bounds : ∀ i, M.mem i ω → ∃ k γ', It_map_d G o i k ∧ Rd_entry_d γ γ' k ∧ M.IsOrdinal γ' ∧
      ∀ u D f b x, Rd_entry_d i u H → KPair_d M u D f → Rd_entry_d b x f → M.mem x γ') :
    ∃ D, It_ordinal_desc_d ω Q G D := by
  let kp := ZF.modelsKP Z
  have hw := root.omega
  have tr := root.transitive
  let ρ : Env M 4 := ⟨fun i => [F,H,G,o].get i,fun _ => ω⟩
  let φ : BinarySchema 4 := { code := closedₛ it_vvalue_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat i a : φ.denote ρ i a ↔ It_vvalue_d o G H F i a := readₛ it_vvalue_sat_l Z ((ρ.push i).push a) ..
  have data i (hi : M.mem i ω) : ∃ c X S K k T' γ' C' R' θ' F' u D f v,
      Rd_entry_d i c Q ∧ Smem_d I c X S ∧ Ep_source_d I ω ω K X S ∧ Ec_closed_d τ X ∧
      It_map_d G o i k ∧ Rd_entry_d T T' k ∧ Rd_entry_d γ γ' k ∧ Rd_entry_d F F' k ∧
      M.IsOrdinal θ' ∧ It_vlocal_d X ω T' B γ' C' R' θ' F' ∧
      Rd_entry_d i u H ∧ KPair_d M u D f ∧ KPair_d M v i f ∧ M.mem v X ∧ M.mem v C' ∧
      M.mem D X ∧ M.mem f X ∧ Fn0_d D γ' f ∧
      (∀ b, M.mem b D ↔ M.mem b B ∧ M.mem i b) ∧
      ∀ a, It_vvalue_d o G H F i a ↔ Rd_entry_d v a F' := by
    obtain ⟨c,ic⟩ := (diagram.model_domain i).mp hi
    obtain ⟨X,S,K,m,src,closed⟩ := nodes i c ic
    obtain ⟨k,γ',ik,jγ,_,values⟩ := bounds i hi
    have map := diagram.elementary o i k z W _ c X S ik oz ic mW.1 m.1
    obtain ⟨T',_,jT⟩ := map.1.1.2.2 T tW
    obtain ⟨C',_,jC⟩ := map.1.1.2.2 C cW
    obtain ⟨R',_,jR⟩ := map.1.1.2.2 R rW
    obtain ⟨θ',_,jθ⟩ := map.1.1.2.2 θ θW
    obtain ⟨F',_,jF⟩ := map.1.1.2.2 F fW
    have jB := ec_real_family_fixed_l Z root cl mW m src.transitive map power size bW
      (fun b hb => ((vectors.bad b).mp hb).1.subset)
    have law := it_vector_image_l Z hw tr src.transitive mW m map root.omega_mem
      jT jB jγ jC jR jθ jF carrier rel rank strict
    have θord := map.ordinal_l Z hw tr src.transitive mW m jθ ordθ
    obtain ⟨u,_,iu⟩ := vectors.function.2.1 i hi
    obtain ⟨D,f,up,ff,dom,fx⟩ := vectors.capture_l Z CM diagram ic m src closed power size iu
    have dx := sc_function_domain_mem_l Z hw src.transitive m src.theory fx ff
    have ix := src.transitive ω src.omega_mem i hi
    obtain ⟨v,vx,vp⟩ := (src.algebra_l kp).kpair_l ix fx
    have fγ := ff.retarget_l (fun b x bx => values u D f b x iu up bx)
    have vc := law.admits v i f D vx ix fx dx
      ⟨vp,hi,fγ,fun b h => (dom b).mp h,fun b h h' => (dom b).mpr ⟨h,h'⟩⟩
    refine ⟨c,X,S,K,k,T',γ',C',R',θ',F',u,D,f,v,ic,m,src,closed,ik,jT,jγ,jF,
      θord,law,iu,up,vp,vx,vc,dx,fx,fγ,dom,fun a => ⟨?_,fun va => ⟨k,u,D,f,v,F',ik,iu,up,vp,jF,va⟩⟩⟩
    rintro ⟨k',u',D',f',v',E',ik',iu',pu',pv',jE',va⟩
    have ek := diagram.map_unique_l Z ik' ik
    subst k'
    have eu := (fn0_function_l kp vectors.function).1.2 i u' u iu' iu
    subst u'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu' up
    have ev := kpair_unique_l M Z.1 pv' vp
    have eF := map.1.1.1.2 F E' F' jE' jF
    exact ev ▸ eF ▸ va
  obtain ⟨Θ,D,dD,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (by
    intro i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_,_,_,_,_,_,_,_,_,law,_,_,_,_,vc,_,_,_,_,value⟩ := data i hi
    obtain ⟨a,_,va⟩ := law.function.2.1 v vc
    exact ⟨a,(sat i a).mpr ((value a).mpr va)⟩)
  refine ⟨D,⟨Θ,fn0_of_function_l kp dD⟩,?_,?_⟩
  · intro i a ia
    have hi := dD.input_mem_of_pairMember ia
    obtain ⟨c,X,S,K,k,T',γ',C',R',θ',F',u,E,f,v,ic,m,src,_,ik,_,_,jF,ord,law,_,_,_,_,_,_,_,_,_,value⟩ := data i hi
    have va := (value a).mp ((sat i a).mp (read i a ia))
    have map := diagram.elementary o i k z W _ c X S ik oz ic mW.1 m.1
    exact ⟨ord.mem (law.function.bound_l va).2,c,X,S,ic,m.1.1,
      (rd_entry_transitive_l src.transitive (map.1.1.output_mem_of_pairMember jF) va).2⟩
  · intro i j g a b ij ig ia jb
    have hi := dD.input_mem_of_pairMember ia
    have hj := dD.input_mem_of_pairMember jb
    obtain ⟨c,X,S,K,k,Tᵢ,γᵢ,Cᵢ,Rᵢ,θᵢ,Fᵢ,u,Dᵢ,f,v,ic,m,src,closed,ik,kT,kγ,kF,_,li,iu,pu,pv,vx,vc,
      dx,fx,ff,df,vi⟩ := data i hi
    obtain ⟨d,Y,V,J,l,Tⱼ,γⱼ,Cⱼ,Rⱼ,θⱼ,Fⱼ,u',Dⱼ,h,w,jd,n,dst,_,jl,lT,lγ,lF,_,lj,ju,qu,qw,_,wc,
      dy,hy,fh,dh,wj⟩ := data j hj
    have map := diagram.elementary i j g c X S d Y V ig ic jd m.1 n.1
    have ki := diagram.elementary o i k z W _ c X S ik oz ic mW.1 m.1
    have ljmap := diagram.elementary o j l z W _ d Y V jl oz jd mW.1 n.1
    have va := (vi a).mp ((sat i a).mp (read i a ia))
    have wb := (wj b).mp ((sat j b).mp (read j b jb))
    obtain ⟨t,_,at₀⟩ := map.1.1.2.2 a (rd_entry_transitive_l src.transitive
      (ki.1.1.output_mem_of_pairMember kF) va).2
    obtain ⟨Dfix,sub,f',A',fy,_,jf,fn,lt⟩ := vectors.transport_l Z diagram ic jd m n dst.transitive
      src closed power size ij ig iu ju pu qu fx
    obtain ⟨γ',_,gγ⟩ := map.1.1.2.2 γᵢ (ki.1.1.output_mem_of_pairMember kγ)
    have eγ := ljmap.1.1.1.2 γ γ' γⱼ
      (diagram.comp o i j k g l ik ig jl γ γᵢ γ' kγ gγ) lγ
    have fγ := (map.function_l Z hw src.transitive dst.transitive m n Dfix (eγ ▸ gγ) jf).mp ff
    obtain ⟨v',vy,jv⟩ := map.1.1.2.2 v vx
    have ji := map.natural_l Z hw src.transitive dst.transitive m n src.omega_mem i hi
    have pv' := (Smap_d.kpair_l Z hw src.transitive dst.transitive m n map jv ji jf).mp pv
    have iy := dst.transitive ω dst.omega_mem i hi
    have jy := dst.transitive ω dst.omega_mem j hj
    have vC := lj.admits v' i f' Dᵢ vy iy fy (map.1.1.output_mem_of_pairMember Dfix)
      ⟨pv',hi,fγ,fun b h => (df b).mp h,fun b h h' => (df b).mpr ⟨h,h'⟩⟩
    have lnat := ljmap.natural_l Z hw tr dst.transitive mW n root.omega_mem
    have iT := (ljmap.entry_l Z hw tr dst.transitive mW n (lnat i hi) (lnat j hj) lT).mp
      (diagram.map_bound_l Z ig)
    have cmp := lj.compare w v' i j h f' wc vC iy jy hy fy
      ⟨qw,pv',ij,iT,fun b hb bj a _ c _ ba bc => by
        obtain ⟨s,bs,as⟩ := lt b a ba
        exact (fn0_function_l kp fγ).1.2 b s c bs bc ▸ as⟩
    obtain ⟨F₀,_,jF⟩ := map.1.1.2.2 Fᵢ (ki.1.1.output_mem_of_pairMember kF)
    have eqF := ljmap.1.1.1.2 F F₀ Fⱼ (diagram.comp o i j k g l ik ig jl F Fᵢ F₀ kF jF) lF
    have vt := (map.entry_l Z hw src.transitive dst.transitive m n jv at₀ (eqF ▸ jF)).mp va
    exact ⟨t,at₀,lj.strict w v' b t cmp wb vt⟩

end YesMetaZFC.SetTheory.LargeCardinal
