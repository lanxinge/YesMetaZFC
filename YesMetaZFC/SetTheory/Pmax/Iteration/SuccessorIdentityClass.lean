import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorNormalize
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationApplication
import YesMetaZFC.SetTheory.Ideal.QuotientOrder

/-! # 良基实际后继中的坐标恒等类及滤子读值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 归一坐标中的源子集迹等于该子集本身。 -/
theorem il_identity_trace_l {c X R κ D u B A : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (cut : ∀ x, M.mem x D ↔ Rd_entry_d x κ R)
    (coord : ∀ x y, Rd_entry_d x y u ↔ M.mem x D ∧ x = y)
    (bX : M.mem B X) (κX : M.mem κ X) (sub : M.MemberSubset B κ)
    (trace : Rt_trace_d I D u R B A) : A = B := by
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro iA
    obtain_dep ⟨_,j,ij,jb⟩ := (trace i).mp iA
    have e := ((coord i j).mp ij).2
    exact ((src.2 i B).mp (e.symm ▸ jb)).2.2
  · intro ib
    have iX := tr B bX i ib
    have iD := (cut i).mpr ((src.2 i κ).mpr ⟨iX,κX,sub i ib⟩)
    exact (trace i).mpr ⟨iD,i,(coord i i).mpr ⟨iD,rfl⟩,(src.2 i B).mpr ⟨iX,bX,ib⟩⟩

/-- 给定真实后继的恒等类采用实际商投影，再沿原换码送入指定末模型。
    正规性识别其全部前驱，因而传递目标中的实际恒等类就是原临界序数。 -/
theorem il_succ_critical_read_l {ω c X R κ J H b Y S j₀ : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (dst : Smem_d I b Y S)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y) (κX : M.mem κ X) (jX : M.mem J X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (wf : WellFounded M.mem) (lim : M.IsLimitOrdinal κ) (bounded : Id_bounded_d κ J)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κX⟩ ⟨J,jX⟩)
    (succ : Il_succ_d I ω c X R κ J H b Y S j₀) :
    M.mem κ Y ∧ (∀ i, M.mem i κ → Rd_entry_d i i j₀) ∧
      (∀ ζ, Rd_entry_d κ ζ j₀ → M.mem κ ζ) ∧
      (∀ B, M.mem B H → M.mem B X ∧ M.MemberSubset B κ) ∧
      ∀ B B', M.mem B X → M.MemberSubset B κ → Rd_entry_d B B' j₀ →
        (M.mem B H ↔ M.mem κ B') := by
  obtain_dep ⟨q,D,u,Q,U,c',F,p,C,T,j,ν,cut,coord,gen,power,_,bij,rename,comp⟩ :=
    il_succ_normalize_l Z hw src.1 κX kp th un succ
  obtain_dep ⟨f,domain,_,source,ultra,trace,family,model,elem,rows⟩ := power
  have ext : Rf_ext_d I X R := fun x hx y hy e => congrArg Subtype.val
    (kp.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun s => e s.val s.property))
  let d : (smdl_structure_l I (R := R) src.1.2.1).Domain := ⟨κ,κX⟩
  have uF := rc_coordinate_l Z hw src.1 ext th d f domain family
  obtain_dep ⟨v,vC,uv⟩ := model.map.projection.2.2 u uF
  obtain_dep ⟨a,aY,va⟩ := bij.1.1.2.2 v vC
  have subH {h} (hH : M.mem h H) : M.MemberSubset h κ := by
    have hX := gen.2.1 h hH
    have hQ := (gen.2.2.2.1 h hH).1
    have sub := ((gen.2.2.1 h hX).mp hQ).1
    intro i ih
    have iX := trX h hX i ih
    exact ((src.2 i κ).mp (sub i iX ((src.2 i h).mpr ⟨iX,hX,ih⟩))).2.2
  have read_trace {B} (bX : M.mem B X) (sub : M.MemberSubset B κ) : Rt_trace_d I D u R B B := by
    intro i
    constructor
    · intro ib
      have iX := trX B bX i ib
      have iD := (cut i).mpr ((src.2 i κ).mpr ⟨iX,κX,sub i ib⟩)
      exact ⟨iD,i,(coord i i).mpr ⟨iD,rfl⟩,(src.2 i B).mpr ⟨iX,bX,ib⟩⟩
    · rintro ⟨_,r,ir,rb⟩
      have eq := ((coord i r).mp ir).2
      exact ((src.2 i B).mp (eq.symm ▸ rb)).2.2
  have filter (B : M.Domain) : M.mem B U ↔ M.mem B H := by
    constructor
    · intro bU
      obtain_dep ⟨A,aH,hit⟩ := (trace B).mp bU
      have e := il_identity_trace_l Z src trX cut coord (gen.2.1 A aH) κX (subH aH) hit
      exact e.symm ▸ aH
    · intro bH
      exact (trace B).mpr ⟨B,bH,read_trace (gen.2.1 B bH) (subH bH)⟩
  have member B B' (bX : M.mem B X) (sub : M.MemberSubset B κ) (h : Rd_entry_d B B' j₀) :
      M.mem B H ↔ M.mem a B' := by
    obtain_dep ⟨w,bw,wB'⟩ := (comp.2 B B').mp h
    obtain_dep ⟨_,g,gF,const,gw⟩ := (rows B w).mp bw
    have rel : Rp_rel_d I X U R u g ↔ M.mem B U := by
      constructor
      · rintro ⟨A,aU,holds⟩
        refine ultra.upward A B aU ((source B).mpr ⟨B,bX,read_trace bX sub⟩) ?_
        intro i iA
        obtain_dep ⟨x,xX,y,yX,ix,iy,xy⟩ := holds i iA
        have eq := ((coord i x).mp ix).2
        have yy := (fn0_function_l k (model.map.functions g gF)).1.2 i y B iy (const i (ultra.base.bounds A aU i iA))
        exact ((src.2 i B).mp (eq.symm ▸ yy ▸ xy)).2.2
      · intro bU
        refine ⟨B,bU,fun i ib => ?_⟩
        have iD := ultra.base.bounds B bU i ib
        have iX := trX B bX i ib
        exact_pack ⟨i,iX,B,bX,(coord i i).mpr ⟨iD,rfl⟩,const i iD,(src.2 i B).mpr ⟨iX,bX,ib⟩⟩
    exact (filter B).symm.trans (rel.symm.trans
      ((model.relation u g v w uv gw).symm.trans
        ((rename.relation_l I Z hw model.code dst.1 va wB').trans
          ((dst.2 a B').trans ⟨fun h => h.2.2,fun h =>
            ⟨aY,rename.1.1.output_mem_of_pairMember wB',h⟩⟩))))
  let L := smdl_structure_l I (R := R) src.1.2.1
  have mem (r s : L.Domain) := smem_member_l I src.1 src.2 r s
  have cutκ i : M.mem i D ↔ M.mem i κ := (cut i).trans
    ((src.2 i κ).trans ⟨fun h => h.2.2,fun h => ⟨trX κ κX i h,κX,h⟩⟩)
  have eD := Z.1.eq_of_same_members D κ cutκ
  have κU : M.mem κ U := eD ▸ ultra.base.top
  obtain_dep ⟨Q₀,R₀,_,_,pos,ord,gen'⟩ := il_pos_generic_read_l Z src.1 kp κX jX gen
  have map := (succ.arrow_l Z).2
  have lower i i' (iκ : M.mem i κ) (ii' : Rd_entry_d i i' j₀) : M.mem i' a := by
    let i₀ : L.Domain := ⟨i,trX κ κX i iκ⟩
    obtain_dep ⟨h,h_i⟩ := KP.exists_successor kp i₀
    have succH : M.SuccessorOf h.val i :=
      image_successor_l (hEN := Z.1) (M := L) Subtype.val (fun _ _ e => Subtype.ext e)
        (smem_full_l I src trX) kp.1 h_i
    have lh : M.mem h.val κ := by
      obtain_dep ⟨s,sκ,is⟩ := lim.2.2 i iκ
      have oh := KP.successor_isOrdinal k (lim.1.mem iκ) succH
      exact ordinal_down_l k oh lim.1 (fun x xh => ((succH x).mp xh).elim
        (fun xi => (lim.1.mem sκ).transitive i is x xi)
        (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ is)) sκ
    obtain_dep ⟨A,diff⟩ := KP.difference_exists_d kp h d
    have aSpec x : M.mem x A.val ↔ M.mem x D ∧ ¬ M.mem x h.val := by
      constructor
      · intro xA
        let x₀ : L.Domain := ⟨x,trX A.val A.property x xA⟩
        obtain ⟨xκ,xh⟩ := (diff x₀).mp ((mem x₀ A).mpr xA)
        exact ⟨(cutκ x).mpr ((mem x₀ d).mp xκ),fun xx => xh ((mem x₀ h).mpr xx)⟩
      · rintro ⟨xD,no⟩
        have xκ := (cutκ x).mp xD
        let x₀ : L.Domain := ⟨x,trX κ κX x xκ⟩
        exact (mem x₀ A).mp ((diff x₀).mpr ⟨(mem x₀ d).mpr xκ,fun xx => no ((mem x₀ h).mp xx)⟩)
    have hQ := (source h.val).mpr ⟨h.val,h.property,read_trace h.property (lim.1.transitive h.val lh)⟩
    have aQ := (source A.val).mpr ⟨A.val,A.property,
      read_trace A.property (fun x xA => (cutκ x).mp ((aSpec x).mp xA).1)⟩
    have hU : ¬ M.mem h.val U := fun hu => by
      have hH := (filter h.val).mp hu
      have hh := (gen.2.2.2.1 h.val hH).1
      exact ((gen.2.2.1 h.val h.property).mp hh).2
        ((src.2 h.val J).mpr ⟨h.property,jX,bounded h.val lh⟩)
    have aU := (ultra.decides h.val A.val hQ aQ aSpec).resolve_left hU
    obtain_dep ⟨r,ir,ri'⟩ := (comp.2 i i').mp ii'
    obtain_dep ⟨_,g,gF,const,gr⟩ := (rows i r).mp ir
    have vlt : Rp_rel_d I X U R g u := by
      refine ⟨A.val,aU,fun x xa => ?_⟩
      obtain_dep ⟨xD,no⟩ := (aSpec x).mp xa
      have xκ := (cutκ x).mp xD
      have ix : M.mem i x := by
        rcases lim.1.wellOrder.linear.compare i iκ x xκ with eq | ix | xi
        · exact (no ((succH x).mpr (.inr (fun r => (eq r).symm)))).elim
        · exact ix
        · exact (no ((succH x).mpr (.inl xi))).elim
      have xX := trX κ κX x xκ
      exact_pack ⟨i,i₀.property,x,xX,const x xD,(coord x x).mpr ⟨xD,rfl⟩,(src.2 i x).mpr ⟨i₀.property,xX,ix⟩⟩
    exact ((dst.2 i' a).mp ((rename.relation_l I Z hw model.code dst.1 ri' va).mp
      ((model.relation g u r v gr uv).mpr vlt))).2.2
  suffices upper : ∀ a', M.mem a' a → ∃ i, M.mem i κ ∧ Rd_entry_d i a' j₀ by
    obtain_dep ⟨ζ,_,kζ⟩ := map.1.1.2.2 κ κX
    have av := (member κ ζ κX (fun _ h => h) kζ).mp ((filter κ).mp κU)
    have ordζ := Smap_d.ordinal_l Z hw trX trY src dst map kζ lim.1
    have oa := ordζ.mem av
    have fix i : M.mem i κ → ∀ i', Rd_entry_d i i' j₀ → i = i' := by
      induction i using wf.induction with
      | h i ih =>
        intro iκ i' ii'
        have ia := lower i i' iκ ii'
        apply Z.1.eq_of_same_members
        intro t
        constructor
        · intro ti
          have tκ := lim.1.transitive i iκ t ti
          obtain_dep ⟨t',_,tt'⟩ := map.1.1.2.2 t (trX κ κX t tκ)
          exact (ih t ti tκ t' tt').symm ▸ (Smap_d.member_l I Z hw src dst map tt' ii').mp ti
        · intro ti'
          obtain_dep ⟨t₀,tκ,tt⟩ := upper t (oa.transitive i' ia t ti')
          have ti := (Smap_d.member_l I Z hw src dst map tt ii').mpr ti'
          exact ih t₀ ti tκ t tt ▸ ti
    have eq := Z.1.eq_of_same_members κ a fun t => by
      constructor
      · intro tκ
        obtain_dep ⟨t',_,tt'⟩ := map.1.1.2.2 t (trX κ κX t tκ)
        exact (fix t tκ t' tt').symm ▸ lower t t' tκ tt'
      · intro ta
        obtain_dep ⟨t₀,tκ,tt⟩ := upper t ta
        exact fix t₀ tκ t tt ▸ tκ
    refine ⟨eq.symm ▸ aY,fun i iκ => ?_,fun ζ kζ => eq.symm ▸
      (member κ ζ κX (fun _ h => h) kζ).mp ((filter κ).mp κU),
      fun B bH => ⟨gen.2.1 B bH,subH bH⟩,fun B B' bX sub bb => eq.symm ▸ member B B' bX sub bb⟩
    obtain_dep ⟨i',_,ii'⟩ := map.1.1.2.2 i (trX κ κX i iκ)
    exact (fix i iκ i' ii').symm ▸ ii'
  intro a' a'a
  have a'Y : M.mem a' Y := trY a aY a' a'a
  obtain_dep ⟨r,rC,ra'⟩ := bij.2 a' a'Y
  obtain_dep ⟨g,gr⟩ := (model.map.range r).mp rC
  have gF := model.map.projection.input_mem_of_pairMember gr
  have rv : Rd_entry_d r v T := (rename.relation_l I Z hw model.code dst.1 ra' va).mpr
    ((dst.2 a' a).mpr ⟨a'Y,aY,a'a⟩)
  obtain_dep ⟨A,aU,reg⟩ := (model.relation g u r v gr uv).mp rv
  have aH := (filter A).mp aU
  let A₀ : L.Domain := ⟨A,gen.2.1 A aH⟩
  obtain_dep ⟨_,W,g₀,gf,chart⟩ := ((rc_family_native_l I src.1.2.1 kp.1 d f).mp family g).mp gF
  let φ : Delta0BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
  let ρ : Env L 1 := ⟨fun _ => g₀,fun _ => A₀⟩
  have sat i x : (S1_binary.of_delta0 φ).schema.denote ρ i x ↔ Rd_entry_d i x g₀ :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ rd_entry0_sat_l kp.1 ..)
  have reads (i x : L.Domain) (iA : L.mem i A₀) (ix : Rd_entry_d i x g₀) :
      Rd_entry_d i.val x.val g ∧ M.mem x.val i.val := by
    have ii := (coord i.val i.val).mpr ⟨ultra.base.bounds A aU i.val ((mem i A₀).mp iA),rfl⟩
    have ig := (chart i.val i x ii).mpr ix
    obtain_dep ⟨s,sX,t,tX,is,it,st⟩ := reg i.val ((mem i A₀).mp iA)
    have xx := (fn0_function_l k (model.map.functions g gF)).1.2 i.val s x.val is ig
    have ei := ((coord i.val t).mp it).2
    exact ⟨ig,((src.2 x.val i.val).mp (xx ▸ ei.symm ▸ st)).2.2⟩
  obtain_dep ⟨f₀,ff,edge⟩ := s1_function_l kp (.of_delta0 φ) ρ A₀ d (by
    intro i ii
    exact (gf.2.1 i ((mem i d).mpr (subH aH i.val ((mem i A₀).mp ii)))).imp fun x h => (sat i x).mpr h.2)
    (fun i _ x y hx hy => (fn0_function_l kp gf).1.2 i x y ((sat i x).mp hx) ((sat i y).mp hy))
    (fun i hi x h => (mem x d).mpr (lim.1.transitive i.val (subH aH i.val ((mem i A₀).mp hi))
      x.val (reads i x hi ((sat i x).mp h)).2))
  obtain_dep ⟨i,B,iκ,bH,bA,constant⟩ := id_generic_normal_kp_l kp normal pos ord gen' aH ff (by
    intro x y xA xy
    exact (mem y x).mpr (reads x y xA ((sat x y).mp ((edge x y).mp xy).2)).2)
  obtain_dep ⟨r',_,ir'⟩ := elem.1.1.2.2 i.val i.property
  obtain_dep ⟨_,h,hF,hconst,hr'⟩ := (rows i.val r').mp ir'
  have bU := (filter B.val).mpr bH
  have equiv : Rp_eq_d X U g h := by
    refine ⟨B.val,bU,fun s hs => ?_⟩
    let s₀ : L.Domain := ⟨s,trX B.val B.property s hs⟩
    have hsB := (mem s₀ B).mpr hs
    have hsA := bA s₀ hsB
    have sg := (reads s₀ i hsA ((sat s₀ i).mp ((edge s₀ i).mp (constant s₀ hsB)).2)).1
    exact ⟨i.val,i.property,sg,hconst s (ultra.base.bounds B.val bU s hs)⟩
  have eq := (rp_kernel_l I Z.1 ultra.base model.map gr hr').mpr equiv
  exact ⟨i.val,(mem i d).mp iκ,(comp.2 i.val a').mpr ⟨r',ir',eq ▸ ra'⟩⟩

end YesMetaZFC.SetTheory.Pmax
