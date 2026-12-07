import YesMetaZFC.Model.SetTheory.Multiverse.ReverseUltrapower
import YesMetaZFC.SetTheory.CountableChain

/-! # 良基幻觉

传递副本的 ω 超幂含有恒等函数类，它超过全部常值自然数类。这个上段
在观察者中是一个实际集合，取前驱封闭，因而内部依赖选择给出下降链。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal Model.SmallGraph
universe u

theorem gh_sg_mirage_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (cM : M.zfc_d w) (hM : Gh_family_d (gh_sg_m hw) M.code) :
    (gh_sg_m hw).observes_d M M cM (fun V K => K.ill_omega_d V.omega) := by
  let B := gh_sg_m hw
  obtain_dep ⟨_,Ms,Mc⟩ := gh_family_code_l M hM
  have MZ := B.models_l cM
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l MZ)
  let V := B.inside_l M cM ω hω
  let J := V.pair_l
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hω Ms
  obtain_dep ⟨K,KZ,_,tr,sm,e,ei,eo,em⟩ := GhTruth.gh_countable_copy_l V MZ Ms Mc
  let Z := ZFC.models_zf_l KZ
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨d,hd⟩ := ZF.exists_omega Z
  obtain_dep ⟨U,hU,tail⟩ := FilterZF.uf_omega_l KZ hd
  obtain_dep ⟨Q,p,hp,key⟩ := gh_nu_copy_l V K Z tr sm d U hU.1
  obtain_dep ⟨f,g,QZ,pe,fc,gi,go,gm,_⟩ := gh_nu_point_l V MZ ns Mc K Q KZ hU hp d
  have wQ : Q.native_l.IsOmega (f d) := by
    let ρ : Env K.native_l 1 := ⟨fun _ => d,fun _ => d⟩
    exact (Formula.satisfies_isOmega_iff (image_env_l f ρ) .newest).mp
      ((pe (Formula.isOmega .newest) (by simp -implicitDefEqProofs) ρ).mp
        ((Formula.satisfies_isOmega_iff ρ .newest).mpr hd))
  have step {n s : K.native_l.Domain} (h : K.native_l.SuccessorOf s n) :
      Q.native_l.SuccessorOf (f s) (f n) := by
    let ρ : Env K.native_l 2 := ⟨fun i => [s,n].get i,fun _ => n⟩
    exact (Formula.satisfies_isSuccessor_iff (image_env_l f ρ) (.bound 0) (.bound 1)).mp
      ((pe (Formula.isSuccessor (.bound 0) (.bound 1)) (by simp -implicitDefEqProofs) ρ).mp
        ((Formula.satisfies_isSuccessor_iff ρ (.bound 0) (.bound 1)).mpr h))
  let incl : K.native_l.Domain → V.model.Domain := Subtype.val
  have inj : Function.Injective incl := fun _ _ h => Subtype.ext h
  have full := smem_full_l J sm tr
  have mem {x y : K.native_l.Domain} := @image_member_l K.native_l V.model incl inj full x y
  have pair (x y t : K.native_l.Domain) :
      K.native_l.PairMember I x y t ↔ V.model.PairMember J x.val y.val t.val :=
    image_entry_iff_l incl inj full (KP.exists_pair (ZF.modelsKP Z)) V.zf.1 x y t
  -- 常值嵌入由商投影和常值函数条件在观察者内分离为集合图。
  let ρ : Env V.model 3 := ⟨fun i => [p,d.val,Q.carrier].get i,fun _ => p⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 4)) (.existsE (.conj
      (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 3))
      (Formula.forallMem (.bound 4) (Formula.orderedPairMem kpair_convention_l .newest (.bound 3) (.bound 1))))) }
  have read x y : φ.denote ρ x y ↔ V.model.mem y Q.carrier ∧ ∃ t, V.model.PairMember J t y p ∧
      ∀ n, V.model.mem n d.val → V.model.PairMember J n x t := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff J,Formula.satisfies_forallMem_iff]
    rfl
  have row (x : K.native_l.Domain) y : φ.denote ρ x.val y ↔ y = (f x).val := by
    constructor
    · intro h
      obtain_dep ⟨hy,t,ty,ct⟩ := (read _ _).mp h
      obtain ⟨s,rfl⟩ := key t y ty
      have h₁ : Nu_const_d I x s := fun n hn => (pair n x s.graph).mpr (ct n.val (mem.mpr hn))
      obtain_dep ⟨r,h₂,rx⟩ := fc x
      have eq := (nu_const_atom_l I hU.1 hU.2.1 h₁ h₂ (R := Eq)).mpr rfl
      exact congrArg Subtype.val ((hp.atoms s r ⟨y,hy⟩ (f x) ty rx).1.mpr eq)
    · rintro rfl
      obtain_dep ⟨s,hs,h⟩ := fc x
      refine (read _ _).mpr ⟨(f x).property,s.graph.val,h,?_⟩
      intro n hn
      obtain ⟨r,hr,rfl⟩ := (full d n).mp hn
      exact (pair r x s.graph).mp (hs r hr)
  obtain_dep ⟨C,_,Cpair⟩ := ZF.exists_setFunctionFromTo_of_denote V.zf J φ ρ
    (source := K.carrier) (target := Q.carrier)
    (fun x hx => ⟨(f ⟨x,hx⟩).val,(row ⟨x,hx⟩ _).mpr rfl⟩)
    (fun x hx y z hy hz => ((row ⟨x,hx⟩ _).mp hy).trans ((row ⟨x,hx⟩ _).mp hz).symm)
    (fun x y _ h => ((read x y).mp h).1)
  have Cread (x : K.native_l.Domain) (y : Q.native_l.Domain) :
      V.model.PairMember J x.val y.val C ↔ y = f x :=
    (Cpair _ _).trans ((and_iff_right x.property).trans ((row x y.val).trans ⟨Subtype.ext,congrArg Subtype.val⟩))
  let Above (x : Q.native_l.Domain) := Q.native_l.mem x (f d) ∧
    ∀ n, K.native_l.mem n d → Q.native_l.mem (f n) x
  let η : Env V.model 5 := ⟨fun i => [C,Q.rel,Q.carrier,d.val,(f d).val].get i,fun _ => C⟩
  let ψ : UnarySchema 5 := {
    code := closedₛ .conj (Formula.orderedPairMem kpair_convention_l .newest (.bound 5) (.bound 2))
      (Formula.forallMem (.bound 4) (Formula.existsMem (.bound 4) (.conj
        (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 3))
        (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 4))))) }
  have raw x : ψ.denote η x ↔ V.model.PairMember J x (f d).val Q.rel ∧
      ∀ n, V.model.mem n d.val → ∃ y, V.model.mem y Q.carrier ∧ V.model.PairMember J n y C ∧
        V.model.PairMember J y x Q.rel := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_orderedPairMem_iff J,
      Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff]
    rfl
  obtain_dep ⟨X,hX⟩ := ZF.separation_exists_d V.zf ψ η Q.carrier
  have above (x : Q.native_l.Domain) : V.model.mem x.val X ↔ Above x := by
    refine (hX _).trans ((and_iff_right x.property).trans ((raw _).trans ?_))
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h n hn
      obtain_dep ⟨y,hy,cy,yx⟩ := h n.val (mem.mpr hn)
      have eq := (Cread n ⟨y,hy⟩).mp cy
      exact eq ▸ (show Q.native_l.mem ⟨y,hy⟩ x from yx)
    · intro h n hn
      obtain ⟨r,hr,rfl⟩ := (full d n).mp hn
      exact ⟨(f r).val,(f r).property,(Cread r _).mpr rfl,h r hr⟩
  -- 恒等函数类在该上段中。每个给定的 n 都用 n 之后的尾段作见证。
  let ρ₀ : Env K.native_l 0 := ⟨Fin.elim0,fun _ => d⟩
  have eq x y : BinarySchema.identityValue.denote ρ₀ x y ↔ x = y :=
    Formula.denote_identityValue_iff Z.1 ρ₀ x y
  obtain_dep ⟨t,it,tread⟩ := ZF.exists_setFunctionFromTo_of_denote Z I BinarySchema.identityValue ρ₀
    (source := d) (target := d) (fun x _ => ⟨x,(eq x x).mpr rfl⟩)
    (fun x _ y s hy hs => ((eq x y).mp hy).symm.trans ((eq x s).mp hs))
    (fun x y hx h => (eq x y).mp h ▸ hx)
  let idn : Nu_rep_m I d := ⟨t,it.1,it.2.1⟩
  obtain_dep ⟨x,hx⟩ := hp.total idn
  have ii n hn : K.native_l.PairMember I n n idn.graph := (tread n n).mpr ⟨hn,(eq n n).mpr rfl⟩
  have seed : Above x := by
    refine ⟨?_,?_⟩
    · obtain_dep ⟨s,hs,ds⟩ := fc d
      exact (hp.atoms idn s x (f d) hx ds).2.mpr
        ⟨d,hU.1.2.1,fun n hn => ⟨n,d,ii n hn,hs n hn,hn⟩⟩
    · intro n hn
      let τ : Env K.native_l 1 := ⟨fun _ => n,fun _ => n⟩
      let χ : UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest}
      obtain_dep ⟨a,ha⟩ := ZF.separation_exists_d Z χ τ d
      have read a₀ : K.native_l.mem a₀ a ↔ K.native_l.mem a₀ d ∧ K.native_l.mem n a₀ := ha a₀
      have la : K.native_l.mem a U := tail a (fun i hi => ((read i).mp hi).1)
        ⟨n,hn,fun i hi ni => (read i).mpr ⟨hi,ni⟩⟩
      obtain_dep ⟨s,hs,ns⟩ := fc n
      exact (hp.atoms s idn (f n) x ns hx).2.mpr ⟨a,la,fun i hi => by
        have ⟨hi,ni⟩ := (read i).mp hi
        exact ⟨n,i,hs i hi,ii i hi,ni⟩⟩
  have pred (x : Q.native_l.Domain) (xx : Above x) :
      ∃ y, Above y ∧ Q.native_l.mem y x := by
    obtain_dep ⟨n,_,nd⟩ := hd.1.1
    let W := ZFC.models_zf_l QZ
    obtain_dep ⟨y,hy,ys⟩ := wQ.exists_predecessor_of_mem_of_nonempty W xx.1 ⟨f n,xx.2 n nd⟩
    refine ⟨y,⟨hy,?_⟩,ys.predecessor_mem⟩
    intro a ad
    obtain_dep ⟨b,ba,bd⟩ := hd.1.2 a ad
    rcases (ys (f b)).mp (xx.2 b bd) with by' | by'
    · exact ((wQ.isOrdinal (ZF.modelsKP W)).mem hy).transitive (f b) by' (f a) (step ba).predecessor_mem
    · exact QZ.1.eq_of_same_members _ _ by' ▸ (step ba).predecessor_mem
  let θ : BinarySchema 1 := {
    code := closedₛ Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2) }
  let σ : Env V.model 1 := ⟨fun _ => Q.rel,fun _ => Q.rel⟩
  obtain_dep ⟨R,_,edge⟩ := ZF.exists_setRelationOn_of_denote V.zf J θ σ X
  have rel a b : V.model.PairMember J a b R ↔ V.model.mem a X ∧ V.model.mem b X ∧
      V.model.PairMember J b a Q.rel := by
    refine (edge a b).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    exact readₛ Formula.satisfies_orderedPairMem_iff J ..
  have sub : V.model.MemberSubset X Q.carrier := fun a h => ((hX a).mp h).1
  obtain ⟨l,chain⟩ := ZFC.dc_l J MZ hω X R x.val ((above x).mpr seed) (fun a ha => by
    obtain_dep ⟨y,hy,ya⟩ := pred ⟨a,sub a ha⟩ ((above ⟨a,sub a ha⟩).mp ha)
    have yX := (above y).mpr hy
    exact ⟨y.val,yX,(rel a y.val).mpr ⟨ha,yX,ya⟩⟩)
  refine_pack ⟨ω,hω,Q,gh_sg_reads_l hw M M Q (e ∘ g) (ei.comp gi) (eo.comp go)
    (fun x y => (gm x y).trans (em _ _)),f d,wQ,l,chain.1.mono_target_l J sub,?_,?_⟩
  · intro i y iy
    have hy := chain.1.output_mem_of_pairMember iy
    exact ((above ⟨y,sub y hy⟩).mp hy).1
  · intro i j x y step ix jy
    exact ((rel x y).mp (chain.2.2 i j x y step ix jy)).2.2

end YesMetaZFC.SetTheory.Multiverse
