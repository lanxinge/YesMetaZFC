import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.SetTheory.Collapse.RelationEnumerationRank
import YesMetaZFC.Model.Forcing.Extension.WeakOperations
import YesMetaZFC.Model.Forcing.External.ZFCBase

/-! # 实际弱扩张的有界代表关系秩 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

/-- 在同一实际解释扩张中，以旧序数为界，给旧载体上的内部良基关系赋秩。 -/
theorem il_weak_rank_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X)
    (enum : ∀ X, ∃ μ L, M.IsOrdinal μ ∧ M.IsSetFunctionFromTo (kp_pair_l kp) L μ X ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) L μ X)
    (wf : _root_.WellFounded M.mem) {Q R z b C : M.Domain} (O : Cond_order_d M Q R z)
    {U : M.Domain → Prop} (gen : Generic_d M Q R z U) (hb : U b) :
    let N := il_weak_names_l kp wf Q
    let E := ext_structure_l N U
    ∀ (e : M.Domain → E.Domain), (∀ a, (e a).val = ground_map_l M wf a) →
    (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) →
    ∀ {S : E.Domain}, Wf_rel_d (M := E) (e C) S →
    ∃ (ν : M.Domain) (F : E.Domain), M.IsOrdinal ν ∧ Fn0_d (M := E) (e C) (e ν) F ∧
      ∀ i j x y, Rd_entry_d x i F → Rd_entry_d y j F →
        Rd_entry_d x y S → E.mem i j := by
  intro N E e emap full S well
  let K := ground_setlike_l M
  have empty : ∃ t, Name_d M Q t := by
    obtain_dep ⟨t,ht⟩ := KP.exists_empty kp
    exact ⟨t,name_empty_l M (KP.exists_pair kp) Q t ht⟩
  have ext : Extensional E := ext_extensional_l N U
  have memwf : _root_.WellFounded E.mem := ext_wf_l N U
  have inj : Function.Injective e := fun {a b} ab => ground_map_injective_l M wf kp.1
    ((emap a).symm.trans ((congrArg Subtype.val ab).trans (emap b)))
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have ord {α} (h : M.IsOrdinal α) : E.IsOrdinal (e α) :=
    image_ordinal_l e inj full kp.1 (ext_foundation_l N U) h
  have value x : Ext_l N U x ↔ ∃ t, Val_d M Q U t x := ext_iff_l M wf K Q empty U x
  have pair a b : ∃ c, Pair_d E c a b := val_pair_l kp wf K empty gen a b
  have union (a : E.Domain) := val_union_l kp sep wf K empty gen a
  have sepE : Sep_schema_d E := val_separation_l kp sep wf K empty O gen
  have insert (a p : E.Domain) : ∃ A, ∀ x, E.mem x A ↔ E.mem x a ∨ x = p := by
    obtain_dep ⟨s,hs⟩ := pair p p
    obtain_dep ⟨w,hw⟩ := pair a s
    obtain_dep ⟨A,hA⟩ := union w
    refine ⟨A,fun x => (hA x).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,hy,hx⟩
      rcases (hw y).mp hy with rfl | rfl
      · exact .inl hx
      · exact .inr (((hs x).mp hx).elim id id)
    · rintro (hx | rfl)
      · exact ⟨a,(hw a).mpr (.inl rfl),hx⟩
      · exact ⟨s,(hw s).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩
  obtain_dep ⟨ν,τ,J,oJ,jv,sl⟩ := check_subset_enum_name_l kp sep power enum wf (A := C) O gen hb
  let J' : E.Domain := ⟨J,(value J).mpr ⟨τ,jv⟩⟩
  have slice (Y : E.Domain) (sub : E.MemberSubset Y (e C)) :
      ∃ i, E.mem i (e ν) ∧ ∀ x, E.mem x (e C) → (Rd_entry_d i x J' ↔ E.mem x Y) := by
    have low y (hy : y ∈ Y.val) : y ∈ ground_map_l M wf C := by
      have h := sub ⟨y,ext_transitive_l N U Y.property hy⟩ hy
      exact emap C ▸ h
    obtain_dep ⟨i,hi,read⟩ := sl Y.val ((value Y.val).mp Y.property) low
    refine ⟨e i,mem.mpr hi,fun x hx => ?_⟩
    obtain ⟨a,_,rfl⟩ := (full C x).mp hx
    obtain_dep ⟨w,c⟩ := (kp_pair_l kp).total i a
    have cp : KPair_d E (e w) (e i) (e a) := image_kpair_l e full c
    refine ⟨?_,?_⟩
    · rintro ⟨v,hv,hm⟩
      have h := kpair_unique_l E ext cp hv
      have m : (e w).val ∈ J := h.symm ▸ hm
      show (e a).val ∈ Y.val
      rw [emap a]
      exact (read a w c).mp (emap w ▸ m)
    · intro m
      have h : ground_map_l M wf a ∈ Y.val := emap a ▸ m
      refine ⟨e w,cp,?_⟩
      change (e w).val ∈ J
      rw [emap w]
      exact (read a w c).mpr h
  obtain_dep ⟨μ,L,oL,fn,onto⟩ := enum C
  have fn₀ := fn0_of_function_l kp fn
  have read a b F : Rd_entry_d (M := E) (e a) (e b) (e F) ↔ Rd_entry_d a b F :=
    (image_entry_iff_l e inj full (KP.exists_pair kp) ext a b F).symm
  have fn' : Fn0_d (M := E) (e μ) (e C) (e L) := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := (full L p).mp hp
      obtain_dep ⟨i,hi,x,hx,c⟩ := fn₀.1 v hv
      exact ⟨e i,mem.mpr hi,e x,mem.mpr hx,image_kpair_l e full c⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := (full μ i).mp hi
      obtain_dep ⟨x,hx,e⟩ := fn₀.2.1 j hj
      exact ⟨_,mem.mpr hx,(read j x L).mpr e⟩
    · intro i hi x hx y hy ix iy
      obtain ⟨j,hj,rfl⟩ := (full μ i).mp hi
      obtain ⟨a,ha,rfl⟩ := (full C x).mp hx
      obtain ⟨b,hb,rfl⟩ := (full C y).mp hy
      exact congrArg e (fn₀.2.2 j hj a ha b hb ((read j a L).mp ix) ((read j b L).mp iy))
  have onto' (x : E.Domain) (hx : E.mem x (e C)) : ∃ i, E.mem i (e μ) ∧ Rd_entry_d i x (e L) := by
    obtain ⟨a,ha,rfl⟩ := (full C x).mp hx
    obtain_dep ⟨i,hi,ia⟩ := onto a ha
    exact ⟨e i,mem.mpr hi,(read i a L).mpr ia⟩
  obtain_dep ⟨A,hA⟩ := KP.exists_insert kp C C
  have dom x : E.mem x (e A) ↔ E.mem x (e C) ∨ x = e C := by
    rw [full A x, full C x]
    constructor
    · rintro ⟨a,ha,e⟩
      exact ((hA a).mp ha).elim (fun h => .inl ⟨a,h,e⟩) (fun h => .inr (e.symm.trans (congrArg _ h)))
    · rintro (⟨a,ha,rfl⟩ | rfl)
      · exact ⟨a,(hA a).mpr (.inl ha),rfl⟩
      · exact ⟨C,(hA C).mpr (.inr rfl),rfl⟩
  let φ : Delta0BinarySchema 0 := {code := .mem 1 0,delta0 := Formula.IsDelta0.mem ..}
  obtain_dep ⟨D,hD⟩ := rw_rel_exists_l kp φ ⟨Fin.elim0,fun _ => ν⟩ ν
  have rel i j : Rd_entry_d (M := E) i j (e D) ↔ E.mem i (e ν) ∧ E.mem j (e ν) ∧ E.mem i j := by
    constructor
    · rintro ⟨p,hp,m⟩
      obtain ⟨q,hq,rfl⟩ := (full D p).mp m
      obtain_dep ⟨a,ha,b,hb,c,h⟩ := (hD q).mp hq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l E hp (image_kpair_l e full c)
      exact ⟨mem.mpr ha,mem.mpr hb,mem.mpr h⟩
    · rintro ⟨hi,hj,ij⟩
      obtain ⟨a,ha,rfl⟩ := (full ν i).mp hi
      obtain ⟨b,hb,rfl⟩ := (full ν j).mp hj
      exact (read a b D).mpr ((hD.entry_l kp).mpr ⟨ha,hb,mem.mp ij⟩)
  have product X Y : ∃ P, E.IsCartesianProduct (kpair_interpretation_l E ext pair) (e P) (e X) (e Y) := by
    obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp X Y
    refine ⟨P,fun p => ?_⟩
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := (full P p).mp hp
      obtain_dep ⟨i,hi,x,hx,c⟩ := (hP q).mp hq
      exact ⟨e i,mem.mpr hi,e x,mem.mpr hx,image_kpair_l e full c⟩
    · rintro ⟨i,hi,x,hx,c⟩
      obtain ⟨j,hj,rfl⟩ := (full X i).mp hi
      obtain ⟨a,ha,rfl⟩ := (full Y x).mp hx
      obtain_dep ⟨q,hq⟩ := (kp_pair_l kp).total j a
      exact (full P p).mpr ⟨q,(hP q).mpr ⟨j,hj,a,ha,hq⟩,kpair_unique_l E ext (image_kpair_l e full hq) c⟩
  obtain_dep ⟨P,prod⟩ := product ν A
  obtain_dep ⟨P',H,ep,hP'⟩ := il_weak_ground_power_l kp sep power wf O gen hb P
  have ee : P' = e P := Subtype.ext (ep.trans (emap P).symm)
  obtain_dep ⟨F,ff,total,unique,down⟩ := wf_enum_rank_l ext memwf pair sepE union insert well (ord oJ) (ord oL) fn' onto'
    dom (fun h => KP.mem_irrefl_d kp C (mem.mp h)) rel prod (ee ▸ hP') slice
  -- 反转移除图的有效行，得到实际的秩函数图。
  obtain_dep ⟨P,prod⟩ := product C ν
  let I := kpair_interpretation_l E ext pair
  let ρ : Env E 1 := ⟨fun _ => F,fun _ => F⟩
  let ψ : BinarySchema 1 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  have sat x i : ψ.denote ρ x i ↔ Rd_entry_d i x F := readₛ rd_entry0_sat_l ext ((ρ.push x).push i) ..
  obtain_dep ⟨G,hG⟩ := sepE (UnarySchema.relationMember kpair_convention_l ψ) ρ (e P)
  have code p : E.mem p G ↔ ∃ x, E.mem x (e C) ∧ ∃ i, E.mem i (e ν) ∧ KPair_d E p x i ∧ Rd_entry_d i x F := by
    rw [hG p,prod p,Formula.satisfies_relationMember_iff I ψ ρ p]
    constructor
    · rintro ⟨⟨x,hx,i,hi,c⟩,a,j,q,h⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l E c q
      exact_pack ⟨x,hx,i,hi,c,(sat x i).mp h⟩
    · rintro ⟨x,hx,i,hi,c,h⟩
      exact ⟨⟨x,hx,i,hi,c⟩,x,i,c,(sat x i).mpr h⟩
  have entry x i : Rd_entry_d x i G ↔ E.mem x (e C) ∧ E.mem i (e ν) ∧ Rd_entry_d i x F := by
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨a,ha,j,hj,q,h⟩ := (code p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l E c q
      exact ⟨ha,hj,h⟩
    · rintro ⟨hx,hi,h⟩
      obtain_dep ⟨p,c⟩ := I.total x i
      exact ⟨p,c,(code p).mpr ⟨x,hx,i,hi,c,h⟩⟩
  refine ⟨ν,G,oJ,⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    exact (prod p).mp ((hG p).mp hp).1
  · intro x hx
    obtain_dep ⟨i,hi,ix⟩ := total x hx
    exact ⟨i,hi,(entry x i).mpr ⟨hx,hi,ix⟩⟩
  · intro x hx i _ j _ xi xj
    exact unique i j x hx ((entry x i).mp xi).2.2 ((entry x j).mp xj).2.2
  · intro i j x y xi yj xy
    obtain_dep ⟨hx,_,ix⟩ := (entry x i).mp xi
    obtain_dep ⟨hy,_,jy⟩ := (entry y j).mp yj
    exact down i j x y hx hy ix jy xy

/-- 真实商泛型中的代表下降关系外部良基；下降秩来自同一实际扩张。 -/
theorem id_weak_precipitous_rel_wf_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    (wf : _root_.WellFounded M.mem) {ω D J Q R b X T C : M.Domain}
    (hw : M.IsOmega ω) (ideal : Id_ideal_d D J) (prec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R Q) (pos : Id_pos_carrier_d D J Q)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U) (hb : U b)
    (well : Wf_rel_d X T) (pool : ∀ f, M.mem f C → Fn0_d D X f) :
    _root_.WellFounded (fun (g f : {f // M.mem f C}) =>
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f.val ∧ Rd_entry_d x z g.val ∧ Rd_entry_d z y T) := by
  obtain_dep ⟨e,S,emap,full,read,sw⟩ := id_weak_bounded_wf_l kp sep power enum wf hw ideal prec O pos order gen hb well pool
  obtain_dep ⟨ν,F,_,rank,down⟩ := il_weak_rank_l kp sep power enum wf O gen hb e emap full sw
  let N := il_weak_names_l kp wf Q
  let E := ext_structure_l N U
  let r (g f : {f // M.mem f C}) :=
    ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f.val ∧ Rd_entry_d x z g.val ∧ Rd_entry_d z y T
  have inC (f : {f // M.mem f C}) : E.mem (e f.val) (e C) := (full C (e f.val)).mpr ⟨f.val,f.property,rfl⟩
  have acc (i : E.Domain) : ∀ f : {f // M.mem f C}, Rd_entry_d (e f.val) i F → Acc r f := by
    induction i using (ext_wf_l N U).induction with
    | h i ih =>
      intro f fi
      refine .intro f fun g gf => ?_
      obtain_dep ⟨j,_,gj⟩ := rank.2.1 (e g.val) (inC g)
      have sgf := (read g.val f.val).mpr ⟨g.property,f.property,gf⟩
      exact ih j (down j i (e g.val) (e f.val) gj fi sgf) g gj
  refine ⟨fun f => ?_⟩
  obtain_dep ⟨i,_,fi⟩ := rank.2.1 (e f.val) (inC f)
  exact acc i f fi

end YesMetaZFC.SetTheory.Ideal
