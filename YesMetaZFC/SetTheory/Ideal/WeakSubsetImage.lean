import YesMetaZFC.SetTheory.Ideal.WeakExtensionImage
import YesMetaZFC.Model.Forcing.Check.BoundedName
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 同一滤子下旧集合的全部子集回到小扩张 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M N : Structure.{u}}

/-- 任意小扩张名称值的子集，都可用原名称支撑上的力迫表拉回。
    支撑的底域是地面集合，表的真值则在同一个实际大泛型中检验。 -/
theorem il_weak_named_subset_down_l (kp : M.Models KP) (kn : N.Models KP)
    (sepn : Sep_schema_d N)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem)
    (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    (subsets : ∀ A S, N.MemberSubset S (j A) → ∃ T, j T = S)
    {B R z : M.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N (j B) (j R) (j z)) (g : Generic_d N (j B) (j R) (j z) G)
    {s : M.Domain} {t : N.Domain} {X Y : SG_set.{u}}
    (base : Val_d M B (G ∘ j) s X) (val : Val_d N (j B) G t Y)
    (sub : ∀ y, y ∈ Y → y ∈ X) : ∃ u, Val_d M B (G ∘ j) u Y := by
  have named : Name_d M B s := base.elim fun _ h => h.1.1
  obtain_dep ⟨S,sS,hS⟩ := named
  obtain ⟨P,hP⟩ := KP.kprod_exists_l kp S B
  have im := image_product_l j ji jf (hEM := kp.1) (hPM := KP.exists_pair kp)
    (hEN := kn.1) (hPN := KP.exists_pair kn) hP
  let ρ : Env N 4 := ⟨fun i => [j B,j R,j z,t].get i,fun _ => t⟩
  let φ : UnarySchema 4 := {code := closedₛ .existsE (.existsE
    (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
      (mem_force_m (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1) (.bound 6)))) }
  have sat p : φ.denote ρ p ↔ ∃ a r, KPair_d N p a r ∧ Mem_force_d N (j B) (j R) (j z) r a t := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l kn.1,mem_force_sat_l N kn.1]
    rfl
  obtain ⟨A,hA⟩ := sepn φ ρ (j P)
  obtain ⟨D,eD⟩ := subsets P A (fun p hp => ((hA p).mp hp).1)
  have bounded : M.MemberSubset D P := (image_subset_iff_l j ji jf).mp (eD.symm ▸ fun p hp => ((hA p).mp hp).1)
  have entry a r (aS : M.mem a S) (rB : M.mem r B) :
      Entry_d M a r D ↔ Mem_force_d N (j B) (j R) (j z) (j r) (j a) t := by
    rw [image_entry_iff_l j ji jf (KP.exists_pair kp) kn.1 a r D,eD]
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨a',r',c',f⟩ := (sat p).mp ((hA p).mp hp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l N c c'
      exact f
    · intro f
      obtain ⟨p,c⟩ := (kp_pair_l kn).total (j a) (j r)
      have pP := (im p).mpr ⟨j a,(image_member_l j ji jf).mpr aS,j r,(image_member_l j ji jf).mpr rB,c⟩
      exact ⟨p,c,(hA p).mpr ⟨pP,(sat p).mpr ⟨j a,j r,c,f⟩⟩⟩
  have nD : Name_d M B D := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) hS (fun p hp => by
    obtain_dep ⟨a,aS,r,rB,c⟩ := (hP p).mp (bounded p hp)
    exact ⟨a,r,c,aS,rB⟩)
  obtain_dep ⟨Z,dZ,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B (G ∘ j) nD
  have eq : Z = Y := SG_set.ext fun y => by
    constructor
    · intro hy
      obtain_dep ⟨a,r,⟨p,c,hp⟩,hr,ay⟩ := (val_mem_l M dZ).mp hy
      obtain_dep ⟨a',aS,r',rB,c'⟩ := (hP p).mp (bounded p hp)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
      exact (val_mem_forcing_l O kn sepn g (weak_val_image_l kp kn.1 wf wn j ji jf ay) val).mp
        ⟨j r,hr,(entry a r aS rB).mp ⟨p,c,hp⟩⟩
    · intro hy
      obtain_dep ⟨a,r,⟨p,c,hp⟩,_,ay⟩ := (val_mem_l M base).mp (sub y hy)
      obtain_dep ⟨a',r',c',aS,_⟩ := hS s sS p hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
      obtain_dep ⟨q,hq,f⟩ := (val_mem_forcing_l O kn sepn g
        (weak_val_image_l kp kn.1 wf wn j ji jf ay) val).mpr hy
      obtain_dep ⟨r₀,rB,rq⟩ := (jf B q).mp (g.proper q hq).1
      have hr₀ : G (j r₀) := rq.symm ▸ hq
      exact (val_mem_l M dZ).mpr ⟨a,r₀,(entry a r₀ aS rB).mpr (rq.symm ▸ f),hr₀,ay⟩
  exact ⟨D,eq ▸ dZ⟩

/-- 两个实际扩张在所有小扩张的集合上有相同子集。 -/
theorem il_weak_named_subset_extension_l (kp : M.Models KP) (kn : N.Models KP)
    (sepn : Sep_schema_d N)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem)
    (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    (subsets : ∀ A S, N.MemberSubset S (j A) → ∃ T, j T = S)
    {B R z : M.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N (j B) (j R) (j z)) (g : Generic_d N (j B) (j R) (j z) G) :
    let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
    let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
    ∀ (a : E.Domain) (X : F.Domain), (∀ y, y ∈ X.val → y ∈ a.val) → ∃ Y : E.Domain, Y.val = X.val := by
  intro E F a X sub
  have empty {L : Structure.{u}} (k : L.Models KP) (P : L.Domain) : ∃ t, Name_d L P t := by
    obtain ⟨z,hz⟩ := KP.exists_empty k
    exact ⟨z,name_empty_l L (KP.exists_pair k) P z hz⟩
  let aeval := ext_iff_l M wf (ground_setlike_l M) B (empty kp B) (G ∘ j)
  let xeval := ext_iff_l N wn (ground_setlike_l N) (j B) (empty kn (j B)) G
  obtain ⟨s,sa⟩ := (aeval a.val).mp a.property
  obtain ⟨t,tx⟩ := (xeval X.val).mp X.property
  obtain ⟨r,rx⟩ := il_weak_named_subset_down_l kp kn sepn wf wn j ji jf subsets O g sa tx sub
  exact ⟨⟨X.val,(aeval X.val).mpr ⟨r,rx⟩⟩,rfl⟩

end YesMetaZFC.SetTheory.Ideal
