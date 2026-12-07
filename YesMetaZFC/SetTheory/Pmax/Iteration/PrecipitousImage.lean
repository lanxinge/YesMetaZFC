import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 理想分割与分支在满成员像上的绝对性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {L : Structure.{u}} {K : Structure.{v}} (src : Extensional L)
  (pair : ∀ a b, ∃ p, Pair_d L p a b) (ext : Extensional K)
variable (e : L.Domain → K.Domain) (ei : Function.Injective e)
  (full : ∀ a y, K.mem y (e a) ↔ ∃ x, L.mem x a ∧ e x = y)
include src pair ext ei full

omit src pair ext in
private theorem il_pos_image_l (k j a : L.Domain) :
    Id_pos_d (e k) (e j) (e a) ↔ Id_pos_d k j a :=
  and_congr (image_subset_iff_l e ei full) (not_congr (image_member_l e ei full))

omit src pair ext in
private theorem il_partition_image_l {k j p : L.Domain}
    (pow : K.IsPowerSetOf (e p) (e k)) (s w : L.Domain) :
    Id_part_d (e k) (e j) (e s) (e w) ↔ Id_part_d k j s w := by
  have pos := il_pos_image_l e ei full k j
  have mem {a b : L.Domain} : K.mem (e a) (e b) ↔ L.mem a b := image_member_l e ei full
  have sub {a b : L.Domain} : K.MemberSubset (e a) (e b) ↔ L.MemberSubset a b := image_subset_iff_l e ei full
  have lift {A : K.Domain} (h : Id_pos_d (e k) (e j) A) : ∃ a, e a = A :=
    ((full p A).mp ((pow A).mpr h.1)).imp fun _ => And.right
  constructor
  · rintro ⟨hs,parts,disj,maximal⟩
    refine ⟨(pos s).mp hs,fun a aw => (and_congr (pos a) sub).mp (parts (e a) (mem.mpr aw)),?_,?_⟩
    · rintro a aw b bw ⟨c,hc,ca,cb⟩
      exact ei (disj (e a) (mem.mpr aw) (e b) (mem.mpr bw) ⟨e c,(pos c).mpr hc,sub.mpr ca,sub.mpr cb⟩)
    · intro b hb bs
      obtain_dep ⟨A,C,aw,hc,ca,cb⟩ := maximal (e b) ((pos b).mpr hb) (sub.mpr bs)
      obtain ⟨a,aw',rfl⟩ := (full w A).mp aw
      obtain ⟨c,rfl⟩ := lift hc
      exact_pack ⟨a,c,aw',(pos c).mp hc,sub.mp ca,sub.mp cb⟩
  · rintro ⟨hs,parts,disj,maximal⟩
    refine ⟨(pos s).mpr hs,?_,?_,?_⟩
    · intro A aw
      obtain ⟨a,aw',rfl⟩ := (full w A).mp aw
      exact (and_congr (pos a) sub).mpr (parts a aw')
    · rintro A aw B bw ⟨C,hc,ca,cb⟩
      obtain ⟨a,aw',rfl⟩ := (full w A).mp aw
      obtain ⟨b,bw',rfl⟩ := (full w B).mp bw
      obtain ⟨c,rfl⟩ := lift hc
      exact congrArg e (disj a aw' b bw' ⟨c,(pos c).mp hc,sub.mp ca,sub.mp cb⟩)
    · intro B hb bs
      obtain ⟨b,rfl⟩ := lift hb
      obtain_dep ⟨a,c,aw,hc,ca,cb⟩ := maximal b ((pos b).mp hb) (sub.mp bs)
      exact_pack ⟨e a,e c,mem.mpr aw,(pos c).mpr hc,sub.mpr ca,sub.mpr cb⟩

/-- 两类实际图共用的全域性和单值性。 -/
private noncomputable def Il_omega_graph_d {N : Structure} (w F : N.Domain) : Prop :=
  (∀ p, N.mem p F → ∃ n A, N.mem n w ∧ KPair_d N p n A) ∧
  (∀ n, N.mem n w → ∃ A, Rd_entry_d n A F) ∧
  ∀ n A B, Rd_entry_d n A F → Rd_entry_d n B F → A = B

omit pair in
private theorem il_kpair_pull_l {p : L.Domain} {x y : K.Domain} (h : KPair_d K (e p) x y) :
    ∃ a b, KPair_d L p a b ∧ e a = x ∧ e b = y := by
  have code := h
  obtain_dep ⟨_,t,_,xy,st⟩ := code
  obtain ⟨q,_,rfl⟩ := (full p t).mp ((st t).mpr (.inr rfl))
  obtain ⟨a,_,rfl⟩ := (full q x).mp ((xy x).mpr (.inl rfl))
  obtain ⟨b,_,rfl⟩ := (full q y).mp ((xy y).mpr (.inr rfl))
  let ρ : Env L 3 := ⟨Fin.cases p (Fin.cases a (fun _ => b)),fun _ => p⟩
  exact ⟨a,b,(kpair0_sat_l src ρ (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l e ei full (kpair0_delta_l ..) ρ).mpr
      ((kpair0_sat_l ext (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr h)),rfl,rfl⟩

omit pair in
private theorem il_entry_pull_l {D : L.Domain} {x y : K.Domain} (h : Entry_d K x y (e D)) :
    ∃ a b, Entry_d L a b D ∧ e a = x ∧ e b = y := by
  obtain_dep ⟨p,pr,pD⟩ := h
  obtain ⟨q,qD,rfl⟩ := (full D p).mp pD
  obtain_dep ⟨a,b,qr,ea,eb⟩ := il_kpair_pull_l src ext e ei full pr
  exact ⟨a,b,⟨q,qr,qD⟩,ea,eb⟩

omit pair in
private theorem il_successor_image_l {a b : L.Domain} : L.SuccessorOf a b ↔ K.SuccessorOf (e a) (e b) := by
  let ρ : Env L 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  exact (KP.succ0_sat_l src ρ (.bound 0) (.bound 1)).symm.trans
    ((delta0_image_l e ei full (KP.succ0_delta_l ..) ρ).trans
      (KP.succ0_sat_l ext (image_env_l e ρ) (.bound 0) (.bound 1)))

private theorem il_omega_graph_image_l (w F : L.Domain) :
    Il_omega_graph_d (e w) (e F) ↔ Il_omega_graph_d w F := by
  have entry := image_entry_iff_l e ei full pair ext
  constructor
  · rintro ⟨rows,total,one⟩
    refine ⟨?_,?_,fun n A B na nb => ei (one (e n) (e A) (e B) ((entry n A F).mp na) ((entry n B F).mp nb))⟩
    · intro p hp
      obtain_dep ⟨n,A,nw,pair⟩ := rows (e p) ((image_member_l e ei full).mpr hp)
      obtain_dep ⟨n',A',pp,rfl,rfl⟩ := il_kpair_pull_l src ext e ei full pair
      exact ⟨n',A',(image_member_l e ei full).mp nw,pp⟩
    · intro n nw
      obtain_dep ⟨A,na⟩ := total (e n) ((image_member_l e ei full).mpr nw)
      obtain_dep ⟨n',A',na',en,_⟩ := il_entry_pull_l src ext e ei full na
      exact ⟨A',ei en ▸ na'⟩
  · rintro ⟨rows,total,one⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨p',hp',rfl⟩ := (full F p).mp hp
      obtain_dep ⟨n,A,nw,pair⟩ := rows p' hp'
      exact ⟨e n,e A,(image_member_l e ei full).mpr nw,image_kpair_l e full pair⟩
    · intro n nw
      obtain ⟨n',nw',rfl⟩ := (full w n).mp nw
      obtain_dep ⟨a,na⟩ := total n' nw'
      exact ⟨e a,(entry n' a F).mp na⟩
    · intro n A B na nb
      obtain_dep ⟨i,a,ia,rfl,rfl⟩ := il_entry_pull_l src ext e ei full na
      obtain_dep ⟨j,b,jb,ij,rfl⟩ := il_entry_pull_l src ext e ei full nb
      exact congrArg e (one i a b ia (ei ij ▸ jb))

private theorem il_part_seq_image_l {w k j p : L.Domain} (pow : K.IsPowerSetOf (e p) (e k)) (s F : L.Domain) :
    Id_part_seq_d (e w) (e k) (e j) (e s) (e F) ↔ Id_part_seq_d w k j s F := by
  have entry := image_entry_iff_l e ei full pair ext
  have pos := il_pos_image_l e ei full k j s
  have graph := il_omega_graph_image_l src pair ext e ei full w F
  constructor
  · rintro ⟨hs,rows,total,one,part,refine'⟩
    obtain_dep ⟨a,b,c⟩ := graph.mp ⟨rows,total,one⟩
    refine_pack ⟨pos.mp hs,a,b,c,?_,?_⟩
    · intro n A nw na
      exact (il_partition_image_l e ei full pow s A).mp
        (part (e n) (e A) ((image_member_l e ei full).mpr nw) ((entry n A F).mp na))
    · intro n m A B x nw sn na mb xb
      obtain_dep ⟨y,ya,xy⟩ := refine' (e n) (e m) (e A) (e B) (e x)
        ((image_member_l e ei full).mpr nw) ((il_successor_image_l src ext e ei full).mp sn)
        ((entry n A F).mp na) ((entry m B F).mp mb) ((image_member_l e ei full).mpr xb)
      obtain ⟨y',ya',rfl⟩ := (full A y).mp ya
      exact ⟨y',ya',(image_subset_iff_l e ei full).mp xy⟩
  · rintro ⟨hs,rows,total,one,part,refine'⟩
    obtain_dep ⟨a,b,c⟩ := graph.mpr ⟨rows,total,one⟩
    refine_pack ⟨pos.mpr hs,a,b,c,?_,?_⟩
    · intro n A nw na
      obtain_dep ⟨i,a,ia,rfl,rfl⟩ := il_entry_pull_l src ext e ei full na
      exact (il_partition_image_l e ei full pow s a).mpr (part i a ((image_member_l e ei full).mp nw) ia)
    · intro n m A B x nw sn na mb xb
      obtain_dep ⟨i,a,ia,rfl,rfl⟩ := il_entry_pull_l src ext e ei full na
      obtain_dep ⟨j,b,jb,rfl,rfl⟩ := il_entry_pull_l src ext e ei full mb
      obtain ⟨x',xb',rfl⟩ := (full b x).mp xb
      obtain_dep ⟨y,ya,xy⟩ := refine' i j a b x' ((image_member_l e ei full).mp nw)
        ((il_successor_image_l src ext e ei full).mpr sn) ia jb xb'
      exact ⟨e y,(image_member_l e ei full).mpr ya,(image_subset_iff_l e ei full).mpr xy⟩

private theorem il_part_branch_image_l {w F B : L.Domain} (ne : ∃ n, L.mem n w) :
    Id_part_branch_d (e w) (e F) (e B) ↔ Id_part_branch_d w F B := by
  have entry := image_entry_iff_l e ei full pair ext
  have graph := il_omega_graph_image_l src pair ext e ei full w B
  constructor
  · rintro ⟨rows,total,one,sel,inc,x,meet⟩
    obtain_dep ⟨a,b,c⟩ := graph.mp ⟨rows,total,one⟩
    refine_pack ⟨a,b,c,?_,?_,?_⟩
    · intro n W A nw nW nA
      exact (image_member_l e ei full).mp (sel (e n) (e W) (e A) ((image_member_l e ei full).mpr nw)
        ((entry n W F).mp nW) ((entry n A B).mp nA))
    · intro n m A C nw sn nA mC
      exact (image_subset_iff_l e ei full).mp (inc (e n) (e m) (e A) (e C) ((image_member_l e ei full).mpr nw)
        ((il_successor_image_l src ext e ei full).mp sn) ((entry n A B).mp nA) ((entry m C B).mp mC))
    · obtain_dep ⟨n,nw⟩ := ne
      obtain_dep ⟨A,nA⟩ := b n nw
      obtain ⟨y,_,rfl⟩ := (full A x).mp (meet (e n) (e A) ((image_member_l e ei full).mpr nw) ((entry n A B).mp nA))
      exact ⟨y,fun i C iw iC => (image_member_l e ei full).mp
        (meet (e i) (e C) ((image_member_l e ei full).mpr iw) ((entry i C B).mp iC))⟩
  · rintro ⟨rows,total,one,sel,inc,x,meet⟩
    obtain_dep ⟨a,b,c⟩ := graph.mpr ⟨rows,total,one⟩
    refine_pack ⟨a,b,c,?_,?_,e x,?_⟩
    · intro n W A nw nW nA
      obtain_dep ⟨i,w',iw,rfl,rfl⟩ := il_entry_pull_l src ext e ei full nW
      obtain_dep ⟨j,a,ja,ji,rfl⟩ := il_entry_pull_l src ext e ei full nA
      exact (image_member_l e ei full).mpr (sel i w' a ((image_member_l e ei full).mp nw) iw (ei ji ▸ ja))
    · intro n m A C nw sn nA mC
      obtain_dep ⟨i,a,ia,rfl,rfl⟩ := il_entry_pull_l src ext e ei full nA
      obtain_dep ⟨j,c,jc,rfl,rfl⟩ := il_entry_pull_l src ext e ei full mC
      exact (image_subset_iff_l e ei full).mpr (inc i j a c ((image_member_l e ei full).mp nw)
        ((il_successor_image_l src ext e ei full).mpr sn) ia jc)
    · intro i C iw iC
      obtain_dep ⟨j,c,jc,rfl,rfl⟩ := il_entry_pull_l src ext e ei full iC
      exact (image_member_l e ei full).mpr (meet j c ((image_member_l e ei full).mp iw) jc)

/-- 转移分割判据。两个量词方向各自产生实际分割列或实际分支的原像。 -/
theorem il_precipitous_image_l {w k j p : L.Domain} {d : K.Domain}
    (hw : L.IsOmega w) (pow : K.IsPowerSetOf (e p) (e k))
    (bound : K.MemberSubset (e p) d)
    (closed : ∀ W, K.MemberSubset W (e p) → K.mem W d)
    (sequences : ∀ F, Fn0_d (e w) d F → ∃ f, e f = F) :
    Id_precipitous_d w k j ↔ Id_precipitous_d (e w) (e k) (e j) := by
  have ⟨n,_,nw⟩ := hw.1.1
  have branch F B := il_part_branch_image_l src pair ext e ei full (w := w) (F := F) (B := B) ⟨n,nw⟩
  constructor
  · intro small S F h
    obtain ⟨s,_,rfl⟩ := (full p S).mp ((pow S).mpr h.1.1)
    have fn : Fn0_d (e w) d F := by
      have bound i W (iw : K.mem i (e w)) (iW : Rd_entry_d i W F) : K.mem W d :=
        closed W (fun A aw => (pow A).mpr ((h.2.2.2.2.1 i W iw iW).2.1 A aw).1.1)
      refine ⟨?_,?_,fun i _ A _ B _ => h.2.2.2.1 i A B⟩
      · intro p hp
        obtain_dep ⟨i,W,iw,pw⟩ := h.2.1 p hp
        exact ⟨i,iw,W,bound i W iw ⟨p,pw,hp⟩,pw⟩
      · intro i iw
        obtain_dep ⟨W,iW⟩ := h.2.2.1 i iw
        exact ⟨W,bound i W iw iW,iW⟩
    obtain ⟨f,rfl⟩ := sequences F fn
    obtain_dep ⟨b,hb⟩ := small s f ((il_part_seq_image_l src pair ext e ei full pow s f).mp h)
    exact ⟨e b,(branch f b).mpr hb⟩
  · intro large s f h
    have H := (il_part_seq_image_l src pair ext e ei full pow s f).mpr h
    obtain_dep ⟨B,hB⟩ := large (e s) (e f) H
    have fn : Fn0_d (e w) d B := by
      have bound i A (iw : K.mem i (e w)) (iA : Rd_entry_d i A B) : K.mem A d := by
        obtain_dep ⟨W,iW⟩ := H.2.2.1 i iw
        have pos := ((H.2.2.2.2.1 i W iw iW).2.1 A (hB.2.2.2.1 i W A iw iW iA)).1
        exact bound A ((pow A).mpr pos.1)
      refine ⟨?_,?_,fun i _ A _ B _ => hB.2.2.1 i A B⟩
      · intro p hp
        obtain_dep ⟨i,A,iw,pa⟩ := hB.1 p hp
        exact ⟨i,iw,A,bound i A iw ⟨p,pa,hp⟩,pa⟩
      · intro i iw
        obtain_dep ⟨A,iA⟩ := hB.2.1 i iw
        exact ⟨A,bound i A iw iA,iA⟩
    obtain ⟨b,rfl⟩ := sequences B fn
    exact ⟨b,(branch f b).mp hB⟩

end YesMetaZFC.SetTheory.Pmax
