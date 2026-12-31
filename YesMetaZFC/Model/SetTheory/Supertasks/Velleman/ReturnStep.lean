import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.FiniteFill

/-! # 一次回到指定的自由前缀，只多读一个远处的连续区间 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Hotel

/-- 固定 b 和 σ 后准备各尺度的长度及余地。 -/
structure Design_l (b σ K W R : Plan) : Prop where
  cover : ∀ m x, x < m → Gone_l σ (K m) x
  bound : ∀ m x, Gone_l σ (K m) x → x < R m
  high : ∀ m, m ≤ K m ∧ m ≤ R m ∧ m < W m
  room : ∀ m t, W m ≤ t → K m+2 ≤ b t

structure Ready_l (b : Plan) (m : Nat) (f : Plan) (n : Nat) : Prop where
  full : Full_l f
  ok : Sound_l b f n
  before : ∀ i, Gone_l f n i → i < m
  extra : ∃ k, Pieces_l (Gone_l f n) k ∧ ∀ t, n < t → k+1 ≤ b t

defₛ Stop_l (σ : Plan) (k w u : Nat) : Bits :=
  fun i => Gone_l σ k i ∨ Block_l (u-w) w i

variable {b σ τ K W R f : Plan} {m n k u : Nat}

theoremₛ design_l (esc : Escapes_l b) (p : Full_l σ) (times : ∀ m, m ≤ τ m) :
    ∃ K W R, Design_l b σ K W R ∧ ∀ m, ∃ i, K m+W m = τ i := by
  obtain ⟨k,early⟩ := Classical.axiomOfChoice (bounds_l p)
  let K m := k m + m
  obtain ⟨r,upper⟩ := Classical.axiomOfChoice fun m => finite_bound_l σ (K m)
  obtain ⟨s,room⟩ := Classical.axiomOfChoice fun m => esc (K m+2)
  let L m := K m + s m + m + 1
  let W m := τ (L m) - K m
  refine ⟨K,W,fun m => r m+m,⟨?_,?_,?_,?_⟩,?_⟩
  · intro m x l
    exact early m _ (Nat.le_add_right _ _) x (Nat.le_of_lt l)
  · rintro m x ⟨i,l,rfl⟩
    exact Nat.lt_of_lt_of_le (upper m i l) (Nat.le_add_right _ _)
  · intro m
    have h := times (L m)
    have a : m ≤ K m := Nat.le_add_left _ _
    unfold W L at *
    omega
  · intro m t l
    apply room m
    have h := times (L m)
    unfold W L at l
    unfold L at h
    omega
  intro m
  have h := times (L m)
  refine ⟨L m,?_⟩
  unfold W L
  unfold L at h
  omega

theoremₛ Ready_l.length_l (r : Ready_l b m f n) : n ≤ m := by
  have w := gone_count_l r.full.1 (n := n) (b := m) (fun i l => r.before _ ⟨i,l,rfl⟩)
  have count := tally_compl_l (Gone_l f n) m
  omega

theoremₛ Ready_l.empty_l (pos : ∀ t, 1 ≤ b (t+1)) (m : Nat) : Ready_l b m id 0 := by
  refine ⟨⟨fun _ _ h => h,fun j => ⟨j,rfl⟩⟩,fun t _ => Within_l.identity_l pos t,
    fun i v => ?_,0,empty_pieces_l _ _,fun t l => ?_⟩
  · obtain ⟨_,h,_⟩ := v
    omega
  cases t with
  | zero => omega
  | succ t => exact pos _

theoremₛ Design_l.stop_size_l (d : Design_l b σ K W R)
    (p : Function.Injective σ) (v : R m+W m ≤ u) :
    (∀ x, Stop_l σ (K m) (W m) u x → x < u) ∧
      tally_l (Stop_l σ (K m) (W m) u) u = K m+W m := by
  have apart x (l : Gone_l σ (K m) x) : ¬ Block_l (u-W m) (W m) x := by
    have hi := d.bound m _ l
    intro a
    have := a.1
    omega
  constructor
  · rintro x (l | ⟨_,e⟩)
    · have := d.bound m _ l; omega
    omega
  unfold Stop_l
  rw [tally_disjoint_l apart,tally_block_l (by omega)]
  have a i (l : i < K m) : σ i < u := by
    have := d.bound m _ ⟨i,l,rfl⟩
    omega
  rw [gone_count_l p a]

theoremₛ Ready_l.extend_l (r : Ready_l b m f n) (d : Design_l b σ K W R)
    (p : Function.Injective σ) (v : R m+W m ≤ u) :
    ∃ g, Ready_l b u g (K m+W m) ∧ Agrees_l f g n ∧ n < K m+W m ∧
      Gone_l g (K m+W m) = Stop_l σ (K m) (W m) u := by
  obtain ⟨mk,mr,mw⟩ := d.high m
  have nm := r.length_l
  have low x (yes : Gone_l f n x) : x < u-W m := by
    have a := r.before _ yes
    omega
  obtain ⟨h,q,e,added⟩ := append_block_l r.full low (W m)
  obtain ⟨endQ,size⟩ := d.stop_size_l p v
  have sub x (yes : Gone_l h (n+W m) x) : Stop_l σ (K m) (W m) u x := by
    rw [added _ (Nat.le_refl _)] at yes
    exact yes.elim (fun a => Or.inl (d.cover m _ (r.before _ a))) Or.inr
  obtain ⟨g,full,eq,finish⟩ := fill_part_l q endQ size sub (by omega)
  have same := e.trans_l eq (Nat.le_add_right n (W m))
  have start : Pieces_l (Gone_l g (n+W m)) (n+1) := by
    rw [eq.set_l (Nat.le_refl _),added _ (Nat.le_refl _)]
    exact (card_pieces_l r.full.1 n).join_l (one_block_l _ _)
  have later t (a : n+W m ≤ t) (l : t ≤ K m+W m) : Pieces_l (Gone_l g t) (K m+1) :=
    (loss_persists_l start full.1 a).weaken_l (by omega)
  refine ⟨g,⟨full,?_,fun x yes => endQ _ (finish ▸ yes),
    K m+1,later _ (by omega) (Nat.le_refl _),fun t l => d.room m t (by omega)⟩,
    same,by omega,finish⟩
  intro t l
  rcases Nat.le_total t n with early|early
  · rw [same.set_l early]
    exact r.ok _ early
  by_cases a : n+W m ≤ t
  · exact (later t a l).weaken_l (Nat.le_trans (Nat.le_succ _) (d.room m t (by omega)))
  rcases Nat.eq_or_lt_of_le early with rfl|strict
  · rw [same.set_l (Nat.le_refl _)]
    exact r.ok _ (Nat.le_refl _)
  obtain ⟨k,hp,reserve⟩ := r.extra
  have earlySet : Gone_l g t =
      fun i => Gone_l f n i ∨ Block_l (u-W m) (t-n) i := by
    rw [eq.set_l (by omega : t ≤ n+W m)]
    have y := added (t-n) (by omega)
    rw [show n+(t-n) = t by omega] at y
    exact y
  rw [earlySet]
  exact (hp.join_l (one_block_l _ _)).weaken_l (reserve _ strict)

end YesMetaZFC.SetTheory.Supertasks.Velleman
