import YesMetaZFC.Model.Arithmetic.RCA0.ScottDegrees
import YesMetaZFC.Model.Arithmetic.PA.Scott.HenkinConsistency
import YesMetaZFC.Model.Arithmetic.PA.Scott

/-! # 由一个跳跃界定的可数 Scott 集

在零号常量的偶数位存入给定 oracle，奇数位恒取一。一次跳跃能计算见证公理流完备化树的一条路径；
从路径给出的完全理论中只取命名子模型，每个数的标准位均可由完全理论查询。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic PA.Scott
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local_alias "σ" => PA.Scott.lang Nat

/-- 任意给定的 X 都可放进一个可数 Scott 集，其全部实数均可由 X 的同一个跳跃计算。 -/
theorem bounded_scott_m {X J : Nat → Bool} (jump : ∀ i, Jump.jump_d X i ↔ J i=true) :
    ∃ F, Scott_d F ∧ countable_d F ∧ F X ∧ ∀ Y, F Y → Rec_d J (bit_l Y) := by
  let Y := join_l X (fun _ => true)
  let V₀ (i : Nat) := Y (snd_l i)
  have xy : Rec_d X (bit_l Y) := (Prim.bit (X := X)).rec_m.join_m (Prim.pure (primitive_l.const_m 1)).rec_m
  have xv : Rec_d X (bit_l V₀) := ((Prim.bit (X := Y)).comp (.pure .right)).rec_m.trans_m xy
  obtain ⟨p, hp⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m (primitive_l.pow_two_m primitive_l.id_m)
  let f := HenkinStream.stream_l p Y
  let T := tree_nat_m nat_sym f
  obtain_dep ⟨g, hg, eg⟩ := HenkinStream.stream_rec_m p
  have red : Rec_d X (bit_l T) := (tree_stream_rec_m HenkinStream.symbols_m V₀ f hg (eg Y)).trans_m xv
  have pref (l : List Bool) (h : T (bits_code_l l)=true) (k : Nat) : T (bits_code_l (l.take k))=true := by
    simpa only [T, tree_nat_code_m] using tree_prefix_m nat_sym f (by simpa only [T, tree_nat_code_m] using h) k
  have inf (n : Nat) : ∃ l : List Bool, l.length=n ∧ T (bits_code_l l)=true := by
    obtain_dep ⟨l, el, hl⟩ := tree_infinite_m nat_sym f (HenkinStream.consistent_m (congrFun hp) Y) n
    exact ⟨l, el, by simpa only [T, tree_nat_code_m] using hl⟩
  obtain_dep ⟨r, hr, path⟩ := scott_path_below_jump_m jump red pref inf
  obtain_dep ⟨U, ext, con, _, complete, code⟩ := PA.Scott.complete_m nat_sym f (r := r)
    (fun n => by simpa only [T, tree_nat_code_m] using path n)
  obtain ⟨M, model⟩ := model_m nat_sym con
  have H : Theory.Models M (HenkinStream.T_d p Y) := fun θ h => model θ (ext h)
  let W := HenkinStream.witnesses_m H
  let V := (names_l W).structure_m
  let B := base_l.red V
  have hU : Theory.Models V U := ((names_l W).models_iff_m (names_elem_m W) U).mpr model
  have hb : Theory.Models B Logic.Arithmetic.PA.theory_m :=
    fun θ h => (base_l.true_m V θ).mp (hU _ (ext (HenkinStream.pa_mem_m h)))
  have digits (i : Nat) : PA.StdBit.bit_d (A := B) (const_val V 0) i ↔ Y i=true :=
    (HenkinStream.signed_true_m V hb (congrFun hp) Y i).mp (hU _ (ext (HenkinStream.bit_mem_m i)))
  have non : ∃ a : num_l B, ¬Numeral.Std_d a := ⟨const_val V 0, marked_nonstd_m hb digits⟩
  have enum : Function.Surjective (const_val V) := names_surjective_m W
  obtain ⟨hs, hc⟩ := (scott_iff_m (ssy_d B)).mpr ⟨B, hb, ⟨_, enum⟩, non, fun _ => Iff.rfl⟩
  have truth (θ : Sentence σ) : θ.TrueIn V ↔ r (Effective.fm_code nat_sym θ)=true := by
    have eq : U θ ↔ r (Effective.fm_code nat_sym θ)=true := by simpa using code (Effective.fm_code nat_sym θ)
    exact (show θ.TrueIn V ↔ U θ from ⟨fun h => (complete θ).resolve_right (fun neg => hU _ neg h), hU θ⟩).trans eq
  have hx := hs.down_m Y X ⟨const_val V 0, digits⟩ (Prim.join_left_m _ _).rec_m
  refine ⟨ssy_d B, hs, hc, hx, ?_⟩
  rintro Z ⟨a, bits⟩
  obtain ⟨j, rfl⟩ := enum a
  have e : (fun i => r (Effective.fm_code nat_sym (bit_sent p j i))) = Z := by
    funext i; exact Bool.eq_iff_iff.mpr ((truth _).symm.trans ((bit_sent_m V hb p (congrFun hp) j i).trans (bits i)))
  exact e ▸ (query_m r (bit_code_m nat_sym (fun _ => rfl) p j)).trans_m hr

/-- 有上述界的 Scott 集遗漏界实数本身。 -/
theorem omits_bound_m {F : (Nat → Bool) → Prop} {J : Nat → Bool} (hS : Scott_d F)
    (upper : ∀ Y, F Y → Rec_d J (bit_l Y)) : ¬ F J := by
  intro hj
  obtain_dep ⟨Y, hy, _, no⟩ := scott_above_m hS hj
  exact no (upper Y hy)

end YesMetaZFC.Model.Arithmetic.RCA0
