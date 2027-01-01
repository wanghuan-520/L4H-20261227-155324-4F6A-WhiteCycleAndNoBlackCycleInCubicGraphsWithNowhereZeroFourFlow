-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib

/- The algebraic and closure steps of the exterior path argument.
   The finite ten-port calculation and graph decomposition are separate. -/
namespace PairOrbit

variable {K I : Type} [AddCommGroup K]

/-- All completions of the same port sums differ by one constant.
    For a cyclic successor the orbit premise holds at any starting index. -/
theorem translate {s : I → I} {u v : I → K} (origin : I)
    (tour : ∀ j, ∃ t : ℕ, s^[t] origin = j)
    (same : ∀ i, u (s i) - u i = v (s i) - v i) :
    ∃ a : K, ∀ j, u j = v j + a := by
  refine ⟨u origin - v origin, fun j => ?_⟩
  obtain ⟨t,rfl⟩ := tour j
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rw [sub_eq_iff_eq_add.mp (same (s^[t] origin)), ih, ← add_assoc, sub_add_cancel]

/-- A unique value at i is precisely what permits deletion of i
    by translating a potential on a cycle. -/
theorem singleton_iff {s : I → I} (i : I)
    (tour : ∀ j, ∃ t : ℕ, s^[t] i = j) (p : I → K) :
    (∀ j, j ≠ i → p j ≠ p i) ↔
    ∃ u : I → K, (∀ j, u (s j) - u j = p (s j) - p j) ∧
      u i = 0 ∧ ∀ j, j ≠ i → u j ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun j => p j - p i, fun j => by simp only [sub_sub_sub_cancel_right], sub_self _, fun j hj => sub_ne_zero.mpr (h j hj)⟩
  · rintro ⟨u, hs, hi, nz⟩ j hj he
    obtain ⟨a, ha⟩ := translate i tour hs
    apply nz j hj
    rw [ha, he, ← ha, hi]

/-- In the Klein group the two colors distinct from zero and d are interchanged. -/
theorem switch_colors (d x : Fin 2 × Fin 2) (hd : d ≠ 0) (hx : x ≠ 0) (hne : x ≠ d) :
    x + d ≠ 0 ∧ x + d ≠ d ∧ x + d ≠ x ∧ x + d + d = x := by
  revert d x
  decide

/- One choice of exterior paths supplies every subfamily in the same round.
    Witness denotes an exterior assignment. A challenge specifies the color pair,
    and a response is one pairing of the eligible ports. -/
variable {Word Challenge Matching Move : Type}
def survive (safe : Word → Prop) (allowed : Word → Challenge → Matching → Prop)
    (toggle : Word → Challenge → Matching → Move → Word) : ℕ → Word → Prop
  | 0, w => safe w
  | t+1, w => survive safe allowed toggle t w ∧
      ∀ d, ∃ m, allowed w d m ∧ ∀ a, survive safe allowed toggle t (toggle w d m a)

theorem all_layers {safe represented : Word → Prop}
    {allowed : Word → Challenge → Matching → Prop}
    {toggle : Word → Challenge → Matching → Move → Word}
    (noDeletion : ∀ w, represented w → safe w)
    (switches : ∀ w, represented w → ∀ d,
      ∃ m, allowed w d m ∧ ∀ a, represented (toggle w d m a))
    (t : ℕ) {w : Word} (hw : represented w) :
    survive safe allowed toggle t w := by
  induction t generalizing w with
  | zero => exact noDeletion w hw
  | succ t ih =>
    refine ⟨ih hw, fun d => ?_⟩
    obtain ⟨m,hm,ha⟩ := switches w hw d
    exact ⟨m,hm,fun a => ih (ha a)⟩

end PairOrbit

#print axioms PairOrbit.translate
#print axioms PairOrbit.singleton_iff
#print axioms PairOrbit.switch_colors
#print axioms PairOrbit.all_layers
