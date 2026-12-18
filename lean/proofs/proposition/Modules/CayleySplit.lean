import Mathlib

namespace CayleySplit

def Avoid (w : List ℕ) : Prop :=
  ∀ a b c : ℕ, c < a → a < b → ¬ [a,b,c].Sublist w

theorem avoid_sublist {u v : List ℕ} (hv : Avoid v) (h : u.Sublist v) : Avoid u := by
  intro a b c hca hab hbad
  exact hv a b c hca hab (hbad.trans h)

theorem cross_append {u v : List ℕ} (hu : Avoid u) (hv : Avoid v)
    (hsep : ∀ a ∈ u, ∀ b ∈ v, a ≤ b) :
    Avoid (u ++ v) := by
  intro a b c hca hab hbad
  obtain ⟨xs,ys,he,hxs,hys⟩ := List.sublist_append_iff.mp hbad
  cases xs with
  | nil =>
    simp only [List.nil_append] at he
    subst ys
    exact hv a b c hca hab hys
  | cons x xs =>
    have ha : x = a := by
      have h := congrArg List.head? he
      simpa using h.symm
    subst x
    have ha' : a ∈ u := hxs.mem (by simp)
    have htail : [b,c] = xs ++ ys := List.cons.inj he |>.2
    cases xs with
    | nil =>
      simp only [List.nil_append] at htail
      subst ys
      exact (not_lt_of_ge (hsep a ha' c (hys.mem (by simp)))) hca
    | cons y xs =>
      have hb : y = b := by
        have h := congrArg List.head? htail
        simpa using h.symm
      subst y
      have htail' : [c] = xs ++ ys := List.cons.inj htail |>.2
      cases xs with
      | nil =>
        simp only [List.nil_append] at htail'
        subst ys
        exact (not_lt_of_ge (hsep a ha' c (hys.mem (by simp)))) hca
      | cons z zs =>
        have hc : z = c := by
          have h := congrArg List.head? htail'
          simpa using h.symm
        subst z
        have he' : zs ++ ys = [] := (List.cons.inj htail').2.symm
        have hz : zs = [] := (List.append_eq_nil_iff.mp he').1
        subst zs
        exact hu a b c hca hab hxs

theorem avoid_max_cons {v : List ℕ} {M : ℕ} (hv : Avoid v) (hM : ∀ x ∈ v, x ≤ M) :
    Avoid (M :: v) := by
  intro a b c hca hab hbad
  rcases List.sublist_cons_iff.mp hbad with h | ⟨r,hr,hs⟩
  · exact hv a b c hca hab h
  · have ha : a = M := (List.cons.inj hr).1
    have hr' : r = [b,c] := (List.cons.inj hr).2.symm
    subst r
    exact (not_lt_of_ge (hM b (hs.mem (by simp)))) (ha ▸ hab)

theorem avoid_split {u v : List ℕ} {M : ℕ}
    (hpre : ∀ a ∈ u, a < M) (hpost : ∀ b ∈ v, b ≤ M) :
    Avoid (u ++ M :: v) ↔ Avoid u ∧ Avoid v ∧ (∀ a ∈ u, ∀ b ∈ v, a ≤ b) := by
  constructor
  · intro h
    refine ⟨avoid_sublist h (List.sublist_append_left _ _), ?_, ?_⟩
    · exact avoid_sublist h ((List.Sublist.cons M (List.Sublist.refl v)).trans (List.sublist_append_right _ _))
    · intro a ha b hb
      by_contra! hlt
      have hau : [a].Sublist u := List.singleton_sublist.mpr ha
      have hbv : [b].Sublist v := List.singleton_sublist.mpr hb
      exact h a M b hlt (hpre a ha) (hau.append (hbv.cons₂ M))
  · rintro ⟨hu,hv,hsep⟩
    apply cross_append hu (avoid_max_cons hv hpost)
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hpre a ha).le
    · exact hsep a ha b hb


def Covers (k : ℕ) (w : List ℕ) : Prop := ∀ a : ℕ, a ∈ w ↔ a < k

theorem interval_split {u v : List ℕ} {M U V W : ℕ}
    (hall : Covers (M+1) (u ++ M :: v))
    (hpre : ∀ a ∈ u, a < M) (hpost : ∀ b ∈ v, b ≤ M)
    (hsep : ∀ a ∈ u, ∀ b ∈ v, a ≤ b)
    (hU : U ∈ u) (hUmax : ∀ x ∈ u, x ≤ U)
    (hV : V ∈ v) (hVmin : ∀ x ∈ v, V ≤ x)
    (hW : W ∈ v) (hWmax : ∀ x ∈ v, x ≤ W) :
    Covers (U+1) u ∧
    (∀ x : ℕ, x ∈ v ↔ V ≤ x ∧ x ≤ W) ∧
    (V = U ∨ V = U+1) ∧ (W = M ∨ W+1 = M) := by
  have hUM := hpre U hU
  have hVW := hWmax V hV
  have hWM := hpost W hW
  have hUV := hsep U hU V hV
  have hmem (a : ℕ) (ha : a < M) : a ∈ u ∨ a ∈ v := by
    have ha' := (hall a).2 (by omega)
    simp only [List.mem_append, List.mem_cons] at ha'
    rcases ha' with h | h | h
    · exact Or.inl h
    · omega
    · exact Or.inr h
  have huv : Covers (U+1) u := by
    intro a
    constructor
    · intro h
      have := hUmax a h
      omega
    · intro h
      by_cases hEq : a = U
      · simpa [hEq] using hU
      · rcases hmem a (by omega) with hu | hv
        · exact hu
        · have := hVmin a hv
          omega
  have hvv : ∀ x : ℕ, x ∈ v ↔ V ≤ x ∧ x ≤ W := by
    intro a
    constructor
    · intro ha
      exact ⟨hVmin a ha,hWmax a ha⟩
    · rintro ⟨ha,hb⟩
      by_cases haV : a = V
      · simpa [haV] using hV
      by_cases haW : a = W
      · simpa [haW] using hW
      rcases hmem a (by omega) with hu | hv
      · have := hUmax a hu
        omega
      · exact hv
  have hboundV : V = U ∨ V = U+1 := by
    by_contra! h
    have huM : U+1 < M := by omega
    rcases hmem (U+1) huM with hu | hv
    · have := hUmax (U+1) hu
      omega
    · have := hVmin (U+1) hv
      omega
  have hboundW : W = M ∨ W+1 = M := by
    by_contra! h
    have hwM : W+1 < M := by omega
    rcases hmem (W+1) hwM with hu | hv
    · have := hUmax (W+1) hu
      omega
    · have := hWmax (W+1) hv
      omega
  exact ⟨huv,hvv,hboundV,hboundW⟩

end CayleySplit
