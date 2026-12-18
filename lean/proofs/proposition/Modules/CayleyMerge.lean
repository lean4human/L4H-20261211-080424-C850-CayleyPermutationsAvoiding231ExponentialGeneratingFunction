import CayleyBridge

namespace CayleySplit

def Bool.valNat (b : Bool) : ℕ := if b then 1 else 0

def validFlags (p q : ℕ) (overlap newTop : Bool) : Prop :=
  (q = 0 → overlap = false ∧ newTop = true) ∧
  (p = 0 → overlap = false) ∧
  (overlap = true → newTop = true ∨ 2 ≤ q)

def offset (p : ℕ) (overlap : Bool) : ℕ := p - Bool.valNat overlap

def top (p q : ℕ) (overlap newTop : Bool) : ℕ :=
  if q = 0 then p else offset p overlap + q - 1 + Bool.valNat newTop

theorem covers_zero {w : List ℕ} (h : Covers 0 w) : w = [] := by
  by_contra hn
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil w hn
  exact Nat.not_lt_zero a ((h a).mp ha)

theorem covers_empty {p : ℕ} (h : Covers p []) : p = 0 := by
  by_contra hp
  have hh := (h 0).mpr (Nat.pos_of_ne_zero hp)
  simp at hh

theorem mem_shift (v : List ℕ) (q d a : ℕ) (hv : Covers q v) :
    a ∈ v.map (d+·) ↔ d ≤ a ∧ a < d+q := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨by omega,by have := (hv b).mp hb; omega⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨a-d,(hv _).mpr (by omega),by omega⟩

theorem map_add_avoid (v : List ℕ) (d : ℕ) (hv : Avoid v) :
    Avoid (v.map (d+·)) := by
  intro a b c hca hab hbad
  obtain ⟨l, hsub, he⟩ := List.sublist_map_iff.mp hbad
  cases l with
  | nil => simp at he
  | cons x l =>
    cases l with
    | nil => simp at he
    | cons y l =>
      cases l with
      | nil => simp at he
      | cons z l =>
        cases l with
        | nil =>
          simp at he
          obtain ⟨rfl,rfl,rfl⟩ := he
          exact hv x y z (by omega) (by omega) hsub
        | cons t l => simp at he

theorem merge_cover_avoid {u v : List ℕ} {p q : ℕ}
    (hu : Covers p u) (hv : Covers q v)
    (hau : Avoid u) (hav : Avoid v) (g t : Bool) (hflags : validFlags p q g t) :
    let d := offset p g
    let M := top p q g t
    Covers (M+1) (u ++ M :: v.map (d+·)) ∧
      Avoid (u ++ M :: v.map (d+·)) ∧
      (∀ a ∈ u, a < M) ∧ (∀ b ∈ v.map (d+·), b ≤ M) := by
  dsimp only
  have hg : g = true → 0 < p := by
    intro h
    by_contra! hp
    have hp' : p = 0 := by omega
    have := hflags.2.1 hp'
    simp_all
  have h₁ : ∀ a ∈ u, a < top p q g t := by
    intro a ha
    have hp := (hu a).mp ha
    unfold top offset Bool.valNat
    by_cases hq : q = 0
    · simp [hq,hp]
    · simp only [hq,ite_false]
      cases g <;> cases t <;> simp_all [validFlags] <;> omega
  have h₂ : ∀ b ∈ v.map (offset p g+·), b ≤ top p q g t := by
    intro b hb
    have h := (mem_shift v q _ b hv).mp hb
    unfold top offset Bool.valNat at *
    have hq : q ≠ 0 := by omega
    simp only [hq,ite_false]
    cases g <;> cases t <;> simp_all <;> omega
  have hsep : ∀ a ∈ u, ∀ b ∈ v.map (offset p g+·), a ≤ b := by
    intro a ha b hb
    have hp := (hu a).mp ha
    have h := (mem_shift v q _ b hv).mp hb
    unfold offset Bool.valNat at h
    cases g <;> simp_all <;> omega
  refine ⟨?_,(avoid_split h₁ h₂).mpr ⟨hau,map_add_avoid v _ hav,hsep⟩,h₁,h₂⟩
  intro a
  simp only [List.mem_append,List.mem_cons,hu a,mem_shift v q _ a hv]
  unfold top offset Bool.valNat
  by_cases hq : q = 0
  · have hg' := (hflags.1 hq).1
    simp [hq,hg']
    omega
  · simp only [hq,ite_false]
    cases g <;> cases t <;> simp_all [validFlags] <;> omega

end CayleySplit
