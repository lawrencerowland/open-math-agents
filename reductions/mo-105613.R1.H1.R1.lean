import OMAReductions.R_mo_105613_R1

namespace OMA.R_mo_105613_R1_H1_R1

open OMA.S_mo_105613

/-- Isolate-free strict partial orders of width at most three. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    HaveSameDeck A B →
    ¬ (∃ f : Fin 4 ↪ Fin n, ∀ i j, i ≠ j → ¬ A (f i) (f j)) →
    ¬ (∃ f : Fin 4 ↪ Fin n, ∀ i j, i ≠ j → ¬ B (f i) (f j)) →
    Isomorphic A B

/-- Isolate-free strict partial orders of width at least four. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    HaveSameDeck A B →
    (∃ f : Fin 4 ↪ Fin n, ∀ i j, i ≠ j → ¬ A (f i) (f j)) →
    (∃ f : Fin 4 ↪ Fin n, ∀ i j, i ≠ j → ¬ B (f i) (f j)) →
    Isomorphic A B

theorem hasAntichain_of_isomorphic {V W : Type} {A : V → V → Prop}
    {B : W → W → Prop} (h : Isomorphic A B) {k : ℕ} :
    (∃ f : Fin k ↪ _, ∀ i j, i ≠ j → ¬ A (f i) (f j)) → (∃ f : Fin k ↪ _, ∀ i j, i ≠ j → ¬ B (f i) (f j)) := by
  obtain ⟨e, he⟩ := h
  rintro ⟨f, hf⟩
  exact ⟨f.trans e.toEmbedding, fun i j hij hB => hf i j hij ((he (f i) (f j)).mpr hB)⟩

theorem hasAntichain_iff_card {k n : ℕ} (hkn : k < n) (R : Fin n → Fin n → Prop) :
    (∃ f : Fin k ↪ _, ∀ i j, i ≠ j → ¬ R (f i) (f j)) ↔ ∃ v, (∃ f : Fin k ↪ _, ∀ i j, i ≠ j → ¬ (deleteVertex R v) (f i) (f j)) := by
  constructor
  · rintro ⟨f, hf⟩
    have hnonsurj : ¬ Function.Surjective f := by
      intro h
      have hle := Fintype.card_le_of_surjective f h
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨v, hv⟩ := not_forall.mp hnonsurj
    let g : Fin k ↪ {w : Fin n // w ≠ v} :=
      ⟨fun i => ⟨f i, fun hi => hv ⟨i, hi⟩⟩,
        fun _ _ h => f.injective (congrArg Subtype.val h)⟩
    exact ⟨v, g, hf⟩
  · rintro ⟨v, f, hf⟩
    exact ⟨f.trans (Function.Embedding.subtype _), hf⟩

theorem hasAntichain_iff_of_sameDeck {k n : ℕ} (hkn : k < n)
    {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B) :
    (∃ f : Fin k ↪ _, ∀ i j, i ≠ j → ¬ A (f i) (f j)) ↔ (∃ f : Fin k ↪ _, ∀ i j, i ≠ j → ¬ B (f i) (f j)) := by
  obtain ⟨e, he⟩ := hd
  rw [hasAntichain_iff_card hkn A, hasAntichain_iff_card hkn B]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨e v, hasAntichain_of_isomorphic (he v) hv⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨f, hf⟩ := he v
    have hi : Isomorphic (deleteVertex B (e v)) (deleteVertex A v) :=
      ⟨f.symm, fun x y => by simpa using (hf (f.symm x) (f.symm y)).symm⟩
    exact ⟨v, hasAntichain_of_isomorphic hi hw⟩

theorem fourAntichain_iff_card {n : ℕ} (hn : 5 ≤ n) (R : Fin n → Fin n → Prop) :
    (∃ f : Fin 4 ↪ _, ∀ i j, i ≠ j → ¬ R (f i) (f j)) ↔ ∃ v, (∃ f : Fin 4 ↪ _, ∀ i j, i ≠ j → ¬ (deleteVertex R v) (f i) (f j)) :=
  hasAntichain_iff_card (by omega) R

theorem fourAntichain_iff_of_sameDeck {n : ℕ} (hn : 5 ≤ n)
    {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B) :
    (∃ f : Fin 4 ↪ _, ∀ i j, i ≠ j → ¬ A (f i) (f j)) ↔ (∃ f : Fin 4 ↪ _, ∀ i j, i ≠ j → ¬ B (f i) (f j)) :=
  hasAntichain_iff_of_sameDeck (by omega) hd

theorem main : H1 → H2 → OMA.R_mo_105613_R1.H1 := by
  intro narrow wide n hn A B hA hB tA tB iA iB hd
  have hwidth := fourAntichain_iff_of_sameDeck hn hd
  by_cases h : (∃ f : Fin 4 ↪ Fin n, ∀ i j, i ≠ j → ¬ A (f i) (f j))
  · exact wide n hn A B hA hB tA tB iA iB hd h (hwidth.mp h)
  · exact narrow n hn A B hA hB tA tB iA iB hd h (fun hB4 => h (hwidth.mpr hB4))

end OMA.R_mo_105613_R1_H1_R1
