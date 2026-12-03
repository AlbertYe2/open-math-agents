import OMAReductions.R_oeis_a225057_R1

namespace OMA.A225057

private def powBits (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | k+1, e => ((powBits a n k (e/2))^2 * a^(e%2)) % n

/-- Modular exponentiation using one squaring per binary digit. -/
def modPow (a e n : ℕ) : ℕ := powBits a n (e.log2+1) e

private theorem powBits_correct (a n k e : ℕ) (bound : e < 2^k) :
    powBits a n k e = a^e % n := by
  induction k generalizing e with
  | zero =>
    have : e=0 := by simpa using bound
    simp [this,powBits]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at bound; omega
    rw [powBits,ih _ half]
    calc
      _ = ((a^(e/2))^2 * a^(e%2)) % n :=
        ((Nat.mod_modEq (a^(e/2)) n).pow 2).mul_right _
      _ = _ := by
        rw [← pow_mul, ← pow_add]
        congr 2
        omega

theorem modPow_correct (a e n : ℕ) : modPow a e n = a^e % n := by
  apply powBits_correct
  by_cases he : e=0
  · simp [he]
  · exact (Nat.log2_lt he).mp (Nat.lt_succ_self _)

end OMA.A225057


namespace OMA.A225057

private theorem certify {n a : ℕ} {fs : List (ℕ × ℕ)} (hn : 1 < n)
    (hf : (fs.map fun f => f.1 ^ f.2).prod = n - 1)
    (hfermat : modPow a (n - 1) n = 1)
    (hcert : ∀ f ∈ fs, f.1.Prime ∧ modPow a ((n - 1) / f.1) n ≠ 1) :
    n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff']
    simpa only [Nat.mod_eq_of_lt hn, ← modPow_correct] using hfermat
  · intro q hq hqdiv
    have hdiv : q ∣ (fs.map fun f => f.1 ^ f.2).prod := by rwa [hf]
    obtain ⟨z, hz, hzd⟩ := (hq.prime.dvd_prod_iff).mp hdiv
    obtain ⟨f, hfmem, rfl⟩ := List.mem_map.mp hz
    have hqf : q = f.1 := (Nat.prime_dvd_prime_iff_eq hq (hcert f hfmem).1).mp
      (hq.dvd_of_dvd_pow hzd)
    subst q
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ne_eq,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn, ← modPow_correct]
    exact (hcert f hfmem).2


private theorem prime3 : Nat.Prime 3 := by
  apply certify (a := 2) (fs := [(2, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    exact ⟨Nat.prime_two, by decide +kernel⟩

private theorem prime5 : Nat.Prime 5 := by
  apply certify (a := 2) (fs := [(2, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    exact ⟨Nat.prime_two, by decide +kernel⟩

private theorem prime7 : Nat.Prime 7 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime11 : Nat.Prime 11 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime13 : Nat.Prime 13 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime17 : Nat.Prime 17 := by
  apply certify (a := 3) (fs := [(2, 4)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    exact ⟨Nat.prime_two, by decide +kernel⟩

private theorem prime19 : Nat.Prime 19 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime23 : Nat.Prime 23 := by
  apply certify (a := 5) (fs := [(2, 1), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime29 : Nat.Prime 29 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime31 : Nat.Prime 31 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime37 : Nat.Prime 37 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime41 : Nat.Prime 41 := by
  apply certify (a := 6) (fs := [(2, 3), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime43 : Nat.Prime 43 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime47 : Nat.Prime 47 := by
  apply certify (a := 5) (fs := [(2, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime53 : Nat.Prime 53 := by
  apply certify (a := 2) (fs := [(2, 2), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime59 : Nat.Prime 59 := by
  apply certify (a := 2) (fs := [(2, 1), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime61 : Nat.Prime 61 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime67 : Nat.Prime 67 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime71 : Nat.Prime 71 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime73 : Nat.Prime 73 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime79 : Nat.Prime 79 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime83 : Nat.Prime 83 := by
  apply certify (a := 2) (fs := [(2, 1), (41, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩

private theorem prime89 : Nat.Prime 89 := by
  apply certify (a := 3) (fs := [(2, 3), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime97 : Nat.Prime 97 := by
  apply certify (a := 5) (fs := [(2, 5), (3, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime101 : Nat.Prime 101 := by
  apply certify (a := 2) (fs := [(2, 2), (5, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime103 : Nat.Prime 103 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime107 : Nat.Prime 107 := by
  apply certify (a := 2) (fs := [(2, 1), (53, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩

private theorem prime109 : Nat.Prime 109 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 3)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime113 : Nat.Prime 113 := by
  apply certify (a := 3) (fs := [(2, 4), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime127 : Nat.Prime 127 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime131 : Nat.Prime 131 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime137 : Nat.Prime 137 := by
  apply certify (a := 3) (fs := [(2, 3), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime149 : Nat.Prime 149 := by
  apply certify (a := 2) (fs := [(2, 2), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime151 : Nat.Prime 151 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (5, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime157 : Nat.Prime 157 := by
  apply certify (a := 5) (fs := [(2, 2), (3, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime163 : Nat.Prime 163 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 4)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime167 : Nat.Prime 167 := by
  apply certify (a := 5) (fs := [(2, 1), (83, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime83, by decide +kernel⟩

private theorem prime173 : Nat.Prime 173 := by
  apply certify (a := 2) (fs := [(2, 2), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime179 : Nat.Prime 179 := by
  apply certify (a := 2) (fs := [(2, 1), (89, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩

private theorem prime181 : Nat.Prime 181 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 2), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime191 : Nat.Prime 191 := by
  apply certify (a := 19) (fs := [(2, 1), (5, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime193 : Nat.Prime 193 := by
  apply certify (a := 5) (fs := [(2, 6), (3, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime197 : Nat.Prime 197 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime199 : Nat.Prime 199 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime211 : Nat.Prime 211 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime223 : Nat.Prime 223 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime227 : Nat.Prime 227 := by
  apply certify (a := 2) (fs := [(2, 1), (113, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime113, by decide +kernel⟩

private theorem prime229 : Nat.Prime 229 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime233 : Nat.Prime 233 := by
  apply certify (a := 3) (fs := [(2, 3), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime239 : Nat.Prime 239 := by
  apply certify (a := 7) (fs := [(2, 1), (7, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime241 : Nat.Prime 241 := by
  apply certify (a := 7) (fs := [(2, 4), (3, 1), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime251 : Nat.Prime 251 := by
  apply certify (a := 6) (fs := [(2, 1), (5, 3)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime257 : Nat.Prime 257 := by
  apply certify (a := 3) (fs := [(2, 8)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    exact ⟨Nat.prime_two, by decide +kernel⟩

private theorem prime263 : Nat.Prime 263 := by
  apply certify (a := 5) (fs := [(2, 1), (131, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime131, by decide +kernel⟩

private theorem prime269 : Nat.Prime 269 := by
  apply certify (a := 2) (fs := [(2, 2), (67, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime67, by decide +kernel⟩

private theorem prime271 : Nat.Prime 271 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 3), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime277 : Nat.Prime 277 := by
  apply certify (a := 5) (fs := [(2, 2), (3, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime281 : Nat.Prime 281 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime293 : Nat.Prime 293 := by
  apply certify (a := 2) (fs := [(2, 2), (73, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩

private theorem prime307 : Nat.Prime 307 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 2), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime311 : Nat.Prime 311 := by
  apply certify (a := 17) (fs := [(2, 1), (5, 1), (31, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩

private theorem prime313 : Nat.Prime 313 := by
  apply certify (a := 10) (fs := [(2, 3), (3, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime331 : Nat.Prime 331 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime337 : Nat.Prime 337 := by
  apply certify (a := 10) (fs := [(2, 4), (3, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime347 : Nat.Prime 347 := by
  apply certify (a := 2) (fs := [(2, 1), (173, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime173, by decide +kernel⟩

private theorem prime349 : Nat.Prime 349 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime353 : Nat.Prime 353 := by
  apply certify (a := 3) (fs := [(2, 5), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime367 : Nat.Prime 367 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime373 : Nat.Prime 373 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (31, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩

private theorem prime379 : Nat.Prime 379 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 3), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime383 : Nat.Prime 383 := by
  apply certify (a := 5) (fs := [(2, 1), (191, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime191, by decide +kernel⟩

private theorem prime389 : Nat.Prime 389 := by
  apply certify (a := 2) (fs := [(2, 2), (97, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩

private theorem prime401 : Nat.Prime 401 := by
  apply certify (a := 3) (fs := [(2, 4), (5, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime421 : Nat.Prime 421 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime431 : Nat.Prime 431 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime433 : Nat.Prime 433 := by
  apply certify (a := 5) (fs := [(2, 4), (3, 3)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime443 : Nat.Prime 443 := by
  apply certify (a := 2) (fs := [(2, 1), (13, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime461 : Nat.Prime 461 := by
  apply certify (a := 2) (fs := [(2, 2), (5, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime467 : Nat.Prime 467 := by
  apply certify (a := 2) (fs := [(2, 1), (233, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime233, by decide +kernel⟩

private theorem prime487 : Nat.Prime 487 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 5)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime491 : Nat.Prime 491 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1), (7, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime499 : Nat.Prime 499 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (83, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime83, by decide +kernel⟩

private theorem prime503 : Nat.Prime 503 := by
  apply certify (a := 5) (fs := [(2, 1), (251, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime251, by decide +kernel⟩

private theorem prime509 : Nat.Prime 509 := by
  apply certify (a := 2) (fs := [(2, 2), (127, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime127, by decide +kernel⟩

private theorem prime547 : Nat.Prime 547 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime563 : Nat.Prime 563 := by
  apply certify (a := 2) (fs := [(2, 1), (281, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime281, by decide +kernel⟩

private theorem prime571 : Nat.Prime 571 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime577 : Nat.Prime 577 := by
  apply certify (a := 5) (fs := [(2, 6), (3, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime587 : Nat.Prime 587 := by
  apply certify (a := 2) (fs := [(2, 1), (293, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime293, by decide +kernel⟩

private theorem prime593 : Nat.Prime 593 := by
  apply certify (a := 3) (fs := [(2, 4), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime599 : Nat.Prime 599 := by
  apply certify (a := 7) (fs := [(2, 1), (13, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime613 : Nat.Prime 613 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 2), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime617 : Nat.Prime 617 := by
  apply certify (a := 3) (fs := [(2, 3), (7, 1), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime619 : Nat.Prime 619 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (103, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime103, by decide +kernel⟩

private theorem prime631 : Nat.Prime 631 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime641 : Nat.Prime 641 := by
  apply certify (a := 3) (fs := [(2, 7), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime643 : Nat.Prime 643 := by
  apply certify (a := 11) (fs := [(2, 1), (3, 1), (107, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime107, by decide +kernel⟩

private theorem prime661 : Nat.Prime 661 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime673 : Nat.Prime 673 := by
  apply certify (a := 5) (fs := [(2, 5), (3, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime677 : Nat.Prime 677 := by
  apply certify (a := 2) (fs := [(2, 2), (13, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime691 : Nat.Prime 691 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime709 : Nat.Prime 709 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (59, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩

private theorem prime773 : Nat.Prime 773 := by
  apply certify (a := 2) (fs := [(2, 2), (193, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime193, by decide +kernel⟩

private theorem prime811 : Nat.Prime 811 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 4), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime823 : Nat.Prime 823 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (137, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime137, by decide +kernel⟩

private theorem prime853 : Nat.Prime 853 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (71, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime71, by decide +kernel⟩

private theorem prime877 : Nat.Prime 877 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (73, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩

private theorem prime887 : Nat.Prime 887 := by
  apply certify (a := 5) (fs := [(2, 1), (443, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime443, by decide +kernel⟩

private theorem prime907 : Nat.Prime 907 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (151, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime151, by decide +kernel⟩

private theorem prime911 : Nat.Prime 911 := by
  apply certify (a := 17) (fs := [(2, 1), (5, 1), (7, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime919 : Nat.Prime 919 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 3), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime937 : Nat.Prime 937 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 2), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime947 : Nat.Prime 947 := by
  apply certify (a := 2) (fs := [(2, 1), (11, 1), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime953 : Nat.Prime 953 := by
  apply certify (a := 3) (fs := [(2, 3), (7, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime967 : Nat.Prime 967 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (7, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime977 : Nat.Prime 977 := by
  apply certify (a := 3) (fs := [(2, 4), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime991 : Nat.Prime 991 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 2), (5, 1), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime1009 : Nat.Prime 1009 := by
  apply certify (a := 11) (fs := [(2, 4), (3, 2), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime1013 : Nat.Prime 1013 := by
  apply certify (a := 3) (fs := [(2, 2), (11, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime1019 : Nat.Prime 1019 := by
  apply certify (a := 2) (fs := [(2, 1), (509, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime509, by decide +kernel⟩

private theorem prime1031 : Nat.Prime 1031 := by
  apply certify (a := 14) (fs := [(2, 1), (5, 1), (103, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime103, by decide +kernel⟩

private theorem prime1049 : Nat.Prime 1049 := by
  apply certify (a := 3) (fs := [(2, 3), (131, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime131, by decide +kernel⟩

private theorem prime1051 : Nat.Prime 1051 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (5, 2), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime1087 : Nat.Prime 1087 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (181, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime181, by decide +kernel⟩

private theorem prime1103 : Nat.Prime 1103 := by
  apply certify (a := 5) (fs := [(2, 1), (19, 1), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime1109 : Nat.Prime 1109 := by
  apply certify (a := 2) (fs := [(2, 2), (277, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime277, by decide +kernel⟩

private theorem prime1123 : Nat.Prime 1123 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime1151 : Nat.Prime 1151 := by
  apply certify (a := 17) (fs := [(2, 1), (5, 2), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime1213 : Nat.Prime 1213 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (101, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime101, by decide +kernel⟩

private theorem prime1229 : Nat.Prime 1229 := by
  apply certify (a := 2) (fs := [(2, 2), (307, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime307, by decide +kernel⟩

private theorem prime1303 : Nat.Prime 1303 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (7, 1), (31, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩

private theorem prime1327 : Nat.Prime 1327 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime1409 : Nat.Prime 1409 := by
  apply certify (a := 3) (fs := [(2, 7), (11, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩

private theorem prime1423 : Nat.Prime 1423 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (79, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime79, by decide +kernel⟩

private theorem prime1447 : Nat.Prime 1447 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (241, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime241, by decide +kernel⟩

private theorem prime1489 : Nat.Prime 1489 := by
  apply certify (a := 14) (fs := [(2, 4), (3, 1), (31, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩

private theorem prime1499 : Nat.Prime 1499 := by
  apply certify (a := 2) (fs := [(2, 1), (7, 1), (107, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime107, by decide +kernel⟩

private theorem prime1531 : Nat.Prime 1531 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime1553 : Nat.Prime 1553 := by
  apply certify (a := 3) (fs := [(2, 4), (97, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩

private theorem prime1559 : Nat.Prime 1559 := by
  apply certify (a := 19) (fs := [(2, 1), (19, 1), (41, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩

private theorem prime1579 : Nat.Prime 1579 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (263, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime263, by decide +kernel⟩

private theorem prime1607 : Nat.Prime 1607 := by
  apply certify (a := 5) (fs := [(2, 1), (11, 1), (73, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩

private theorem prime1709 : Nat.Prime 1709 := by
  apply certify (a := 3) (fs := [(2, 2), (7, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime1733 : Nat.Prime 1733 := by
  apply certify (a := 2) (fs := [(2, 2), (433, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime433, by decide +kernel⟩

private theorem prime1753 : Nat.Prime 1753 := by
  apply certify (a := 7) (fs := [(2, 3), (3, 1), (73, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩

private theorem prime1777 : Nat.Prime 1777 := by
  apply certify (a := 5) (fs := [(2, 4), (3, 1), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime1823 : Nat.Prime 1823 := by
  apply certify (a := 5) (fs := [(2, 1), (911, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime911, by decide +kernel⟩

private theorem prime1831 : Nat.Prime 1831 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime1847 : Nat.Prime 1847 := by
  apply certify (a := 5) (fs := [(2, 1), (13, 1), (71, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime71, by decide +kernel⟩

private theorem prime1907 : Nat.Prime 1907 := by
  apply certify (a := 2) (fs := [(2, 1), (953, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime953, by decide +kernel⟩

private theorem prime2029 : Nat.Prime 2029 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (13, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime2039 : Nat.Prime 2039 := by
  apply certify (a := 7) (fs := [(2, 1), (1019, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1019, by decide +kernel⟩

private theorem prime2081 : Nat.Prime 2081 := by
  apply certify (a := 3) (fs := [(2, 5), (5, 1), (13, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime2099 : Nat.Prime 2099 := by
  apply certify (a := 2) (fs := [(2, 1), (1049, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1049, by decide +kernel⟩

private theorem prime2129 : Nat.Prime 2129 := by
  apply certify (a := 3) (fs := [(2, 4), (7, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime2137 : Nat.Prime 2137 := by
  apply certify (a := 10) (fs := [(2, 3), (3, 1), (89, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩

private theorem prime2161 : Nat.Prime 2161 := by
  apply certify (a := 23) (fs := [(2, 4), (3, 3), (5, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩

private theorem prime2213 : Nat.Prime 2213 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 1), (79, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime79, by decide +kernel⟩

private theorem prime2333 : Nat.Prime 2333 := by
  apply certify (a := 2) (fs := [(2, 2), (11, 1), (53, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩

private theorem prime2423 : Nat.Prime 2423 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (173, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime173, by decide +kernel⟩

private theorem prime2441 : Nat.Prime 2441 := by
  apply certify (a := 6) (fs := [(2, 3), (5, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime2459 : Nat.Prime 2459 := by
  apply certify (a := 2) (fs := [(2, 1), (1229, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1229, by decide +kernel⟩

private theorem prime2477 : Nat.Prime 2477 := by
  apply certify (a := 2) (fs := [(2, 2), (619, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime619, by decide +kernel⟩

private theorem prime2539 : Nat.Prime 2539 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 3), (47, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩

private theorem prime2591 : Nat.Prime 2591 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime2593 : Nat.Prime 2593 := by
  apply certify (a := 7) (fs := [(2, 5), (3, 4)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime2689 : Nat.Prime 2689 := by
  apply certify (a := 19) (fs := [(2, 7), (3, 1), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime2693 : Nat.Prime 2693 := by
  apply certify (a := 2) (fs := [(2, 2), (673, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime673, by decide +kernel⟩

private theorem prime2711 : Nat.Prime 2711 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (271, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime271, by decide +kernel⟩

private theorem prime2767 : Nat.Prime 2767 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (461, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime461, by decide +kernel⟩

private theorem prime2777 : Nat.Prime 2777 := by
  apply certify (a := 3) (fs := [(2, 3), (347, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime347, by decide +kernel⟩

private theorem prime2803 : Nat.Prime 2803 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (467, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime467, by decide +kernel⟩

private theorem prime2819 : Nat.Prime 2819 := by
  apply certify (a := 2) (fs := [(2, 1), (1409, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1409, by decide +kernel⟩

private theorem prime2837 : Nat.Prime 2837 := by
  apply certify (a := 2) (fs := [(2, 2), (709, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime709, by decide +kernel⟩

private theorem prime3119 : Nat.Prime 3119 := by
  apply certify (a := 7) (fs := [(2, 1), (1559, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1559, by decide +kernel⟩

private theorem prime3187 : Nat.Prime 3187 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 3), (59, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩

private theorem prime3229 : Nat.Prime 3229 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (269, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime269, by decide +kernel⟩

private theorem prime3359 : Nat.Prime 3359 := by
  apply certify (a := 11) (fs := [(2, 1), (23, 1), (73, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩

private theorem prime3467 : Nat.Prime 3467 := by
  apply certify (a := 2) (fs := [(2, 1), (1733, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1733, by decide +kernel⟩

private theorem prime3491 : Nat.Prime 3491 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1), (349, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime349, by decide +kernel⟩

private theorem prime3517 : Nat.Prime 3517 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (293, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime293, by decide +kernel⟩

private theorem prime3733 : Nat.Prime 3733 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (311, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime311, by decide +kernel⟩

private theorem prime3797 : Nat.Prime 3797 := by
  apply certify (a := 2) (fs := [(2, 2), (13, 1), (73, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩

private theorem prime4271 : Nat.Prime 4271 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime4297 : Nat.Prime 4297 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 1), (179, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime179, by decide +kernel⟩

private theorem prime4651 : Nat.Prime 4651 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 2), (31, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩

private theorem prime4793 : Nat.Prime 4793 := by
  apply certify (a := 3) (fs := [(2, 3), (599, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime599, by decide +kernel⟩

private theorem prime4817 : Nat.Prime 4817 := by
  apply certify (a := 3) (fs := [(2, 4), (7, 1), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime4831 : Nat.Prime 4831 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime4919 : Nat.Prime 4919 := by
  apply certify (a := 13) (fs := [(2, 1), (2459, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime2459, by decide +kernel⟩

private theorem prime5003 : Nat.Prime 5003 := by
  apply certify (a := 2) (fs := [(2, 1), (41, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime5279 : Nat.Prime 5279 := by
  apply certify (a := 7) (fs := [(2, 1), (7, 1), (13, 1), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime5591 : Nat.Prime 5591 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 1), (13, 1), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime5623 : Nat.Prime 5623 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (937, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime937, by decide +kernel⟩

private theorem prime6247 : Nat.Prime 6247 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 2), (347, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime347, by decide +kernel⟩

private theorem prime6689 : Nat.Prime 6689 := by
  apply certify (a := 3) (fs := [(2, 5), (11, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime6719 : Nat.Prime 6719 := by
  apply certify (a := 11) (fs := [(2, 1), (3359, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3359, by decide +kernel⟩

private theorem prime6737 : Nat.Prime 6737 := by
  apply certify (a := 3) (fs := [(2, 4), (421, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime421, by decide +kernel⟩

private theorem prime6959 : Nat.Prime 6959 := by
  apply certify (a := 7) (fs := [(2, 1), (7, 2), (71, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime71, by decide +kernel⟩

private theorem prime6967 : Nat.Prime 6967 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 4), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime6983 : Nat.Prime 6983 := by
  apply certify (a := 5) (fs := [(2, 1), (3491, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3491, by decide +kernel⟩

private theorem prime7039 : Nat.Prime 7039 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (17, 1), (23, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime7043 : Nat.Prime 7043 := by
  apply certify (a := 2) (fs := [(2, 1), (7, 1), (503, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime503, by decide +kernel⟩

private theorem prime7481 : Nat.Prime 7481 := by
  apply certify (a := 6) (fs := [(2, 3), (5, 1), (11, 1), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime7603 : Nat.Prime 7603 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (181, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime181, by decide +kernel⟩

private theorem prime8273 : Nat.Prime 8273 := by
  apply certify (a := 3) (fs := [(2, 4), (11, 1), (47, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩

private theorem prime8297 : Nat.Prime 8297 := by
  apply certify (a := 3) (fs := [(2, 3), (17, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime8353 : Nat.Prime 8353 := by
  apply certify (a := 5) (fs := [(2, 5), (3, 2), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime8731 : Nat.Prime 8731 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (97, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩

private theorem prime9007 : Nat.Prime 9007 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (19, 1), (79, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime79, by decide +kernel⟩

private theorem prime9319 : Nat.Prime 9319 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (1553, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1553, by decide +kernel⟩

private theorem prime9433 : Nat.Prime 9433 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 2), (131, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime131, by decide +kernel⟩

private theorem prime9643 : Nat.Prime 9643 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (1607, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1607, by decide +kernel⟩

private theorem prime9677 : Nat.Prime 9677 := by
  apply certify (a := 2) (fs := [(2, 2), (41, 1), (59, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩

private theorem prime9803 : Nat.Prime 9803 := by
  apply certify (a := 2) (fs := [(2, 1), (13, 2), (29, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩

private theorem prime9907 : Nat.Prime 9907 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (13, 1), (127, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime127, by decide +kernel⟩

private theorem prime10091 : Nat.Prime 10091 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1), (1009, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime1009, by decide +kernel⟩

private theorem prime10181 : Nat.Prime 10181 := by
  apply certify (a := 2) (fs := [(2, 2), (5, 1), (509, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime509, by decide +kernel⟩

private theorem prime10501 : Nat.Prime 10501 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5, 3), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime10567 : Nat.Prime 10567 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 2), (587, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime587, by decide +kernel⟩

private theorem prime11083 : Nat.Prime 11083 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (1847, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1847, by decide +kernel⟩

private theorem prime11393 : Nat.Prime 11393 := by
  apply certify (a := 3) (fs := [(2, 7), (89, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩

private theorem prime12373 : Nat.Prime 12373 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (1031, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1031, by decide +kernel⟩

private theorem prime12497 : Nat.Prime 12497 := by
  apply certify (a := 3) (fs := [(2, 4), (11, 1), (71, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime71, by decide +kernel⟩

private theorem prime13183 : Nat.Prime 13183 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (13, 3)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩

private theorem prime13411 : Nat.Prime 13411 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (149, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime149, by decide +kernel⟩

private theorem prime14033 : Nat.Prime 14033 := by
  apply certify (a := 3) (fs := [(2, 4), (877, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime877, by decide +kernel⟩

private theorem prime14153 : Nat.Prime 14153 := by
  apply certify (a := 3) (fs := [(2, 3), (29, 1), (61, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩

private theorem prime14753 : Nat.Prime 14753 := by
  apply certify (a := 3) (fs := [(2, 5), (461, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime461, by decide +kernel⟩

private theorem prime15193 : Nat.Prime 15193 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 2), (211, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime211, by decide +kernel⟩

private theorem prime16547 : Nat.Prime 16547 := by
  apply certify (a := 2) (fs := [(2, 1), (8273, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime8273, by decide +kernel⟩

private theorem prime17333 : Nat.Prime 17333 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 1), (619, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime619, by decide +kernel⟩

private theorem prime17713 : Nat.Prime 17713 := by
  apply certify (a := 7) (fs := [(2, 4), (3, 3), (41, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩

private theorem prime18013 : Nat.Prime 18013 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (79, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime79, by decide +kernel⟩

private theorem prime19267 : Nat.Prime 19267 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (13, 2), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime20771 : Nat.Prime 20771 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1), (31, 1), (67, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime67, by decide +kernel⟩

private theorem prime21737 : Nat.Prime 21737 := by
  apply certify (a := 6) (fs := [(2, 3), (11, 1), (13, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime23827 : Nat.Prime 23827 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (19, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime23887 : Nat.Prime 23887 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (1327, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1327, by decide +kernel⟩

private theorem prime24421 : Nat.Prime 24421 := by
  apply certify (a := 7) (fs := [(2, 2), (3, 1), (5, 1), (11, 1), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime25537 : Nat.Prime 25537 := by
  apply certify (a := 10) (fs := [(2, 6), (3, 1), (7, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime25933 : Nat.Prime 25933 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (2161, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2161, by decide +kernel⟩

private theorem prime27179 : Nat.Prime 27179 := by
  apply certify (a := 2) (fs := [(2, 1), (107, 1), (127, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime107, by decide +kernel⟩
    · exact ⟨prime127, by decide +kernel⟩

private theorem prime27697 : Nat.Prime 27697 := by
  apply certify (a := 5) (fs := [(2, 4), (3, 1), (577, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime577, by decide +kernel⟩

private theorem prime28001 : Nat.Prime 28001 := by
  apply certify (a := 3) (fs := [(2, 5), (5, 3), (7, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩

private theorem prime32653 : Nat.Prime 32653 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 2), (907, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime907, by decide +kernel⟩

private theorem prime34739 : Nat.Prime 34739 := by
  apply certify (a := 6) (fs := [(2, 1), (11, 1), (1579, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime1579, by decide +kernel⟩

private theorem prime37783 : Nat.Prime 37783 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (2099, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2099, by decide +kernel⟩

private theorem prime39239 : Nat.Prime 39239 := by
  apply certify (a := 7) (fs := [(2, 1), (23, 1), (853, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime853, by decide +kernel⟩

private theorem prime42013 : Nat.Prime 42013 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 3), (389, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime389, by decide +kernel⟩

private theorem prime43753 : Nat.Prime 43753 := by
  apply certify (a := 7) (fs := [(2, 3), (3, 1), (1823, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1823, by decide +kernel⟩

private theorem prime44887 : Nat.Prime 44887 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (7481, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7481, by decide +kernel⟩

private theorem prime45587 : Nat.Prime 45587 := by
  apply certify (a := 2) (fs := [(2, 1), (23, 1), (991, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime991, by decide +kernel⟩

private theorem prime45949 : Nat.Prime 45949 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (547, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime547, by decide +kernel⟩

private theorem prime47143 : Nat.Prime 47143 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 5), (97, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩

private theorem prime51871 : Nat.Prime 51871 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩

private theorem prime53527 : Nat.Prime 53527 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (811, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime811, by decide +kernel⟩

private theorem prime53897 : Nat.Prime 53897 := by
  apply certify (a := 3) (fs := [(2, 3), (6737, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime6737, by decide +kernel⟩

private theorem prime54413 : Nat.Prime 54413 := by
  apply certify (a := 2) (fs := [(2, 2), (61, 1), (223, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩
    · exact ⟨prime223, by decide +kernel⟩

private theorem prime56003 : Nat.Prime 56003 := by
  apply certify (a := 2) (fs := [(2, 1), (28001, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime28001, by decide +kernel⟩

private theorem prime59887 : Nat.Prime 59887 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 3), (1109, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1109, by decide +kernel⟩

private theorem prime60773 : Nat.Prime 60773 := by
  apply certify (a := 2) (fs := [(2, 2), (15193, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime15193, by decide +kernel⟩

private theorem prime61637 : Nat.Prime 61637 := by
  apply certify (a := 2) (fs := [(2, 2), (19, 1), (811, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime811, by decide +kernel⟩

private theorem prime64483 : Nat.Prime 64483 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (977, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime977, by decide +kernel⟩

private theorem prime66377 : Nat.Prime 66377 := by
  apply certify (a := 3) (fs := [(2, 3), (8297, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime8297, by decide +kernel⟩

private theorem prime67477 : Nat.Prime 67477 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5623, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5623, by decide +kernel⟩

private theorem prime69061 : Nat.Prime 69061 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (1151, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime1151, by decide +kernel⟩

private theorem prime70067 : Nat.Prime 70067 := by
  apply certify (a := 2) (fs := [(2, 1), (53, 1), (661, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩
    · exact ⟨prime661, by decide +kernel⟩

private theorem prime71209 : Nat.Prime 71209 := by
  apply certify (a := 7) (fs := [(2, 3), (3, 2), (23, 1), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime71353 : Nat.Prime 71353 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 2), (991, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime991, by decide +kernel⟩

private theorem prime72421 : Nat.Prime 72421 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (5, 1), (17, 1), (71, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime71, by decide +kernel⟩

private theorem prime73141 : Nat.Prime 73141 := by
  apply certify (a := 7) (fs := [(2, 2), (3, 1), (5, 1), (23, 1), (53, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩

private theorem prime78479 : Nat.Prime 78479 := by
  apply certify (a := 7) (fs := [(2, 1), (39239, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime39239, by decide +kernel⟩

private theorem prime87221 : Nat.Prime 87221 := by
  apply certify (a := 10) (fs := [(2, 2), (5, 1), (7, 2), (89, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩

private theorem prime91237 : Nat.Prime 91237 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (7603, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7603, by decide +kernel⟩

private theorem prime97571 : Nat.Prime 97571 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 1), (11, 1), (887, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime887, by decide +kernel⟩

private theorem prime97609 : Nat.Prime 97609 := by
  apply certify (a := 17) (fs := [(2, 3), (3, 1), (7, 2), (83, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime83, by decide +kernel⟩

private theorem prime102523 : Nat.Prime 102523 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (2441, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime2441, by decide +kernel⟩

private theorem prime106279 : Nat.Prime 106279 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (17713, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17713, by decide +kernel⟩

private theorem prime106451 : Nat.Prime 106451 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 2), (2129, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime2129, by decide +kernel⟩

private theorem prime108827 : Nat.Prime 108827 := by
  apply certify (a := 2) (fs := [(2, 1), (54413, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime54413, by decide +kernel⟩

private theorem prime127867 : Nat.Prime 127867 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (101, 1), (211, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime101, by decide +kernel⟩
    · exact ⟨prime211, by decide +kernel⟩

private theorem prime132757 : Nat.Prime 132757 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (13, 1), (23, 1), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime139967 : Nat.Prime 139967 := by
  apply certify (a := 5) (fs := [(2, 1), (47, 1), (1489, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩
    · exact ⟨prime1489, by decide +kernel⟩

private theorem prime139969 : Nat.Prime 139969 := by
  apply certify (a := 13) (fs := [(2, 6), (3, 7)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩

private theorem prime146527 : Nat.Prime 146527 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (24421, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime24421, by decide +kernel⟩

private theorem prime150091 : Nat.Prime 150091 := by
  apply certify (a := 10) (fs := [(2, 1), (3, 1), (5, 1), (5003, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime5003, by decide +kernel⟩

private theorem prime160933 : Nat.Prime 160933 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (13411, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13411, by decide +kernel⟩

private theorem prime168277 : Nat.Prime 168277 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (37, 1), (379, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime379, by decide +kernel⟩

private theorem prime172001 : Nat.Prime 172001 := by
  apply certify (a := 3) (fs := [(2, 5), (5, 3), (43, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩

private theorem prime189851 : Nat.Prime 189851 := by
  apply certify (a := 2) (fs := [(2, 1), (5, 2), (3797, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime3797, by decide +kernel⟩

private theorem prime207673 : Nat.Prime 207673 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 1), (17, 1), (509, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime509, by decide +kernel⟩

private theorem prime210361 : Nat.Prime 210361 := by
  apply certify (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (1753, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime1753, by decide +kernel⟩

private theorem prime215833 : Nat.Prime 215833 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 1), (17, 1), (23, 2)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩

private theorem prime221707 : Nat.Prime 221707 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (109, 1), (113, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime109, by decide +kernel⟩
    · exact ⟨prime113, by decide +kernel⟩

private theorem prime224947 : Nat.Prime 224947 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (12497, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime12497, by decide +kernel⟩

private theorem prime249973 : Nat.Prime 249973 := by
  apply certify (a := 5) (fs := [(2, 2), (3, 1), (37, 1), (563, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime563, by decide +kernel⟩

private theorem prime255371 : Nat.Prime 255371 := by
  apply certify (a := 6) (fs := [(2, 1), (5, 1), (25537, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime25537, by decide +kernel⟩

private theorem prime262519 : Nat.Prime 262519 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (43753, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime43753, by decide +kernel⟩

private theorem prime311803 : Nat.Prime 311803 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (157, 1), (331, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime157, by decide +kernel⟩
    · exact ⟨prime331, by decide +kernel⟩

private theorem prime326149 : Nat.Prime 326149 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (27179, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime27179, by decide +kernel⟩

private theorem prime365471 : Nat.Prime 365471 := by
  apply certify (a := 13) (fs := [(2, 1), (5, 1), (7, 1), (23, 1), (227, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime227, by decide +kernel⟩

private theorem prime365473 : Nat.Prime 365473 := by
  apply certify (a := 5) (fs := [(2, 5), (3, 5), (47, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩

private theorem prime373171 : Nat.Prime 373171 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (1777, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime1777, by decide +kernel⟩

private theorem prime390437 : Nat.Prime 390437 := by
  apply certify (a := 2) (fs := [(2, 2), (97609, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime97609, by decide +kernel⟩

private theorem prime391399 : Nat.Prime 391399 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (7, 1), (9319, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime9319, by decide +kernel⟩

private theorem prime414367 : Nat.Prime 414367 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (69061, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime69061, by decide +kernel⟩

private theorem prime428539 : Nat.Prime 428539 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (43, 1), (151, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩
    · exact ⟨prime151, by decide +kernel⟩

private theorem prime434011 : Nat.Prime 434011 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime515381 : Nat.Prime 515381 := by
  apply certify (a := 2) (fs := [(2, 2), (5, 1), (73, 1), (353, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩
    · exact ⟨prime353, by decide +kernel⟩

private theorem prime604529 : Nat.Prime 604529 := by
  apply certify (a := 3) (fs := [(2, 4), (37783, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime37783, by decide +kernel⟩

private theorem prime673109 : Nat.Prime 673109 := by
  apply certify (a := 2) (fs := [(2, 2), (168277, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime168277, by decide +kernel⟩

private theorem prime709469 : Nat.Prime 709469 := by
  apply certify (a := 2) (fs := [(2, 2), (193, 1), (919, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime193, by decide +kernel⟩
    · exact ⟨prime919, by decide +kernel⟩

private theorem prime787091 : Nat.Prime 787091 := by
  apply certify (a := 6) (fs := [(2, 1), (5, 1), (31, 1), (2539, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime2539, by decide +kernel⟩

private theorem prime929897 : Nat.Prime 929897 := by
  apply certify (a := 3) (fs := [(2, 3), (11, 1), (10567, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime10567, by decide +kernel⟩

private theorem prime1030763 : Nat.Prime 1030763 := by
  apply certify (a := 2) (fs := [(2, 1), (515381, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime515381, by decide +kernel⟩

private theorem prime1079633 : Nat.Prime 1079633 := by
  apply certify (a := 3) (fs := [(2, 4), (67477, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime67477, by decide +kernel⟩

private theorem prime1106939 : Nat.Prime 1106939 := by
  apply certify (a := 2) (fs := [(2, 1), (7, 1), (17, 1), (4651, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime4651, by decide +kernel⟩

private theorem prime1143697 : Nat.Prime 1143697 := by
  apply certify (a := 5) (fs := [(2, 4), (3, 1), (23827, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime23827, by decide +kernel⟩

private theorem prime1201061 : Nat.Prime 1201061 := by
  apply certify (a := 2) (fs := [(2, 2), (5, 1), (7, 1), (23, 1), (373, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime373, by decide +kernel⟩

private theorem prime1344073 : Nat.Prime 1344073 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 1), (56003, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime56003, by decide +kernel⟩

private theorem prime1344667 : Nat.Prime 1344667 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (13183, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime13183, by decide +kernel⟩

private theorem prime1376009 : Nat.Prime 1376009 := by
  apply certify (a := 3) (fs := [(2, 3), (172001, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime172001, by decide +kernel⟩

private theorem prime1424947 : Nat.Prime 1424947 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (31, 1), (47, 1), (163, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩
    · exact ⟨prime163, by decide +kernel⟩

private theorem prime1597361 : Nat.Prime 1597361 := by
  apply certify (a := 3) (fs := [(2, 4), (5, 1), (41, 1), (487, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩
    · exact ⟨prime487, by decide +kernel⟩

private theorem prime1932599 : Nat.Prime 1932599 := by
  apply certify (a := 7) (fs := [(2, 1), (23, 1), (42013, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime42013, by decide +kernel⟩

private theorem prime2137717 : Nat.Prime 2137717 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 2), (7, 1), (17, 1), (499, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime499, by decide +kernel⟩

private theorem prime2391401 : Nat.Prime 2391401 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 2), (11, 1), (1087, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime1087, by decide +kernel⟩

private theorem prime2505383 : Nat.Prime 2505383 := by
  apply certify (a := 5) (fs := [(2, 1), (11, 1), (47, 1), (2423, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩
    · exact ⟨prime2423, by decide +kernel⟩

private theorem prime3082949 : Nat.Prime 3082949 := by
  apply certify (a := 2) (fs := [(2, 2), (11, 1), (70067, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime70067, by decide +kernel⟩

private theorem prime3474871 : Nat.Prime 3474871 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (16547, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime16547, by decide +kernel⟩

private theorem prime3503263 : Nat.Prime 3503263 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (239, 1), (349, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime239, by decide +kernel⟩
    · exact ⟨prime349, by decide +kernel⟩

private theorem prime3740903 : Nat.Prime 3740903 := by
  apply certify (a := 5) (fs := [(2, 1), (11, 1), (97, 1), (1753, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩
    · exact ⟨prime1753, by decide +kernel⟩

private theorem prime3937051 : Nat.Prime 3937051 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (5, 2), (13, 1), (673, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime673, by decide +kernel⟩

private theorem prime4058443 : Nat.Prime 4058443 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (23, 1), (9803, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime9803, by decide +kernel⟩

private theorem prime4087771 : Nat.Prime 4087771 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (89, 1), (1531, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩
    · exact ⟨prime1531, by decide +kernel⟩

private theorem prime5669333 : Nat.Prime 5669333 := by
  apply certify (a := 2) (fs := [(2, 2), (101, 1), (14033, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime101, by decide +kernel⟩
    · exact ⟨prime14033, by decide +kernel⟩

private theorem prime6002881 : Nat.Prime 6002881 := by
  apply certify (a := 7) (fs := [(2, 6), (3, 1), (5, 1), (13, 2), (37, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩

private theorem prime6193223 : Nat.Prime 6193223 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (137, 1), (3229, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime137, by decide +kernel⟩
    · exact ⟨prime3229, by decide +kernel⟩

private theorem prime6583391 : Nat.Prime 6583391 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 1), (11, 1), (97, 1), (617, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩
    · exact ⟨prime617, by decide +kernel⟩

private theorem prime7153961 : Nat.Prime 7153961 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 1), (11, 1), (71, 1), (229, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime71, by decide +kernel⟩
    · exact ⟨prime229, by decide +kernel⟩

private theorem prime8549683 : Nat.Prime 8549683 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (1424947, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1424947, by decide +kernel⟩

private theorem prime11008073 : Nat.Prime 11008073 := by
  apply certify (a := 3) (fs := [(2, 3), (1376009, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1376009, by decide +kernel⟩

private theorem prime13654237 : Nat.Prime 13654237 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (59887, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime59887, by decide +kernel⟩

private theorem prime14836607 : Nat.Prime 14836607 := by
  apply certify (a := 5) (fs := [(2, 1), (19, 1), (390437, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime390437, by decide +kernel⟩

private theorem prime14836609 : Nat.Prime 14836609 := by
  apply certify (a := 11) (fs := [(2, 7), (3, 7), (53, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩

private theorem prime16420819 : Nat.Prime 16420819 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (571, 1), (4793, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime571, by decide +kernel⟩
    · exact ⟨prime4793, by decide +kernel⟩

private theorem prime22303481 : Nat.Prime 22303481 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 1), (239, 1), (2333, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime239, by decide +kernel⟩
    · exact ⟨prime2333, by decide +kernel⟩

private theorem prime22928921 : Nat.Prime 22928921 := by
  apply certify (a := 21) (fs := [(2, 3), (5, 1), (7, 1), (17, 1), (4817, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime4817, by decide +kernel⟩

private theorem prime23962171 : Nat.Prime 23962171 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (613, 1), (1303, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime613, by decide +kernel⟩
    · exact ⟨prime1303, by decide +kernel⟩

private theorem prime28290103 : Nat.Prime 28290103 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (227, 1), (20771, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime227, by decide +kernel⟩
    · exact ⟨prime20771, by decide +kernel⟩

private theorem prime30554201 : Nat.Prime 30554201 := by
  apply certify (a := 6) (fs := [(2, 3), (5, 2), (227, 1), (673, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime227, by decide +kernel⟩
    · exact ⟨prime673, by decide +kernel⟩

private theorem prime33057823 : Nat.Prime 33057823 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (787091, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime787091, by decide +kernel⟩

private theorem prime35091733 : Nat.Prime 35091733 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (224947, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime224947, by decide +kernel⟩

private theorem prime42614603 : Nat.Prime 42614603 := by
  apply certify (a := 2) (fs := [(2, 1), (37, 1), (103, 1), (5591, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime103, by decide +kernel⟩
    · exact ⟨prime5591, by decide +kernel⟩

private theorem prime45747881 : Nat.Prime 45747881 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 1), (1143697, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime1143697, by decide +kernel⟩

private theorem prime45857843 : Nat.Prime 45857843 := by
  apply certify (a := 2) (fs := [(2, 1), (22928921, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime22928921, by decide +kernel⟩

private theorem prime48720719 : Nat.Prime 48720719 := by
  apply certify (a := 11) (fs := [(2, 1), (367, 1), (66377, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime367, by decide +kernel⟩
    · exact ⟨prime66377, by decide +kernel⟩

private theorem prime53685967 : Nat.Prime 53685967 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (17, 1), (107, 1), (4919, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime107, by decide +kernel⟩
    · exact ⟨prime4919, by decide +kernel⟩

private theorem prime65355109 : Nat.Prime 65355109 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (13, 1), (97, 1), (617, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩
    · exact ⟨prime617, by decide +kernel⟩

private theorem prime69375437 : Nat.Prime 69375437 := by
  apply certify (a := 2) (fs := [(2, 2), (13, 1), (17, 1), (78479, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime78479, by decide +kernel⟩

private theorem prime73090811 : Nat.Prime 73090811 := by
  apply certify (a := 6) (fs := [(2, 1), (5, 1), (13, 2), (61, 1), (709, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime61, by decide +kernel⟩
    · exact ⟨prime709, by decide +kernel⟩

private theorem prime77920133 : Nat.Prime 77920133 := by
  apply certify (a := 2) (fs := [(2, 2), (179, 1), (108827, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime179, by decide +kernel⟩
    · exact ⟨prime108827, by decide +kernel⟩

private theorem prime85934179 : Nat.Prime 85934179 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (11, 1), (434011, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime434011, by decide +kernel⟩

private theorem prime97441439 : Nat.Prime 97441439 := by
  apply certify (a := 7) (fs := [(2, 1), (48720719, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime48720719, by decide +kernel⟩

private theorem prime128771299 : Nat.Prime 128771299 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (7153961, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7153961, by decide +kernel⟩

private theorem prime133820887 : Nat.Prime 133820887 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (22303481, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime22303481, by decide +kernel⟩

private theorem prime140369737 : Nat.Prime 140369737 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 1), (13, 1), (23, 1), (31, 1), (631, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime631, by decide +kernel⟩

private theorem prime195689401 : Nat.Prime 195689401 := by
  apply certify (a := 7) (fs := [(2, 3), (3, 1), (5, 2), (326149, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime326149, by decide +kernel⟩

private theorem prime232999549 : Nat.Prime 232999549 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (199, 1), (97571, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime199, by decide +kernel⟩
    · exact ⟨prime97571, by decide +kernel⟩

private theorem prime240115241 : Nat.Prime 240115241 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 1), (6002881, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime6002881, by decide +kernel⟩

private theorem prime275803663 : Nat.Prime 275803663 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (257, 1), (383, 1), (467, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime257, by decide +kernel⟩
    · exact ⟨prime383, by decide +kernel⟩
    · exact ⟨prime467, by decide +kernel⟩

private theorem prime339481237 : Nat.Prime 339481237 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (28290103, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime28290103, by decide +kernel⟩

private theorem prime379322299 : Nat.Prime 379322299 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 3), (37, 1), (189851, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime189851, by decide +kernel⟩

private theorem prime588766777 : Nat.Prime 588766777 := by
  apply certify (a := 5) (fs := [(2, 3), (3, 1), (13, 1), (79, 1), (23887, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime79, by decide +kernel⟩
    · exact ⟨prime23887, by decide +kernel⟩

private theorem prime702912373 : Nat.Prime 702912373 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (3082949, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime3082949, by decide +kernel⟩

private theorem prime703919107 : Nat.Prime 703919107 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 3), (11, 1), (19, 1), (97, 1), (643, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩
    · exact ⟨prime643, by decide +kernel⟩

private theorem prime757529251 : Nat.Prime 757529251 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (5, 3), (151, 1), (6689, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime151, by decide +kernel⟩
    · exact ⟨prime6689, by decide +kernel⟩

private theorem prime842218423 : Nat.Prime 842218423 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (140369737, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime140369737, by decide +kernel⟩

private theorem prime872067667 : Nat.Prime 872067667 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (8549683, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime8549683, by decide +kernel⟩

private theorem prime886905583 : Nat.Prime 886905583 := by
  apply certify (a := 6) (fs := [(2, 1), (3, 1), (59, 1), (2505383, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩
    · exact ⟨prime2505383, by decide +kernel⟩

private theorem prime930236639 : Nat.Prime 930236639 := by
  apply certify (a := 13) (fs := [(2, 1), (691, 1), (673109, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime691, by decide +kernel⟩
    · exact ⟨prime673109, by decide +kernel⟩

private theorem prime1103214653 : Nat.Prime 1103214653 := by
  apply certify (a := 2) (fs := [(2, 2), (275803663, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime275803663, by decide +kernel⟩

private theorem prime1137100031 : Nat.Prime 1137100031 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (11, 1), (19, 1), (193, 1), (2819, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime193, by decide +kernel⟩
    · exact ⟨prime2819, by decide +kernel⟩

private theorem prime1137100033 : Nat.Prime 1137100033 := by
  apply certify (a := 5) (fs := [(2, 8), (3, 8), (677, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime677, by decide +kernel⟩

private theorem prime1212128999 : Nat.Prime 1212128999 := by
  apply certify (a := 7) (fs := [(2, 1), (173, 1), (3503263, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime173, by decide +kernel⟩
    · exact ⟨prime3503263, by decide +kernel⟩

private theorem prime1982397133 : Nat.Prime 1982397133 := by
  apply certify (a := 7) (fs := [(2, 2), (3, 3), (17, 1), (107, 1), (10091, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime107, by decide +kernel⟩
    · exact ⟨prime10091, by decide +kernel⟩

private theorem prime2201281501 : Nat.Prime 2201281501 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (5, 3), (11, 1), (89, 1), (1499, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩
    · exact ⟨prime1499, by decide +kernel⟩

private theorem prime3298622903 : Nat.Prime 3298622903 := by
  apply certify (a := 5) (fs := [(2, 1), (47, 1), (35091733, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩
    · exact ⟨prime35091733, by decide +kernel⟩

private theorem prime3790596323 : Nat.Prime 3790596323 := by
  apply certify (a := 2) (fs := [(2, 1), (29, 1), (65355109, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime65355109, by decide +kernel⟩

private theorem prime4277588141 : Nat.Prime 4277588141 := by
  apply certify (a := 3) (fs := [(2, 2), (5, 1), (7, 1), (30554201, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime30554201, by decide +kernel⟩

private theorem prime6498298109 : Nat.Prime 6498298109 := by
  apply certify (a := 2) (fs := [(2, 2), (67, 1), (97, 1), (249973, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime67, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩
    · exact ⟨prime249973, by decide +kernel⟩

private theorem prime7550982787 : Nat.Prime 7550982787 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (4271, 1), (17333, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime4271, by decide +kernel⟩
    · exact ⟨prime17333, by decide +kernel⟩

private theorem prime8293943807 : Nat.Prime 8293943807 := by
  apply certify (a := 5) (fs := [(2, 1), (9677, 1), (428539, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime9677, by decide +kernel⟩
    · exact ⟨prime428539, by decide +kernel⟩

private theorem prime8293943809 : Nat.Prime 8293943809 := by
  apply certify (a := 13) (fs := [(2, 9), (3, 9), (823, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime823, by decide +kernel⟩

private theorem prime10740275129 : Nat.Prime 10740275129 := by
  apply certify (a := 3) (fs := [(2, 3), (11, 1), (31, 1), (3937051, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime3937051, by decide +kernel⟩

private theorem prime12880158293 : Nat.Prime 12880158293 := by
  apply certify (a := 2) (fs := [(2, 2), (19, 1), (433, 1), (391399, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime433, by decide +kernel⟩
    · exact ⟨prime391399, by decide +kernel⟩

private theorem prime13725821951 : Nat.Prime 13725821951 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 2), (31, 1), (59, 1), (150091, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩
    · exact ⟨prime150091, by decide +kernel⟩

private theorem prime13725821953 : Nat.Prime 13725821953 := by
  apply certify (a := 5) (fs := [(2, 10), (3, 10), (227, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime227, by decide +kernel⟩

private theorem prime14070595489 : Nat.Prime 14070595489 := by
  apply certify (a := 7) (fs := [(2, 5), (3, 1), (109, 1), (1344667, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime109, by decide +kernel⟩
    · exact ⟨prime1344667, by decide +kernel⟩

private theorem prime35373173767 : Nat.Prime 35373173767 := by
  apply certify (a := 5) (fs := [(2, 1), (3, 1), (7, 1), (842218423, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime842218423, by decide +kernel⟩

private theorem prime45116171267 : Nat.Prime 45116171267 := by
  apply certify (a := 2) (fs := [(2, 1), (9433, 1), (2391401, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime9433, by decide +kernel⟩
    · exact ⟨prime2391401, by decide +kernel⟩

private theorem prime66810341107 : Nat.Prime 66810341107 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 4), (127, 1), (293, 1), (11083, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime127, by decide +kernel⟩
    · exact ⟨prime293, by decide +kernel⟩
    · exact ⟨prime11083, by decide +kernel⟩

private theorem prime209314837583 : Nat.Prime 209314837583 := by
  apply certify (a := 5) (fs := [(2, 1), (157, 1), (191, 1), (1409, 1), (2477, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime157, by decide +kernel⟩
    · exact ⟨prime191, by decide +kernel⟩
    · exact ⟨prime1409, by decide +kernel⟩
    · exact ⟨prime2477, by decide +kernel⟩

private theorem prime222031798271 : Nat.Prime 222031798271 := by
  apply certify (a := 23) (fs := [(2, 1), (5, 1), (71209, 1), (311803, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime71209, by decide +kernel⟩
    · exact ⟨prime311803, by decide +kernel⟩

private theorem prime222031798273 : Nat.Prime 222031798273 := by
  apply certify (a := 5) (fs := [(2, 13), (3, 13), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime274449228773 : Nat.Prime 274449228773 := by
  apply certify (a := 2) (fs := [(2, 2), (23, 1), (43, 1), (69375437, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime43, by decide +kernel⟩
    · exact ⟨prime69375437, by decide +kernel⟩

private theorem prime340448626433 : Nat.Prime 340448626433 := by
  apply certify (a := 3) (fs := [(2, 8), (29, 1), (45857843, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime45857843, by decide +kernel⟩

private theorem prime481729142639 : Nat.Prime 481729142639 := by
  apply certify (a := 19) (fs := [(2, 1), (19, 2), (14153, 1), (47143, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime14153, by decide +kernel⟩
    · exact ⟨prime47143, by decide +kernel⟩

private theorem prime691853985791 : Nat.Prime 691853985791 := by
  apply certify (a := 13) (fs := [(2, 1), (5, 1), (11, 1), (47, 1), (133820887, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime47, by decide +kernel⟩
    · exact ⟨prime133820887, by decide +kernel⟩

private theorem prime691853985793 : Nat.Prime 691853985793 := by
  apply certify (a := 7) (fs := [(2, 11), (3, 11), (1907, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1907, by decide +kernel⟩

private theorem prime812405514029 : Nat.Prime 812405514029 := by
  apply certify (a := 2) (fs := [(2, 2), (229, 1), (886905583, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime229, by decide +kernel⟩
    · exact ⟨prime886905583, by decide +kernel⟩

private theorem prime1418701727717 : Nat.Prime 1418701727717 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 2), (13, 1), (503, 1), (1106939, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime503, by decide +kernel⟩
    · exact ⟨prime1106939, by decide +kernel⟩

private theorem prime1624811028059 : Nat.Prime 1624811028059 := by
  apply certify (a := 2) (fs := [(2, 1), (812405514029, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime812405514029, by decide +kernel⟩

private theorem prime2288682686489 : Nat.Prime 2288682686489 := by
  apply certify (a := 3) (fs := [(2, 3), (11, 1), (37, 1), (702912373, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime702912373, by decide +kernel⟩

private theorem prime2400990916607 : Nat.Prime 2400990916607 := by
  apply certify (a := 5) (fs := [(2, 1), (2039, 1), (588766777, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime2039, by decide +kernel⟩
    · exact ⟨prime588766777, by decide +kernel⟩

private theorem prime2400990916609 : Nat.Prime 2400990916609 := by
  apply certify (a := 14) (fs := [(2, 12), (3, 12), (1103, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1103, by decide +kernel⟩

private theorem prime3015210322577 : Nat.Prime 3015210322577 := by
  apply certify (a := 5) (fs := [(2, 4), (29, 1), (6498298109, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime6498298109, by decide +kernel⟩

private theorem prime5305976065051 : Nat.Prime 5305976065051 := by
  apply certify (a := 7) (fs := [(2, 1), (3, 1), (5, 2), (35373173767, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime35373173767, by decide +kernel⟩

private theorem prime5680611809107 : Nat.Prime 5680611809107 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (1709, 1), (42614603, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime1709, by decide +kernel⟩
    · exact ⟨prime42614603, by decide +kernel⟩

private theorem prime12773358747647 : Nat.Prime 12773358747647 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (160933, 1), (5669333, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime160933, by decide +kernel⟩
    · exact ⟨prime5669333, by decide +kernel⟩

private theorem prime12773358747649 : Nat.Prime 12773358747649 := by
  apply certify (a := 13) (fs := [(2, 14), (3, 14), (163, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime163, by decide +kernel⟩

private theorem prime19912463698817 : Nat.Prime 19912463698817 := by
  apply certify (a := 3) (fs := [(2, 7), (13, 1), (17, 1), (703919107, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime703919107, by decide +kernel⟩

private theorem prime22478909533363 : Nat.Prime 22478909533363 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 2), (53, 1), (106279, 1), (221707, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩
    · exact ⟨prime106279, by decide +kernel⟩
    · exact ⟨prime221707, by decide +kernel⟩

private theorem prime95271546418583 : Nat.Prime 95271546418583 := by
  apply certify (a := 5) (fs := [(2, 1), (23, 1), (31, 1), (66810341107, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime66810341107, by decide +kernel⟩

private theorem prime131735629811041 : Nat.Prime 131735629811041 := by
  apply certify (a := 23) (fs := [(2, 5), (3, 1), (5, 1), (274449228773, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime274449228773, by decide +kernel⟩

private theorem prime159057130654997 : Nat.Prime 159057130654997 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 1), (5680611809107, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime5680611809107, by decide +kernel⟩

private theorem prime468868466619187 : Nat.Prime 468868466619187 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (23, 1), (2803, 1), (1212128999, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime2803, by decide +kernel⟩
    · exact ⟨prime1212128999, by decide +kernel⟩

private theorem prime1266208163463167 : Nat.Prime 1266208163463167 := by
  apply certify (a := 7) (fs := [(2, 1), (7, 1), (11, 1), (19, 1), (41, 1), (773, 1), (13654237, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩
    · exact ⟨prime773, by decide +kernel⟩
    · exact ⟨prime13654237, by decide +kernel⟩

private theorem prime1266208163463169 : Nat.Prime 1266208163463169 := by
  apply certify (a := 17) (fs := [(2, 15), (3, 15), (2693, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2693, by decide +kernel⟩

private theorem prime2750126148300103 : Nat.Prime 2750126148300103 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (13, 2), (167, 1), (2081, 1), (709469, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime167, by decide +kernel⟩
    · exact ⟨prime2081, by decide +kernel⟩
    · exact ⟨prime709469, by decide +kernel⟩

private theorem prime3422006317744127 : Nat.Prime 3422006317744127 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (64483, 1), (3790596323, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime64483, by decide +kernel⟩
    · exact ⟨prime3790596323, by decide +kernel⟩

private theorem prime3422006317744129 : Nat.Prime 3422006317744129 := by
  apply certify (a := 7) (fs := [(2, 16), (3, 16), (1213, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1213, by decide +kernel⟩

private theorem prime4688684666191871 : Nat.Prime 4688684666191871 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 1), (468868466619187, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime468868466619187, by decide +kernel⟩

private theorem prime4688684666191873 : Nat.Prime 4688684666191873 := by
  apply certify (a := 10) (fs := [(2, 17), (3, 17), (277, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime277, by decide +kernel⟩

private theorem prime14274005667079519 : Nat.Prime 14274005667079519 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 2), (263, 1), (3015210322577, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime263, by decide +kernel⟩
    · exact ⟨prime3015210322577, by decide +kernel⟩

private theorem prime28522166948818229 : Nat.Prime 28522166948818229 := by
  apply certify (a := 2) (fs := [(2, 2), (7, 1), (73, 1), (7039, 1), (1982397133, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime73, by decide +kernel⟩
    · exact ⟨prime7039, by decide +kernel⟩
    · exact ⟨prime1982397133, by decide +kernel⟩

private theorem prime34982342645942779 : Nat.Prime 34982342645942779 := by
  apply certify (a := 14) (fs := [(2, 1), (3, 1), (414367, 1), (14070595489, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime414367, by decide +kernel⟩
    · exact ⟨prime14070595489, by decide +kernel⟩

private theorem prime213258102793052411 : Nat.Prime 213258102793052411 := by
  apply certify (a := 6) (fs := [(2, 1), (5, 1), (401, 1), (7043, 1), (7550982787, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime401, by decide +kernel⟩
    · exact ⟨prime7043, by decide +kernel⟩
    · exact ⟨prime7550982787, by decide +kernel⟩

private theorem prime281016400101507071 : Nat.Prime 281016400101507071 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (5279, 1), (51871, 1), (102523, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime5279, by decide +kernel⟩
    · exact ⟨prime51871, by decide +kernel⟩
    · exact ⟨prime102523, by decide +kernel⟩

private theorem prime281016400101507073 : Nat.Prime 281016400101507073 := by
  apply certify (a := 5) (fs := [(2, 18), (3, 18), (2767, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2767, by decide +kernel⟩

private theorem prime288267249804905549 : Nat.Prime 288267249804905549 := by
  apply certify (a := 2) (fs := [(2, 2), (1597361, 1), (45116171267, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1597361, by decide +kernel⟩
    · exact ⟨prime45116171267, by decide +kernel⟩

private theorem prime363016651575613597 : Nat.Prime 363016651575613597 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (11, 1), (2750126148300103, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime2750126148300103, by decide +kernel⟩

private theorem prime540502089389309951 : Nat.Prime 540502089389309951 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 2), (7, 1), (17, 1), (19, 1), (89, 1), (210361, 1), (255371, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩
    · exact ⟨prime210361, by decide +kernel⟩
    · exact ⟨prime255371, by decide +kernel⟩

private theorem prime540502089389309953 : Nat.Prime 540502089389309953 := by
  apply certify (a := 5) (fs := [(2, 19), (3, 19), (887, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime887, by decide +kernel⟩

private theorem prime672910217049994421 : Nat.Prime 672910217049994421 := by
  apply certify (a := 2) (fs := [(2, 2), (5, 1), (7, 1), (373171, 1), (12880158293, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime373171, by decide +kernel⟩
    · exact ⟨prime12880158293, by decide +kernel⟩

private theorem prime5599393185473968253 : Nat.Prime 5599393185473968253 := by
  apply certify (a := 2) (fs := [(2, 2), (19, 1), (29, 1), (157, 1), (207673, 1), (77920133, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime157, by decide +kernel⟩
    · exact ⟨prime207673, by decide +kernel⟩
    · exact ⟨prime77920133, by decide +kernel⟩

private theorem prime13148269740180380129 : Nat.Prime 13148269740180380129 := by
  apply certify (a := 3) (fs := [(2, 5), (3119, 1), (131735629811041, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3119, by decide +kernel⟩
    · exact ⟨prime131735629811041, by decide +kernel⟩

private theorem prime16950484112762238943 : Nat.Prime 16950484112762238943 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (31, 1), (2213, 1), (3740903, 1), (11008073, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime31, by decide +kernel⟩
    · exact ⟨prime2213, by decide +kernel⟩
    · exact ⟨prime3740903, by decide +kernel⟩
    · exact ⟨prime11008073, by decide +kernel⟩

private theorem prime22222130998702768127 : Nat.Prime 22222130998702768127 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (17, 1), (29, 1), (269, 1), (1932599, 1), (6193223, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime269, by decide +kernel⟩
    · exact ⟨prime1932599, by decide +kernel⟩
    · exact ⟨prime6193223, by decide +kernel⟩

private theorem prime22222130998702768129 : Nat.Prime 22222130998702768129 := by
  apply certify (a := 7) (fs := [(2, 21), (3, 21), (1013, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1013, by decide +kernel⟩

private theorem prime24136350493978566761 : Nat.Prime 24136350493978566761 := by
  apply certify (a := 3) (fs := [(2, 3), (5, 1), (7, 1), (29, 1), (8731, 1), (340448626433, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime8731, by decide +kernel⟩
    · exact ⟨prime340448626433, by decide +kernel⟩

private theorem prime30539891449846038527 : Nat.Prime 30539891449846038527 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (53, 1), (1831, 1), (22478909533363, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩
    · exact ⟨prime1831, by decide +kernel⟩
    · exact ⟨prime22478909533363, by decide +kernel⟩

private theorem prime30539891449846038529 : Nat.Prime 30539891449846038529 := by
  apply certify (a := 14) (fs := [(2, 20), (3, 20), (8353, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime8353, by decide +kernel⟩

private theorem prime32977864094929251919 : Nat.Prime 32977864094929251919 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (103, 1), (641, 1), (60773, 1), (195689401, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime103, by decide +kernel⟩
    · exact ⟨prime641, by decide +kernel⟩
    · exact ⟨prime60773, by decide +kernel⟩
    · exact ⟨prime195689401, by decide +kernel⟩

private theorem prime38055735705663373039 : Nat.Prime 38055735705663373039 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (53685967, 1), (10740275129, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime53685967, by decide +kernel⟩
    · exact ⟨prime10740275129, by decide +kernel⟩

private theorem prime100376614991689502069 : Nat.Prime 100376614991689502069 := by
  apply certify (a := 2) (fs := [(2, 2), (103, 1), (106451, 1), (2288682686489, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime103, by decide +kernel⟩
    · exact ⟨prime106451, by decide +kernel⟩
    · exact ⟨prime2288682686489, by decide +kernel⟩

private theorem prime101743577070072496127 : Nat.Prime 101743577070072496127 := by
  apply certify (a := 5) (fs := [(2, 1), (29, 1), (1079633, 1), (1624811028059, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime1079633, by decide +kernel⟩
    · exact ⟨prime1624811028059, by decide +kernel⟩

private theorem prime101743577070072496129 : Nat.Prime 101743577070072496129 := by
  apply certify (a := 11) (fs := [(2, 22), (3, 22), (773, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime773, by decide +kernel⟩

private theorem prime203405809353146867317 : Nat.Prime 203405809353146867317 := by
  apply certify (a := 2) (fs := [(2, 2), (3, 1), (16950484112762238943, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime16950484112762238943, by decide +kernel⟩

private theorem prime1220434856118881203903 : Nat.Prime 1220434856118881203903 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (203405809353146867317, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime203405809353146867317, by decide +kernel⟩

private theorem prime5502050464014450819071 : Nat.Prime 5502050464014450819071 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (13, 1), (593, 1), (1123, 1), (19267, 1), (3298622903, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime593, by decide +kernel⟩
    · exact ⟨prime1123, by decide +kernel⟩
    · exact ⟨prime19267, by decide +kernel⟩
    · exact ⟨prime3298622903, by decide +kernel⟩

private theorem prime5502050464014450819073 : Nat.Prime 5502050464014450819073 := by
  apply certify (a := 5) (fs := [(2, 23), (3, 23), (6967, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime6967, by decide +kernel⟩

private theorem prime6742716644431660843007 : Nat.Prime 6742716644431660843007 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (339481237, 1), (1418701727717, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime339481237, by decide +kernel⟩
    · exact ⟨prime1418701727717, by decide +kernel⟩

private theorem prime6742716644431660843009 : Nat.Prime 6742716644431660843009 := by
  apply certify (a := 7) (fs := [(2, 24), (3, 24), (1423, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime1423, by decide +kernel⟩

private theorem prime15679815002437447336087 : Nat.Prime 15679815002437447336087 := by
  apply certify (a := 10) (fs := [(2, 1), (3, 2), (41, 1), (2029, 1), (21737, 1), (481729142639, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩
    · exact ⟨prime2029, by decide +kernel⟩
    · exact ⟨prime21737, by decide +kernel⟩
    · exact ⟨prime481729142639, by decide +kernel⟩

private theorem prime49628570490943718460001 : Nat.Prime 49628570490943718460001 := by
  apply certify (a := 19) (fs := [(2, 5), (3, 1), (5, 4), (29, 1), (28522166948818229, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime28522166948818229, by decide +kernel⟩

private theorem prime73719736861607715667967 : Nat.Prime 73719736861607715667967 := by
  apply certify (a := 5) (fs := [(2, 1), (127867, 1), (288267249804905549, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime127867, by decide +kernel⟩
    · exact ⟨prime288267249804905549, by decide +kernel⟩

private theorem prime73719736861607715667969 : Nat.Prime 73719736861607715667969 := by
  apply certify (a := 14) (fs := [(2, 25), (3, 25), (2593, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2593, by decide +kernel⟩

private theorem prime110550651975436636124633 : Nat.Prime 110550651975436636124633 := by
  apply certify (a := 3) (fs := [(2, 3), (1051, 1), (13148269740180380129, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1051, by decide +kernel⟩
    · exact ⟨prime13148269740180380129, by decide +kernel⟩

private theorem prime160687987945162672177151 : Nat.Prime 160687987945162672177151 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 2), (11, 1), (29, 1), (223, 1), (215833, 1), (209314837583, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime223, by decide +kernel⟩
    · exact ⟨prime215833, by decide +kernel⟩
    · exact ⟨prime209314837583, by decide +kernel⟩

private theorem prime160687987945162672177153 : Nat.Prime 160687987945162672177153 := by
  apply certify (a := 5) (fs := [(2, 27), (3, 27), (157, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime157, by decide +kernel⟩

private theorem prime528325425595545018300649 : Nat.Prime 528325425595545018300649 := by
  apply certify (a := 17) (fs := [(2, 3), (3, 2), (79, 1), (223, 1), (313, 1), (604529, 1), (2201281501, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime79, by decide +kernel⟩
    · exact ⟨prime223, by decide +kernel⟩
    · exact ⟨prime313, by decide +kernel⟩
    · exact ⟨prime604529, by decide +kernel⟩
    · exact ⟨prime2201281501, by decide +kernel⟩

private theorem prime766419605190697193109977 : Nat.Prime 766419605190697193109977 := by
  apply certify (a := 3) (fs := [(2, 3), (7, 1), (23, 1), (1447, 1), (1831, 1), (2711, 1), (61637, 1), (1344073, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime1447, by decide +kernel⟩
    · exact ⟨prime1831, by decide +kernel⟩
    · exact ⟨prime2711, by decide +kernel⟩
    · exact ⟨prime61637, by decide +kernel⟩
    · exact ⟨prime1344073, by decide +kernel⟩

private theorem prime964152992741239154758819 : Nat.Prime 964152992741239154758819 := by
  apply certify (a := 10) (fs := [(2, 1), (3, 1), (6719, 1), (1201061, 1), (19912463698817, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime6719, by decide +kernel⟩
    · exact ⟨prime1201061, by decide +kernel⟩
    · exact ⟨prime19912463698817, by decide +kernel⟩

private theorem prime1644919604835672662212607 : Nat.Prime 1644919604835672662212607 := by
  apply certify (a := 5) (fs := [(2, 1), (11, 1), (23, 1), (4831, 1), (672910217049994421, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime4831, by decide +kernel⟩
    · exact ⟨prime672910217049994421, by decide +kernel⟩

private theorem prime1644919604835672662212609 : Nat.Prime 1644919604835672662212609 := by
  apply certify (a := 7) (fs := [(2, 26), (3, 26), (9643, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime9643, by decide +kernel⟩

private theorem prime3187243976820718818762329 : Nat.Prime 3187243976820718818762329 := by
  apply certify (a := 3) (fs := [(2, 3), (19, 2), (29, 1), (38055735705663373039, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime38055735705663373039, by decide +kernel⟩

private theorem prime4681277098540852173125579 : Nat.Prime 4681277098540852173125579 := by
  apply certify (a := 2) (fs := [(2, 1), (17, 1), (67, 1), (223, 1), (262519, 1), (2137717, 1), (16420819, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime67, by decide +kernel⟩
    · exact ⟨prime223, by decide +kernel⟩
    · exact ⟨prime262519, by decide +kernel⟩
    · exact ⟨prime2137717, by decide +kernel⟩
    · exact ⟨prime16420819, by decide +kernel⟩

private theorem prime9690406814425478854606847 : Nat.Prime 9690406814425478854606847 := by
  apply certify (a := 5) (fs := [(2, 1), (197, 1), (1019, 1), (24136350493978566761, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime197, by decide +kernel⟩
    · exact ⟨prime1019, by decide +kernel⟩
    · exact ⟨prime24136350493978566761, by decide +kernel⟩

private theorem prime9690406814425478854606849 : Nat.Prime 9690406814425478854606849 := by
  apply certify (a := 13) (fs := [(2, 29), (3, 29), (263, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime263, by decide +kernel⟩

private theorem prime67636447747066926342483839 : Nat.Prime 67636447747066926342483839 := by
  apply certify (a := 11) (fs := [(2, 1), (89, 1), (131, 1), (6959, 1), (97441439, 1), (4277588141, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime89, by decide +kernel⟩
    · exact ⟨prime131, by decide +kernel⟩
    · exact ⟨prime6959, by decide +kernel⟩
    · exact ⟨prime97441439, by decide +kernel⟩
    · exact ⟨prime4277588141, by decide +kernel⟩

private theorem prime85799405068354979583156787 : Nat.Prime 85799405068354979583156787 := by
  apply certify (a := 2) (fs := [(2, 1), (3, 1), (87221, 1), (1030763, 1), (159057130654997, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime87221, by decide +kernel⟩
    · exact ⟨prime1030763, by decide +kernel⟩
    · exact ⟨prime159057130654997, by decide +kernel⟩

private theorem prime110616792109154721551351807 : Nat.Prime 110616792109154721551351807 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (23, 1), (947, 1), (32977864094929251919, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime947, by decide +kernel⟩
    · exact ⟨prime32977864094929251919, by decide +kernel⟩

private theorem prime110616792109154721551351809 : Nat.Prime 110616792109154721551351809 := by
  apply certify (a := 17) (fs := [(2, 28), (3, 28), (18013, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime18013, by decide +kernel⟩

private theorem prime472434966443207185831821311 : Nat.Prime 472434966443207185831821311 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (7, 2), (964152992741239154758819, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime964152992741239154758819, by decide +kernel⟩

private theorem prime472434966443207185831821313 : Nat.Prime 472434966443207185831821313 := by
  apply certify (a := 5) (fs := [(2, 30), (3, 30), (2137, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2137, by decide +kernel⟩

private theorem prime851576738764264894629937151 : Nat.Prime 851576738764264894629937151 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 2), (7, 2), (11, 1), (173, 1), (73141, 1), (6583391, 1), (379322299, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime173, by decide +kernel⟩
    · exact ⟨prime73141, by decide +kernel⟩
    · exact ⟨prime6583391, by decide +kernel⟩
    · exact ⟨prime379322299, by decide +kernel⟩

private theorem prime851576738764264894629937153 : Nat.Prime 851576738764264894629937153 := by
  apply certify (a := 7) (fs := [(2, 32), (3, 32), (107, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime107, by decide +kernel⟩

private theorem prime3763120261486323218169987071 : Nat.Prime 3763120261486323218169987071 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (491, 1), (766419605190697193109977, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime491, by decide +kernel⟩
    · exact ⟨prime766419605190697193109977, by decide +kernel⟩

private theorem prime3763120261486323218169987073 : Nat.Prime 3763120261486323218169987073 := by
  apply certify (a := 5) (fs := [(2, 31), (3, 31), (2837, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2837, by decide +kernel⟩

private theorem prime29224203595723184047487188991 : Nat.Prime 29224203595723184047487188991 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 1), (113, 1), (199, 1), (33057823, 1), (45747881, 1), (85934179, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime113, by decide +kernel⟩
    · exact ⟨prime199, by decide +kernel⟩
    · exact ⟨prime33057823, by decide +kernel⟩
    · exact ⟨prime45747881, by decide +kernel⟩
    · exact ⟨prime85934179, by decide +kernel⟩

private theorem prime29224203595723184047487188993 : Nat.Prime 29224203595723184047487188993 := by
  apply certify (a := 7) (fs := [(2, 35), (3, 35), (17, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩

private theorem prime165556068409105031197121052671 : Nat.Prime 165556068409105031197121052671 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (9007, 1), (128771299, 1), (14274005667079519, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime9007, by decide +kernel⟩
    · exact ⟨prime128771299, by decide +kernel⟩
    · exact ⟨prime14274005667079519, by decide +kernel⟩

private theorem prime165556068409105031197121052673 : Nat.Prime 165556068409105031197121052673 := by
  apply certify (a := 7) (fs := [(2, 33), (3, 33), (3467, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime3467, by decide +kernel⟩

private theorem prime3264228936922296429931583766527 : Nat.Prime 3264228936922296429931583766527 := by
  apply certify (a := 5) (fs := [(2, 1), (23, 1), (307, 1), (72421, 1), (91237, 1), (34982342645942779, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime307, by decide +kernel⟩
    · exact ⟨prime72421, by decide +kernel⟩
    · exact ⟨prime91237, by decide +kernel⟩
    · exact ⟨prime34982342645942779, by decide +kernel⟩

private theorem prime3264228936922296429931583766529 : Nat.Prime 3264228936922296429931583766529 := by
  apply certify (a := 11) (fs := [(2, 34), (3, 34), (11393, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime11393, by decide +kernel⟩

private theorem prime5041916239436812020224625431269 : Nat.Prime 5041916239436812020224625431269 := by
  apply certify (a := 6) (fs := [(2, 2), (3, 1), (59, 1), (83, 1), (85799405068354979583156787, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩
    · exact ⟨prime83, by decide +kernel⟩
    · exact ⟨prime85799405068354979583156787, by decide +kernel⟩

private theorem prime6537450276848348679491913186649 : Nat.Prime 6537450276848348679491913186649 := by
  apply certify (a := 7) (fs := [(2, 3), (3, 2), (41, 1), (101, 1), (151, 1), (25933, 1), (5599393185473968253, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime41, by decide +kernel⟩
    · exact ⟨prime101, by decide +kernel⟩
    · exact ⟨prime151, by decide +kernel⟩
    · exact ⟨prime25933, by decide +kernel⟩
    · exact ⟨prime5599393185473968253, by decide +kernel⟩

private theorem prime15168977765453429117638377858361 : Nat.Prime 15168977765453429117638377858361 := by
  apply certify (a := 43) (fs := [(2, 3), (3, 3), (5, 1), (13, 1), (29, 1), (337, 1), (110550651975436636124633, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime337, by decide +kernel⟩
    · exact ⟨prime110550651975436636124633, by decide +kernel⟩

private theorem prime28643157665408217211719502528511 : Nat.Prime 28643157665408217211719502528511 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (37, 1), (146527, 1), (528325425595545018300649, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime146527, by decide +kernel⟩
    · exact ⟨prime528325425595545018300649, by decide +kernel⟩

private theorem prime28643157665408217211719502528513 : Nat.Prime 28643157665408217211719502528513 := by
  apply certify (a := 5) (fs := [(2, 36), (3, 36), (2777, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2777, by decide +kernel⟩

private theorem prime30610640597777058344035933917671 : Nat.Prime 30610640597777058344035933917671 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (11, 1), (6983, 1), (32653, 1), (1220434856118881203903, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime6983, by decide +kernel⟩
    · exact ⟨prime32653, by decide +kernel⟩
    · exact ⟨prime1220434856118881203903, by decide +kernel⟩

private theorem prime765722268190340377876713154019327 : Nat.Prime 765722268190340377876713154019327 := by
  apply certify (a := 5) (fs := [(2, 1), (1019, 1), (23962171, 1), (15679815002437447336087, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime1019, by decide +kernel⟩
    · exact ⟨prime23962171, by decide +kernel⟩
    · exact ⟨prime15679815002437447336087, by decide +kernel⟩

private theorem prime765722268190340377876713154019329 : Nat.Prime 765722268190340377876713154019329 := by
  apply certify (a := 17) (fs := [(2, 37), (3, 37), (12373, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime12373, by decide +kernel⟩

private theorem prime1595181610388730419985856653756937 : Nat.Prime 1595181610388730419985856653756937 := by
  apply certify (a := 7) (fs := [(2, 3), (3, 2), (103, 1), (45949, 1), (4681277098540852173125579, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime103, by decide +kernel⟩
    · exact ⟨prime45949, by decide +kernel⟩
    · exact ⟨prime4681277098540852173125579, by decide +kernel⟩

private theorem prime2432119791082883758913062576183321 : Nat.Prime 2432119791082883758913062576183321 := by
  apply certify (a := 17) (fs := [(2, 3), (3, 2), (5, 1), (7, 1), (240115241, 1), (757529251, 1), (5305976065051, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime240115241, by decide +kernel⟩
    · exact ⟨prime757529251, by decide +kernel⟩
    · exact ⟨prime5305976065051, by decide +kernel⟩

private theorem prime3678660233231246483613317974720511 : Nat.Prime 3678660233231246483613317974720511 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 1), (7, 1), (17, 2), (59, 1), (967, 1), (3187243976820718818762329, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩
    · exact ⟨prime967, by decide +kernel⟩
    · exact ⟨prime3187243976820718818762329, by decide +kernel⟩

private theorem prime3678660233231246483613317974720513 : Nat.Prime 3678660233231246483613317974720513 := by
  apply certify (a := 5) (fs := [(2, 38), (3, 38), (9907, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime9907, by decide +kernel⟩

private theorem prime47013478293113412716589221299617791 : Nat.Prime 47013478293113412716589221299617791 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (17, 1), (37, 1), (97, 1), (911, 1), (232999549, 1), (363016651575613597, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime97, by decide +kernel⟩
    · exact ⟨prime911, by decide +kernel⟩
    · exact ⟨prime232999549, by decide +kernel⟩
    · exact ⟨prime363016651575613597, by decide +kernel⟩

private theorem prime47013478293113412716589221299617793 : Nat.Prime 47013478293113412716589221299617793 := by
  apply certify (a := 17) (fs := [(2, 40), (3, 40), (3517, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime3517, by decide +kernel⟩

private theorem prime61706582707059150412822086168870911 : Nat.Prime 61706582707059150412822086168870911 := by
  apply certify (a := 21) (fs := [(2, 1), (5, 1), (7, 1), (137, 1), (3187, 1), (10181, 1), (929897, 1), (213258102793052411, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime137, by decide +kernel⟩
    · exact ⟨prime3187, by decide +kernel⟩
    · exact ⟨prime10181, by decide +kernel⟩
    · exact ⟨prime929897, by decide +kernel⟩
    · exact ⟨prime213258102793052411, by decide +kernel⟩

private theorem prime61706582707059150412822086168870913 : Nat.Prime 61706582707059150412822086168870913 := by
  apply certify (a := 5) (fs := [(2, 39), (3, 39), (27697, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime27697, by decide +kernel⟩

private theorem prime221927144333883672994260520903114751 : Nat.Prime 221927144333883672994260520903114751 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 3), (29, 1), (30610640597777058344035933917671, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime30610640597777058344035933917671, by decide +kernel⟩

private theorem prime221927144333883672994260520903114753 : Nat.Prime 221927144333883672994260520903114753 := by
  apply certify (a := 5) (fs := [(2, 41), (3, 41), (2767, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime2767, by decide +kernel⟩

private theorem prime2575878768650478792417155670917460787 : Nat.Prime 2575878768650478792417155670917460787 := by
  apply certify (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (17, 1), (37, 1), (53, 1), (347, 1), (461, 1), (34739, 1), (3474871, 1), (95271546418583, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime17, by decide +kernel⟩
    · exact ⟨prime37, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩
    · exact ⟨prime347, by decide +kernel⟩
    · exact ⟨prime461, by decide +kernel⟩
    · exact ⟨prime34739, by decide +kernel⟩
    · exact ⟨prime3474871, by decide +kernel⟩
    · exact ⟨prime95271546418583, by decide +kernel⟩

private theorem prime25758787686504787924171556709174607871 : Nat.Prime 25758787686504787924171556709174607871 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (2575878768650478792417155670917460787, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime2575878768650478792417155670917460787, by decide +kernel⟩

private theorem prime25758787686504787924171556709174607873 : Nat.Prime 25758787686504787924171556709174607873 := by
  apply certify (a := 5) (fs := [(2, 42), (3, 42), (53527, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime53527, by decide +kernel⟩

private theorem prime27417981519361498458716904164774233157 : Nat.Prime 27417981519361498458716904164774233157 := by
  apply certify (a := 2) (fs := [(2, 2), (4297, 1), (1595181610388730419985856653756937, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime4297, by decide +kernel⟩
    · exact ⟨prime1595181610388730419985856653756937, by decide +kernel⟩

private theorem prime38148048974995937532925955937184776191 : Nat.Prime 38148048974995937532925955937184776191 := by
  apply certify (a := 19) (fs := [(2, 1), (5, 1), (13, 1), (44887, 1), (6537450276848348679491913186649, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime13, by decide +kernel⟩
    · exact ⟨prime44887, by decide +kernel⟩
    · exact ⟨prime6537450276848348679491913186649, by decide +kernel⟩

private theorem prime38148048974995937532925955937184776193 : Nat.Prime 38148048974995937532925955937184776193 := by
  apply certify (a := 7) (fs := [(2, 45), (3, 45), (367, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime367, by decide +kernel⟩

private theorem prime64671510819100742420714165991603437567 : Nat.Prime 64671510819100742420714165991603437567 := by
  apply certify (a := 5) (fs := [(2, 1), (7, 1), (29, 1), (10501, 1), (15168977765453429117638377858361, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime7, by decide +kernel⟩
    · exact ⟨prime29, by decide +kernel⟩
    · exact ⟨prime10501, by decide +kernel⟩
    · exact ⟨prime15168977765453429117638377858361, by decide +kernel⟩

private theorem prime64671510819100742420714165991603437569 : Nat.Prime 64671510819100742420714165991603437569 := by
  apply certify (a := 7) (fs := [(2, 44), (3, 44), (3733, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime3733, by decide +kernel⟩

private theorem prime206023140971305262699581118224791502847 : Nat.Prime 206023140971305262699581118224791502847 := by
  apply certify (a := 5) (fs := [(2, 1), (930236639, 1), (1103214653, 1), (100376614991689502069, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime930236639, by decide +kernel⟩
    · exact ⟨prime1103214653, by decide +kernel⟩
    · exact ⟨prime100376614991689502069, by decide +kernel⟩

private theorem prime206023140971305262699581118224791502849 : Nat.Prime 206023140971305262699581118224791502849 := by
  apply certify (a := 11) (fs := [(2, 43), (3, 43), (71353, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime71353, by decide +kernel⟩

private theorem prime33614148157035793654693900498307049848831 : Nat.Prime 33614148157035793654693900498307049848831 := by
  apply certify (a := 13) (fs := [(2, 1), (5, 1), (19, 1), (4087771, 1), (872067667, 1), (49628570490943718460001, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime19, by decide +kernel⟩
    · exact ⟨prime4087771, by decide +kernel⟩
    · exact ⟨prime872067667, by decide +kernel⟩
    · exact ⟨prime49628570490943718460001, by decide +kernel⟩

private theorem prime33614148157035793654693900498307049848833 : Nat.Prime 33614148157035793654693900498307049848833 := by
  apply certify (a := 5) (fs := [(2, 46), (3, 46), (53897, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime53897, by decide +kernel⟩

private theorem prime140259253897843919078824807890332839575551 : Nat.Prime 140259253897843919078824807890332839575551 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 2), (59, 1), (113, 1), (173, 1), (2432119791082883758913062576183321, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime59, by decide +kernel⟩
    · exact ⟨prime113, by decide +kernel⟩
    · exact ⟨prime173, by decide +kernel⟩
    · exact ⟨prime2432119791082883758913062576183321, by decide +kernel⟩

private theorem prime140259253897843919078824807890332839575553 : Nat.Prime 140259253897843919078824807890332839575553 := by
  apply certify (a := 11) (fs := [(2, 48), (3, 48), (6247, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime6247, by decide +kernel⟩

private theorem prime170588512017528700150642615583389444472831 : Nat.Prime 170588512017528700150642615583389444472831 := by
  apply certify (a := 11) (fs := [(2, 1), (5, 1), (11, 2), (191, 1), (2689, 1), (4058443, 1), (67636447747066926342483839, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime191, by decide +kernel⟩
    · exact ⟨prime2689, by decide +kernel⟩
    · exact ⟨prime4058443, by decide +kernel⟩
    · exact ⟨prime67636447747066926342483839, by decide +kernel⟩

private theorem prime170588512017528700150642615583389444472833 : Nat.Prime 170588512017528700150642615583389444472833 := by
  apply certify (a := 5) (fs := [(2, 47), (3, 47), (45587, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime45587, by decide +kernel⟩

private theorem prime11924573686437664186668238525535279936176127 : Nat.Prime 11924573686437664186668238525535279936176127 := by
  apply certify (a := 5) (fs := [(2, 1), (11, 1), (53, 1), (373, 1), (27417981519361498458716904164774233157, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime11, by decide +kernel⟩
    · exact ⟨prime53, by decide +kernel⟩
    · exact ⟨prime373, by decide +kernel⟩
    · exact ⟨prime27417981519361498458716904164774233157, by decide +kernel⟩

private theorem prime11924573686437664186668238525535279936176129 : Nat.Prime 11924573686437664186668238525535279936176129 := by
  apply certify (a := 13) (fs := [(2, 50), (3, 50), (14753, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime14753, by decide +kernel⟩

private theorem prime17884166258731613733133547322968064783286271 : Nat.Prime 17884166258731613733133547322968064783286271 := by
  apply certify (a := 7) (fs := [(2, 1), (5, 1), (23, 1), (211, 1), (73090811, 1), (5041916239436812020224625431269, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime5, by decide +kernel⟩
    · exact ⟨prime23, by decide +kernel⟩
    · exact ⟨prime211, by decide +kernel⟩
    · exact ⟨prime73090811, by decide +kernel⟩
    · exact ⟨prime5041916239436812020224625431269, by decide +kernel⟩

private theorem prime17884166258731613733133547322968064783286273 : Nat.Prime 17884166258731613733133547322968064783286273 := by
  apply certify (a := 5) (fs := [(2, 49), (3, 49), (132757, 1)]) (by decide) (by decide +kernel)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, by decide +kernel⟩
    · exact ⟨prime3, by decide +kernel⟩
    · exact ⟨prime132757, by decide +kernel⟩

end OMA.A225057

-- Credit: @AlbertYe2
/-- Explicit Lucas certificates for the 50 prime triples. -/
theorem OMA.solution : OMA.R_oeis_a225057_R1.H1 := by
  intro n hn h50
  interval_cases n
  · exact ⟨2, Nat.prime_two, OMA.A225057.prime11, OMA.A225057.prime13⟩
  · exact ⟨2, Nat.prime_two, OMA.A225057.prime71, OMA.A225057.prime73⟩
  · exact ⟨2, Nat.prime_two, OMA.A225057.prime431, OMA.A225057.prime433⟩
  · exact ⟨2, Nat.prime_two, OMA.A225057.prime2591, OMA.A225057.prime2593⟩
  · exact ⟨47, OMA.A225057.prime47, OMA.A225057.prime365471, OMA.A225057.prime365473⟩
  · exact ⟨3, OMA.A225057.prime3, OMA.A225057.prime139967, OMA.A225057.prime139969⟩
  · exact ⟨53, OMA.A225057.prime53, OMA.A225057.prime14836607, OMA.A225057.prime14836609⟩
  · exact ⟨677, OMA.A225057.prime677, OMA.A225057.prime1137100031, OMA.A225057.prime1137100033⟩
  · exact ⟨823, OMA.A225057.prime823, OMA.A225057.prime8293943807, OMA.A225057.prime8293943809⟩
  · exact ⟨227, OMA.A225057.prime227, OMA.A225057.prime13725821951, OMA.A225057.prime13725821953⟩
  · exact ⟨1907, OMA.A225057.prime1907, OMA.A225057.prime691853985791, OMA.A225057.prime691853985793⟩
  · exact ⟨1103, OMA.A225057.prime1103, OMA.A225057.prime2400990916607, OMA.A225057.prime2400990916609⟩
  · exact ⟨17, OMA.A225057.prime17, OMA.A225057.prime222031798271, OMA.A225057.prime222031798273⟩
  · exact ⟨163, OMA.A225057.prime163, OMA.A225057.prime12773358747647, OMA.A225057.prime12773358747649⟩
  · exact ⟨2693, OMA.A225057.prime2693, OMA.A225057.prime1266208163463167, OMA.A225057.prime1266208163463169⟩
  · exact ⟨1213, OMA.A225057.prime1213, OMA.A225057.prime3422006317744127, OMA.A225057.prime3422006317744129⟩
  · exact ⟨277, OMA.A225057.prime277, OMA.A225057.prime4688684666191871, OMA.A225057.prime4688684666191873⟩
  · exact ⟨2767, OMA.A225057.prime2767, OMA.A225057.prime281016400101507071, OMA.A225057.prime281016400101507073⟩
  · exact ⟨887, OMA.A225057.prime887, OMA.A225057.prime540502089389309951, OMA.A225057.prime540502089389309953⟩
  · exact ⟨8353, OMA.A225057.prime8353, OMA.A225057.prime30539891449846038527, OMA.A225057.prime30539891449846038529⟩
  · exact ⟨1013, OMA.A225057.prime1013, OMA.A225057.prime22222130998702768127, OMA.A225057.prime22222130998702768129⟩
  · exact ⟨773, OMA.A225057.prime773, OMA.A225057.prime101743577070072496127, OMA.A225057.prime101743577070072496129⟩
  · exact ⟨6967, OMA.A225057.prime6967, OMA.A225057.prime5502050464014450819071, OMA.A225057.prime5502050464014450819073⟩
  · exact ⟨1423, OMA.A225057.prime1423, OMA.A225057.prime6742716644431660843007, OMA.A225057.prime6742716644431660843009⟩
  · exact ⟨2593, OMA.A225057.prime2593, OMA.A225057.prime73719736861607715667967, OMA.A225057.prime73719736861607715667969⟩
  · exact ⟨9643, OMA.A225057.prime9643, OMA.A225057.prime1644919604835672662212607, OMA.A225057.prime1644919604835672662212609⟩
  · exact ⟨157, OMA.A225057.prime157, OMA.A225057.prime160687987945162672177151, OMA.A225057.prime160687987945162672177153⟩
  · exact ⟨18013, OMA.A225057.prime18013, OMA.A225057.prime110616792109154721551351807, OMA.A225057.prime110616792109154721551351809⟩
  · exact ⟨263, OMA.A225057.prime263, OMA.A225057.prime9690406814425478854606847, OMA.A225057.prime9690406814425478854606849⟩
  · exact ⟨2137, OMA.A225057.prime2137, OMA.A225057.prime472434966443207185831821311, OMA.A225057.prime472434966443207185831821313⟩
  · exact ⟨2837, OMA.A225057.prime2837, OMA.A225057.prime3763120261486323218169987071, OMA.A225057.prime3763120261486323218169987073⟩
  · exact ⟨107, OMA.A225057.prime107, OMA.A225057.prime851576738764264894629937151, OMA.A225057.prime851576738764264894629937153⟩
  · exact ⟨3467, OMA.A225057.prime3467, OMA.A225057.prime165556068409105031197121052671, OMA.A225057.prime165556068409105031197121052673⟩
  · exact ⟨11393, OMA.A225057.prime11393, OMA.A225057.prime3264228936922296429931583766527, OMA.A225057.prime3264228936922296429931583766529⟩
  · exact ⟨17, OMA.A225057.prime17, OMA.A225057.prime29224203595723184047487188991, OMA.A225057.prime29224203595723184047487188993⟩
  · exact ⟨2777, OMA.A225057.prime2777, OMA.A225057.prime28643157665408217211719502528511, OMA.A225057.prime28643157665408217211719502528513⟩
  · exact ⟨12373, OMA.A225057.prime12373, OMA.A225057.prime765722268190340377876713154019327, OMA.A225057.prime765722268190340377876713154019329⟩
  · exact ⟨9907, OMA.A225057.prime9907, OMA.A225057.prime3678660233231246483613317974720511, OMA.A225057.prime3678660233231246483613317974720513⟩
  · exact ⟨27697, OMA.A225057.prime27697, OMA.A225057.prime61706582707059150412822086168870911, OMA.A225057.prime61706582707059150412822086168870913⟩
  · exact ⟨3517, OMA.A225057.prime3517, OMA.A225057.prime47013478293113412716589221299617791, OMA.A225057.prime47013478293113412716589221299617793⟩
  · exact ⟨2767, OMA.A225057.prime2767, OMA.A225057.prime221927144333883672994260520903114751, OMA.A225057.prime221927144333883672994260520903114753⟩
  · exact ⟨53527, OMA.A225057.prime53527, OMA.A225057.prime25758787686504787924171556709174607871, OMA.A225057.prime25758787686504787924171556709174607873⟩
  · exact ⟨71353, OMA.A225057.prime71353, OMA.A225057.prime206023140971305262699581118224791502847, OMA.A225057.prime206023140971305262699581118224791502849⟩
  · exact ⟨3733, OMA.A225057.prime3733, OMA.A225057.prime64671510819100742420714165991603437567, OMA.A225057.prime64671510819100742420714165991603437569⟩
  · exact ⟨367, OMA.A225057.prime367, OMA.A225057.prime38148048974995937532925955937184776191, OMA.A225057.prime38148048974995937532925955937184776193⟩
  · exact ⟨53897, OMA.A225057.prime53897, OMA.A225057.prime33614148157035793654693900498307049848831, OMA.A225057.prime33614148157035793654693900498307049848833⟩
  · exact ⟨45587, OMA.A225057.prime45587, OMA.A225057.prime170588512017528700150642615583389444472831, OMA.A225057.prime170588512017528700150642615583389444472833⟩
  · exact ⟨6247, OMA.A225057.prime6247, OMA.A225057.prime140259253897843919078824807890332839575551, OMA.A225057.prime140259253897843919078824807890332839575553⟩
  · exact ⟨132757, OMA.A225057.prime132757, OMA.A225057.prime17884166258731613733133547322968064783286271, OMA.A225057.prime17884166258731613733133547322968064783286273⟩
  · exact ⟨14753, OMA.A225057.prime14753, OMA.A225057.prime11924573686437664186668238525535279936176127, OMA.A225057.prime11924573686437664186668238525535279936176129⟩
