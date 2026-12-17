/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil
public import FormalConjectures.Wikipedia.WordRepresentableGraph

/-!
# Representation number of toroidal grid graphs

*Reference:* [Alshammari, Kitaev and Pyatkin, §4, Conjecture 1](https://arxiv.org/abs/2507.16469)
-/

@[expose] public section

namespace Arxiv.«2507.16469»

open WordRepresentableGraph

/-- The toroidal grid is the Cartesian product of two cycle graphs. -/
abbrev toroidalGrid (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (SimpleGraph.cycleGraph m).boxProd (SimpleGraph.cycleGraph n)

local instance (m n : ℕ) : DecidableRel (toroidalGrid m n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((SimpleGraph.cycleGraph m).Adj x.1 y.1 ∧ x.2 = y.2 ∨
      (SimpleGraph.cycleGraph n).Adj x.2 y.2 ∧ x.1 = y.1))

private def vertex (m n : ℕ) [NeZero m] [NeZero n] (i : ℕ) : Fin m × Fin n :=
  (Fin.ofNat m i, Fin.ofNat n (i / m))

/-- The source gives a 3-uniform word for the $3 \times 3$ toroidal grid. -/
@[category test, AMS 5 68]
theorem isKRepresentable_three_three : IsKRepresentable (toroidalGrid 3 3) 3 := by
  refine ⟨([0, 1, 2, 3, 4, 5, 6, 0, 3, 7, 8, 6, 1, 2, 0, 4, 7, 1, 5, 3, 4, 8, 6, 7, 2,
    5, 8] : List ℕ).map (vertex 3 3), by decide, by decide, by decide⟩

/-- The source gives a 3-uniform word for the $3 \times 4$ toroidal grid. -/
@[category test, AMS 5 68]
theorem isKRepresentable_three_four : IsKRepresentable (toroidalGrid 3 4) 3 := by
  refine ⟨([0, 9, 1, 10, 2, 3, 0, 4, 1, 11, 5, 2, 6, 3, 9, 0, 7, 10, 8, 6, 4, 7, 5, 3,
    1, 4, 11, 2, 8, 5, 9, 6, 10, 7, 11, 8] : List ℕ).map (vertex 3 4),
    by decide, by decide, by decide⟩

/-- Alshammari, Kitaev and Pyatkin conjecture that the representation number of a toroidal grid
is at least four when $m,n \ge 3$ and $m+n \ge 8$. The source establishes word-representability
via closure under Cartesian products; monotonicity in the positive multiplicity makes the
lower bound equivalent to the nonexistence of a 3-uniform representation. -/
@[category research open, AMS 5 68]
theorem not_isKRepresentable_three (m n : ℕ) (_hm : 3 ≤ m) (_hn : 3 ≤ n)
    (_hsum : 8 ≤ m + n) : ¬ IsKRepresentable (toroidalGrid m n) 3 := by
  sorry

end Arxiv.«2507.16469»
