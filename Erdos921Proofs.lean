/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos921Proofs.TuckerLemma
public import Erdos921Proofs.KSTUpperBound
public import Erdos921Proofs.SchrijverLowerBound

/-!
# Proof Library Root for Erdős Problem #921

Exports the self-contained combinatorial proofs of:
- Octahedral Tucker's Lemma (`Erdos921Proofs.TuckerLemma`),
- Kierstead–Szemerédi–Trotter (1984) upper bound (`Erdos921Proofs.KSTUpperBound`),
- Schrijver / Meunier stable-Kneser lower bound (`Erdos921Proofs.SchrijverLowerBound`).
-/

@[expose] public section
