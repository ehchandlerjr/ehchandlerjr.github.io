# One trunk, several branches

Lean 4 proofs that start with as few assumptions as possible and add each one only when a proof
needs it. No `sorry`. Lean and Mathlib v4.37.1.

| Folder | What it is |
|---|---|
| `Trunk/` | "This can lead to that". Nothing goes in until two branches use it |
| `Warp/` | Space, time and gravity: warp bubbles, time chambers, other localized devices |
| `Nuclear/` | What a nucleus can and cannot release |
| `Thermo/` | Entropy from "can be turned into"; chemical equilibrium at charged surfaces |

- `SANDBOX.md`: plain-language map of what could be built, and what blocks it
- `BOUNDARIES.md`: where impossible stops, dial by dial
- `POSITIVE_ENERGY.md`: slow clocks, tides and heat engines with ordinary matter
- `ADSORPTION.md`: metal ions competing for a surface, one assumption at a time
- `LAZAR.md`: the "element 115" propulsion claims tested against nuclear physics
- `OLD_IDEAS.md`: old rivals of QCD, and a new test of "strong gravity"
- `HIDDEN_FORCES.md`: how strong an undiscovered force could still be
- `HYPOTHESES.md`: every assumption and the evidence that it is needed
- `REVIEW.md`: comparison with the published literature

Build: `lake exe cache get && lake build`
