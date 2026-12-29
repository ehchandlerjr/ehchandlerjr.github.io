# The "element 115" claims against nuclear physics

Bob Lazar has said since 1989 that he worked on a craft powered by a stable form of element 115. This page tests the physics only, not whether he was there. The claim about stable element 115 is well sourced
(Wikipedia, citing the Los Angeles Times, 1993). The reactor details come from later summaries that agree with each other; we have not found the original transcript.

| Claim | Verdict | Why |
|---|---|---|
| Element 115 exists | **True, but no surprise** | Made in Dubna in 2003 and named moscovium. The slot in the periodic table was always there, and stable superheavy elements had been discussed since the 1960s |
| A stable form exists | **Not ruled out, but unsupported** | The five known isotopes last at most 0.65 s. None has the 184 neutrons where more stability is expected. Most estimates for that region are minutes or days; some reach 100 years or even 10⁹ |
| A proton turns it into element 116 | **Allowed** | That is what adding a proton does, given enough energy to get in |
| Element 116 decays and gives off antimatter | **Impossible for antiprotons. Positrons possible, but weak** | See below |
| Heat turned into electricity at nearly 100% | **Impossible with any ordinary cold side** | Carnot's limit; `Thermo/SlowSink.lean` covers slow clocks too |
| The strong force of element 115 reaches outside the atom and is a kind of gravity | **Contradicted** | See below |
| The craft bends space to pull itself along | **No mechanism given** | See `BOUNDARIES.md`. Ordinary matter gives no head start over light, and no antimatter source changes that: antimatter has positive energy |

## Antimatter from decay

An antiproton can only be made together with an extra proton or neutron. That costs about 1,870 MeV. The most that a nucleus of 300 nucleons can give, if it rearranges into the most tightly bound nuclei there
are, is about 930 MeV. **So even complete rearrangement falls short by half** (`no_antiproton` in `Nuclear/Budget.lean`). This holds for any isotope of element 115 or 116 with up to 300 nucleons bound by at
least 7 MeV each, known or not. A real decay gives about 10 MeV. A nucleus could do it only if it were bound by less than about 3.9 MeV per nucleon, half the usual value.

Positrons are antimatter too, and need only about 1 MeV. Some nuclei emit them, and they are used in hospitals. But the energy still comes from the nucleus, so the total can never exceed 0.4% of its mass (`release_share`).

## The strong force as gravity

The force between nucleons fades to nothing beyond about 2.5 × 10⁻¹⁵ m. An atom is some 40,000 times larger. With the usual exponential fall-off, the force at the atom's edge is down by a factor of about 10³⁰⁸⁰⁰.
No amplifier can recover that. Gravity also acts on everything alike, light included; the nuclear force does not.

The ordinary gravity of the fuel is no help either. At 1 m, 223 g (a figure often quoted) pulls with 1.5 × 10⁻¹² g. A pull of 1 g at 5 m takes 3.7 billion tonnes.

## What would change the verdict

- A sample. Any nucleus with 115 protons gives itself away through its X-rays, and a stable one could be weighed.
- For the antiprotons, a violation of energy conservation or of the nucleon count, neither ever seen.
- For the drive, a measured force from it.
