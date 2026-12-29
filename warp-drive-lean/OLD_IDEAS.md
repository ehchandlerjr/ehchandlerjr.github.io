# Old rivals of QCD: what was thrown out, and what came back

The question for each old theory of the strong force: does its general claim conflict with QCD, or only the way it was framed? This is a first look, not a full history. Rows marked † are from general knowledge and were not
checked against a source here.

| Old idea | What was wrong | What survived |
|---|---|---|
| Consistency alone fixes everything (S-matrix bootstrap, 1960s) | There are many consistent theories, not one | The method. It now sets limits on all possible theories (2203.02421) |
| Strings between quarks (dual models, around 1970) † | Wrong as a fundamental theory of the strong force | Became string theory, and came back as a tool for the strong force |
| Protons as knots in a meson field (Skyrme, 1961) † | Not fundamental | Shown to follow from QCD when the number of colours is large (Witten, around 1980) |
| Nuclear force from exchanging mesons (Yukawa, 1935) † | Mesons are not fundamental | Follows from QCD at low energy; standard in nuclear physics |
| **Strong gravity**: a second, massive gravity-like field (Isham, Salam and Strathdee, 1971) | See below | See below |
| Long-range strong force (around 1979) | Conflicts with data in its simple forms | Searches for new forces between nuclei continue |

The pattern: the general claim was often fine, and "this is the fundamental theory" was what failed.

## Strong gravity, tested again

**The idea.** Gravity couples to energy and momentum. Perhaps strongly interacting particles feel a second gravity, carried by a heavy spin-2 particle, the f₂ meson. Its range is about 0.15 × 10⁻¹⁵ m, so it never reaches outside a nucleus.

**Two versions, two results** (`numerics/tensor_dominance.py`), using lattice QCD, which did not exist in 1971. The number compared is how a particle's energy-momentum fades with resolution:

| Momentum transfer squared | Idea, for every particle | Pion | Proton |
|---|---|---|---|
| 0.5 GeV² | 0.76 | 0.74 | 0.62 |
| 1 GeV² | 0.62 | 0.59 | 0.42 |
| 2 GeV² | 0.45 | 0.41 | 0.23 |

- **For the pion it works.** Broniowski and Ruiz Arriola (2405.07815) fit a mass of 1.24 ± 0.03 GeV to the lattice data; the real f₂ has 1.275 GeV.
- **As a universal law, like gravity, it fails.** The proton is far from the same curve. The same authors describe it with four spin-2 mesons instead of one (2503.09297).
- **Where it fits in QCD.** Strong gravity looks like QCD with only the lightest spin-2 meson kept. So the two do not conflict in general; the claims that one particle is enough and that it is fundamental do.

**A gap that may be worth a look.** Heavy spin-2 fields were long thought to carry a fatal instability (a ghost). For two interacting metrics this was fixed in 2011 (Hassan and Rosen, 1109.3515), for reasons to do with cosmology. That paper
cites the 1971 one as the origin of two-metric theories. A quick search found nobody applying the repaired theory to the f₂. It could only be a low-energy model, not a rival of QCD, and it may already have been done.

## Polywater

The polymer was not there: the samples were contaminated, as Derjaguin himself wrote in 1973. He is also the D in DLVO, the standard theory of forces between charged surfaces in water. Water close to a surface *is* different: Israelachvili
and Pashley measured a force between mica sheets that rises and falls every 0.25 nm, one water molecule at a time (Nature 306, 249). That did not come from polywater, but it is a real effect in the same place.
