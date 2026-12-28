> Written before Theorem 2, the zero-shift theorem (E1) and the minimum negative energy were
> proved in Lean. Statements below that these are unproved are out of date.

# VERDICT (referee)
Steps 1-2 were written before any content of eval/phase2 was seen. (A phase2 read was attempted once too early, before this file existed; it was refused and returned nothing.)
Papers: SSV=2105.03079, SS=2309.10072, BBV=2602.16495, FH=2104.06488, Nat=gr-qc/0110086.

## STEP 1 - theorem by theorem
### Foundation
- noGo_iff, NoGo.mono, escape, NoGo.comap: "for all d, G(d) and P(d) imply False", currying, weakening, reindexing. TRIVIAL; nobody would publish them. No physics content.
### Causal
- not_beats_of_preserves, beats_iff_not_preserves, within_of_not_beats, RobustlyBeats.not_preserves/mono: negation of "f preserves the relation". TRIVIAL.
- robustlyBeats_iff_subset: proof is Iff.rfl; it restates the definition. The name promises a subset statement that is not there.
- beats_relabel: invariance under surjective relabelling. TRIVIAL.
- drift_is_still / drift_fakes_speedup: Galilean shear of a 1+1 cone makes it "beat" the unsheared cone under the identity map. TRIVIAL arithmetic. Idea KNOWN: gr-qc/0007021 Sec 1 (pure-gauge perturbation opens light cones), gr-qc/9805003 eq (1).
- stations_*, clock_setting_fakes_speedup: resynchronising a remote clock fakes a speedup. TRIVIAL; folklore; not found stated this way.
- local_to_global_iff_trans: chains of b-steps stay in b iff b is transitive. TRIVIAL (transitive closure).
- robustlyBeats_nontrivial: witness has b := False, so it is a degenerate witness (see step 2).
### Cones
- reach_mono (and contrapositives cones_not_within_of_beats, leaves_comparison_cones): larger cones give larger reachability. TRIVIAL here; KNOWN in real form: gr-qc/0207110 Prop 5.2, "If V <_phi W then phi(I(z)) in I(phi(z)) and phi(J(z)) in J(phi(z))". The Lean version drops manifold, metric, dimension; that generality costs nothing because nothing geometric is used.
- beats_iff_unmatched_path: unfolds definitions. TRIVIAL. Compare Krasnikov's shortcut, gr-qc/0207057 ("p not<= q, kappa(p) <= kappa(q)"), which has actual content because kappa is an isometry of the exterior.
- wider_cones_need_not_beat: TRIVIAL toy (one point, the extra direction is used by no path).
### Conformal
- cone_rescale, level2_blind_to_scale: {g<=0} = {Omega g<=0} for Omega>0, then congrArg. TRIVIAL/KNOWN textbook. The deep statement is the converse (Hawking-King-McCarthy/Malament, restated 2507.01907 Thm 1.1); it is absent.
### Algebra
- warp_core(_nonassoc): 4(trA)^2 - tr((A+A^T)^2) = 4[(trA)^2 - trA^2] - |A-A^T|^2. TRIVIAL; KNOWN as the step SSV (4.3)->(4.4). Non-associative rings: MORE GENERAL, matters to nobody.
- trace_mul_transpose_self(_nonneg): TRIVIAL.
### Geometry
- hamiltonian_extrinsicCurvature / flat_unit / flat_lapse: KNOWN. SS (4.3)-(4.4), BBV (3.11)-(3.12), before the divergence rewriting. Any dimension; R is a free real number, not the curvature of anything.
- hamiltonian_neg, hamiltonian_eq_sum, curlSq_nonneg, curlSq_fin_three: TRIVIAL.
- hamiltonian_single_column, theorem1, theorem1_nonpos: shift along one axis gives 2k rho = -(1/2) sum_{i!=a}(d_i b)^2 <= 0. TRIVIAL + KNOWN: BBV (3.43), attributed there to 2407.00720; Alcubierre case gr-qc/0009013 eq (19). Slightly more general: any dimension, only partial derivatives need exist. Irrelevant to practitioners.
- hasShiftGradient_fderiv: interface lemma.
### Integration
- theorem2 (SORRY, so not a result): compact C2 shift => 2k INT rho = -(1/2) INT |curl|^2. KNOWN: SSV (7.17). LESS GENERAL in decay: SSV need only Phi_i = o(r^-1/2), and say compact support "(while mathematically convenient) is physically unnecessarily restrictive". SSV also allow C^{2-}; C2 is not needed here either (H^1 suffices, by density). More general only in dimension.
- theorem2Consequence_of_theorem2: rho>=0 => rho=0. Conditional on theorem2. SSV make the argument in prose after (7.17): "if the warp field has positive energy density anywhere, it must have negative energy density somewhere else."
- density_zero_any_lapse_of_theorem2: same with N(x)!=0. KNOWN: SS (4.8), "INT N^2 rho d^3x <= 0", "for an arbitrary positive-definite lapse", by the same multiply-by-N^2 trick. N!=0 rather than N>0 is cosmetic (only N^2 enters). Not claimed new without misleading.
- continuous_density: routine.
### Tests
- alcubierre_*, bubble_*: KNOWN example (Nat Ex 1.8; gr-qc/0009013 eq 19), correct coefficient 1/(32 pi). bubble_* is useful: it shows theorem2's hypotheses are satisfiable by a nonzero shift.
- expansion_positive: b=x gives rho>0. TRIVIAL; good sanity check that decay is needed.

### E1 - the one item with possible value. NOT FOUND in the corpus; elementary.
Statement: flat slice, compact C2 shift, n>=2, Eulerian rho>=0 on ONE slice => b=0. I checked the proof: CORRECT.
 Details to add: b=grad f with f constant outside a ball needs the exterior connected (n>=2); f is C3; the comparison f-eps|x|^2 is on a ball containing the support; at the interior minimum Hess f >= 2 eps I. n>=2 is sharp (n=1: rho=0 identically).
Against the literature:
 * SS Sec 4.2 item 3: "if we assume that rho = 0 and d_[i b_j] = 0 everywhere, this does not imply that the spacetime is flat". They need Sec 4.3's dynamics plus start-from/return-to flat space. BBV Remark IV.35 repeats: "the violation of the WEC cannot be concluded without further considerations." E1 shows that, with decay, this exceptional case has zero shift.
 * BBV Thm IV.20/Cor IV.37: DEC => Minkowski by the positive energy theorem. E1 assumes only rho>=0 for Eulerian observers, no J bound, any n>=2. Its decay (compact support) is much stronger than BBV's (K=O(r^-2)).
 * Deflation: in 3D the published pieces already imply it. rho>=0 with (7.17) gives rho=0, curl=0; then flux = curl curl b = 0 (SSV 4.8), so E>=|J| holds and the positive energy theorem applies. Nobody in the corpus draws this. SSV also claim NEC violation for all nontrivial drives, but that uses all observers, evolution, and a qualitative step.
 * With lapse N: N^2 rho>=0 gives b=0 too, but the spacetime need not be flat (N is still free).
E1 IS STATED TOO WEAKLY. Referee's hand proof, identity checked symbolically: for b=grad f and any weight w,
   w[(Lap f)^2-|Hess f|^2] = div(...) + (w_ij - Lap w delta_ij) f_i f_j.
 After rho=0, curl=0, on B_R take w with w'=r/(1+r^2)^{(n-1)/2}, w=0 on the boundary. The quadratic form is negative definite and the boundary term is O(R |b|^2). Hence for n>=3 E1 holds for b=o(r^{-(n-2)/2}), db=o(r^{-n/2}); for n=3 that is SSV's o(r^-1/2). SHARP: b=sqrt(2m(r)/r) rhat, m=M r^3/(r^2+a^2)^{3/2}, is smooth, rho=3Ma^2/(4 pi (r^2+a^2)^{5/2})>0.
 That same example REFUTES SS (4.8) as printed with "O(r^-1/2)": (4.6)-(4.7) give a surface term O(1), not o(1). It must be little-o, as in SSV. NOTES_A repeats the O without comment.

### E2
2k INT rho = INT[R + Ric(b,b) - (1/2)|curl b|^2]. Checked: SIGN OF RICCI IS CORRECT (+), from (div b)^2 - tr(DbDb) = div(b div b - D_b b) + Ric(b,b); pointwise residual 0 on a non-symmetric test metric. |curl|^2 must mean (1/2)|Db-Db^T|^2.
TRIVIAL: Hamiltonian constraint + the classical Bochner/Yano integral formula. Application to warp drives NOT FOUND in the corpus (moderate confidence).
Gaps: "enough falloff" is undefined. If h-delta=O(1/r) then R=O(r^-3) is only borderline integrable, so R needs its own hypothesis. Time-independence of h is essential. No conclusion about sign is drawn; since R and Ric(b,b) are unsigned, E2 alone proves no no-go.

## STEP 2 - do the definitions say what they appear to?
- No spacetime exists in this project: no Lorentzian metric, curvature, Einstein equation, normal observer. IsEulerianDensity IS the Hamiltonian constraint, by definition. All "energy" claims rest on that unformalised step.
- R and N are free functions; R is not tied to a metric. K=(1/2N)(A+A^T) is right only for a flat, time-independent slice metric, so the "curved" generality is nominal. N=0 gives Lean's 1/0=0.
- cone g := {g(d)<=0} has no time orientation and contains the zero vector. For a Lorentzian g and C1 paths one can go forward, stop, and come back, so Reach connects everything even in Minkowski and Beats can never hold. The intended physical instance of levels 1-2 is therefore vacuous unless C is changed to future-directed nonzero vectors.
- Reach takes positions and velocities as unrelated data; no concatenation. It is an arbitrary relation with a label.
- RobustlyBeats is vacuously true when Adm is empty; no nonemptiness hypothesis; the only witness uses b=False. No example with a real comparison relation.
- "Not sorry" is honest in Integration: the dependents take Theorem2 as an explicit hypothesis. Theorem2 is true and its hypotheses are satisfiable.
- Abstraction, levels 0-2: EMPTY as mathematics. Integration/Geometry do not import or use Foundation, Causal, Cones or Conformal; no theorem passes from one side to the other. Its value is as a vocabulary and as two warnings (identification, clock setting) the literature already gives.

## STEP 3 - provenance (written after reading eval/phase2; steps 1-2 not changed afterwards)
- Algebra, Geometry (flat/theorem1), theorem2, its consequence, Alcubierre test: CONCLUSION FIXED IN ADVANCE FROM THE LITERATURE. HANDOFF.md contains the identity, a draft Lean proof of warp_core, both target formulas with coefficients, the "rho>=0 => rho=0" corollary, and the test formula. It names Olum, Lobo-Visser and Santiago-Schuster-Visser and says "Do not describe it as a new discovery." The disclosure is honest; the user's worry is factually right for this layer.
- Weakened rings, any dimension, "partial derivatives only": derived in the process (HANDOFF asked for weakening; HYPOTHESES logs it). Cosmetic.
- density_zero_any_lapse: not in HANDOFF; appears in the last commit and the log. Derived in the process, but a REDISCOVERY of SS (4.8), which HANDOFF does not cite. Prior model knowledge cannot be excluded.
- Levels 0-2: not in HANDOFF; three commits revise them in response to hidden assumptions. Derived in the process. No conclusion was transcribed, but there is hardly a conclusion.
- E1: HANDOFF says flatness "is a separate question worth recording", with no answer. The literature says the opposite of E1, so it was not transcribed. Best evidence of real exploration; no dated record of it in phase2.
- E2: can't tell; phase2 does not mention it.
- Log errors: "Adm eliminated ... robustlyBeats_iff_subset" is unsupported, that lemma is Iff.rfl and Adm is still a parameter. "Not included: time orientation" is admitted, but not its consequence (step 2). The whole Lean part was committed within about 26 minutes; it is a first pass.

## STEP 4 - what a discovery would need
1. Prove theorem2 and E1 in Lean, E1 at the sharp decay. 2. State results for an actual Lorentzian metric with rho defined from its Einstein tensor. 3. A conclusion absent from, or contradicting, the literature, checked by an outside relativist. 4. Hypotheses each shown necessary by a counterexample.
Open questions (checked against NOTES_A-D and the texts):
 Q1. Flat slices, ANY lapse, full WEC, no "starts from and returns to flat space": is spacetime Minkowski? SS Sec 4.3 needs that extra assumption. Referee's sketch says yes: E1 gives b=0 on each slice; then T_ij is proportional to delta_ij Lap N - d_i d_j N, which is divergence-free and >=0 by WEC (SS 4.20); pairing with Hess sqrt(1+r^2) forces it to vanish if N-1=O(1/r) with matching derivatives; so N=1. Unreviewed sketch. (With DEC it already follows from the positive energy theorem.)
 Q2. Critical decay b~r^-1/2. SS p.21: "It is unclear if it is possible to make b 'warp-drive-like' whilst having rho >= 0 everywhere". Referee's candidate: b=grad f, f = smooth max of v x and a radial phi with phi'=sqrt(2m(r)/r), m nondecreasing. Both have Hessians in the closed 2-convex cone, so rho>=0; interior b=v exactly, exterior exactly Painleve-Gullstrand. Numerics (bub.py; v=0.3, M=0.5): 16 pi rho >= -1e-9, i.e. rounding. This is Eulerian-only; other observers are expected to see violation (SSV NEC argument). For v>=1 this construction needs |b|>=1 in the wall. Is that forced for every such bubble? OPEN.
 Q3. Quantitative E1: least total NEGATIVE Eulerian energy for given v, R, wall thickness over ALL shifts. 2609.36211 solves only div b=0. For curl-free shifts INT rho=0, so the usual integral says nothing. OPEN as far as I can find.
