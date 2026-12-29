# The sandbox

## The whole sandbox

**Every possible shape of space and time, for any purpose.** Nothing is ruled out here, because
of how gravity's equation works: pick any smooth shape at all, and the equation tells you what
matter and energy it would need. Every shape is a solution of *something*. The question is only
whether that something can exist.

So nothing is outside the sandbox. Each assumption is a **fence** that keeps part of it. We put up
a fence only when a result needs it, and write down which one.

"Weighted" and "unweighted" versions are not different sandboxes. The main identities
(`master_identity`, `integral_weight_lap`) hold for every weight at once.

## The fences used so far

| Fence | What it keeps out |
|---|---|
| Einstein's equation | Other laws of gravity |
| Space itself is flat ("flat slices") | Curved space, including ordinary planets and stars in their usual description |
| The effect is zero outside a bounded region | Anything with a pull at a distance |
| Smooth (`C²`) | Infinitely thin walls |
| Energy never negative | Exotic matter |

## What you could try to build

"If energy were free" removes the *amount* problem. It does not remove the *sign* problem: some
devices need negative energy, and having more positive energy does not help.

| Use | What it asks of space and time | What is known |
|---|---|---|
| Warp drive | A moving bubble | Flat slices: needs negative energy, at least the amount below (**proved here**) |
| Time chamber (slow or fast time inside) | Time runs at a different rate inside | Flat slices, no outside effect: some light ray must see negative energy (**proved here**, `timeChamber_null`). With an outside pull allowed: a heavy hollow shell slows time inside, using ordinary matter (known) |
| Artificial or cancelled gravity in a room (architecture) | A controlled pull inside, nothing outside | Same theorem in Newton's gravity: impossible with only positive mass (**proved here**). With an outside pull allowed: possible with a lot of ordinary mass |
| Holding up buildings, moving loads (civil engineering) | A chosen pull over a region | Same as above |
| Reactor design: squeezing or confining plasma by gravity | A strong inward pull | Positive mass does this; it is how stars work. The amount is the problem |
| Reactor design: more reaction time per outside second | A region of faster time | Faster than the far outside needs negative energy or tension in the cases covered here; other cases not checked |
| Lenses and telescopes | Bent light paths | Positive mass does this (known) |
| Hiding an object | Light steered around it | A published geometry exists (arXiv 1108.3793); not analysed here |
| Faster messages through an extra dimension | Our space is a bent sheet in a larger one | Positive energy is enough (**proved here** in a simple setting); only gravity can use it, and the effect is tiny. See `BOUNDARIES.md` |
| Shortcuts (wormholes) | Two places joined | Needs exotic matter under broad conditions (known, Hochberg and Visser) |
| Shielding from gravity's stretching | Flat interior | A hollow shell adds no pull of its own inside (known), but does not block outside pulls |

## The pattern

`localized_eq_zero` is one theorem about four subjects: gravity, the rate of time, electric fields
and heat.

> If an effect is confined to a box, and its source has only one sign, there is no effect.

- **Electric devices escape it**, because charge comes in both signs. That is why electrical
  engineering exists with shielded boxes.
- **Heating devices escape it** if you can also cool.
- **Gravity does not escape it**, because ordinary mass has one sign.

That is the main difference between electrical engineering and metric engineering, and it does not
depend on how much energy you have.

So there are three ways out: allow an effect outside the box, find sources of the other sign, or
remove a fence the theorem relies on.

**Curving space does not help by itself.** If space is stretched equally in all directions, at
rest, and only inside a box, the same theorem applies (`curved_box_trivial`). **Removing the box
does help:** `well_source` is an explicit effect, strongest at the centre and fading with
distance, whose source is positive everywhere. So the box is what blocks these devices.

## The number

`negativeEnergy_bubble`: flat slices, unit lapse, three dimensions. If the shift is at least `v`
inside radius `r` and zero outside radius `R`, then

    negative energy >= v² r³ / (24 R²)      (units G = c = 1)

for every such bubble, whatever its shape. For `v = c` and `r` close to `R = 100 m`, that is about
three Jupiter masses. It is a floor, not an estimate: real designs need far more, and the constant
is probably not the best possible. It counts energy seen by one family of observers.

## Changing the law of gravity

The price of a warp bubble comes from its shape, not from Einstein's equation (`demand_bound`).
Another law of gravity can only change who pays it. If ordinary matter is nowhere negative, the
extra part of the law must pay the full amount (`extra_pays`).

## The most general bubble

- **Nothing at all outside, anything inside:** ordinary matter cannot do it. This is known, from the
  positive mass theorem (for matter obeying the dominant energy condition).
- **Free clock rates:** the usual energy test stops working. Any bubble at any speed can pass it
  (`any_bubble_positive`). A region where clocks run ten times faster lets light through ten times
  faster and shows zero energy density (`highway_density`). So a "positive energy" claim based on
  that test alone says little; light rays and other observers have to be checked.
- **Light rays do see it:** with flat space and normal clock rates, no bubble that starts and stops
  passes the light-ray test, however it moves (`shift_eq_zero_of_lightSum_nonneg`).
- **What is left:** bubbles with a pull outside, tested by every observer.

## Surface chemistry

Competitive adsorption from no model upwards, with a test for measured data: `ADSORPTION.md`.

## Ordinary matter only

Slow clocks and their price, cancelling tides, and heat engines between places with different clock rates: `POSITIVE_ENERGY.md`.

## Not explored yet

- Bubbles in curved space with a pull outside, tested by every observer.
- Space whose shape changes in time, such as gravitational waves. (A shift that changes in time is
  already covered: the warp results hold at each instant.)
- Rotation, rough geometry, and which specific laws of gravity can pay.
