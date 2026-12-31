# The next mode rings

The fastest forward move that leaves the first n−1 harmonics quiet also
maximizes the vibration of harmonic n. See [the annotated Lean notebook](SilentMoveNotebook.lean).

Take independent undamped modes with frequencies 1, 2, … and a support
velocity u between 0 and 1. The input may be any integrable function.
At frequency k the equations are x′ = u − ky and y′ = kx, initially at zero.
Here x is the relative displacement of support and mass, and ky is the
velocity of the mass. The squared residual amplitude is x² + y².

## A concrete case

Move forward by π while quieting frequencies 1 and 2. At speed 1 move
for π/3, rest for π/3, move for π/3, rest for π/3 and move for π/3.
This is the fastest possible move. It leaves frequency 3 ringing at
amplitude 2. No admissible speed profile covering the same distance
within one fundamental period can excite that mode more, even without
any cancellation requirement. A one percent extension of the shortest
time buys a precise improvement. The smallest possible amplitude becomes

    2 sin(π/15) / sin(11π/120).

That lies strictly between 1.464 and 1.465. Every value up to 2 can be
achieved. Five percent more time than the minimum buys the option of
complete cancellation of frequency 3.

## General result

For n ≥ 1 and 0 < D ≤ 2π, the minimum movement window is

    T = 2π − (2π − D)/n.

Time is normalized so the slowest period is 2π. All claims use a
single period, with the movement window centered and idle time before
and after. Changing velocity on a set of measure zero changes no state.
The command is bounded pointwise and zero at the window endpoints.
There is no acceleration bound. The equations are required almost
everywhere, with absolutely continuous states.

Use n unit-speed bursts, each D/n long and starting 2π/n apart.
For D < 2π the optimal command is unique up to null sets. The next
mode's squared amplitude is exactly 4 sin²(D/2). At D = 2π full speed
throughout the period gives zero vibration. At D = 0 the stationary
command works immediately. Neither endpoint requires taking a limit.

## The whole interval

Write A = π−D/2 and a = π−T/2. For 0 < A < π and na < A ≤ (n+1)a, put

    b = sin(((n+1)a−A)/2) / sin((A−(n−1)a)/2).

The attainable amplitudes fill [2b sin A, 2 sin A]. The minimizing
profile moves at full speed when the following condition holds with
z = exp(it). Elsewhere it waits.

    Re(zⁿ (z+b)/(1+bz)) < cos A

The boundary map winds the phase by an extra turn. Multiplication by
zⁿ shifts the first Fourier coefficient to frequency n. The disk mean
value identity, first for powers and then by approximation, makes this
statement precise even for the discontinuous velocity profile.

At the first deadline na = A only the upper endpoint is attained. When
T reaches 2π−2A/(n+1), the lower endpoint reaches zero and stays there.
The Lean theorems use squared amplitudes. Both extreme profiles are
symmetric. The optimality proof requires no symmetry of competitors.

No result here concerns arbitrary incommensurate frequencies, damping,
backward motion, actuator dynamics or measured hardware. Allowing
commands longer than one period changes the comparison class for
the largest possible residual. In particular, the signed position in
the delay estimate refers to the centered observation convention.

## Proof map

1. [Dynamics](SilentMove/Dynamics.lean) and [moments](SilentMove/Moments.lean)
   prove existence and uniqueness and convert the physical terminal conditions
   to sine and cosine integrals.
2. [The pulse train](SilentMove/Comb.lean) gives an explicit optimizer.
   [The polynomial](SilentMove/Polynomial.lean) is a telescoping finite sum.
   Its sign tells us where to spend the available time at full speed.
3. [The loss identity](SilentMove/Deficit.lean) accounts for every departure
   from the pulse train, even if cancellation is inexact.
   [Sharpness](SilentMove/Sharp.lean) proves uniqueness and the exact deadline.
4. [Resonance](SilentMove/Resonance.lean) gives a sharp bound in every
   direction for each integer mode and proves equality in the next one.
   [Delay](SilentMove/Delay.lean) and [the example](SilentMove/Example.lean)
   give a short, non-sharp estimate of what a slower command can change.
5. [Circle averages](SilentMove/Disk.lean), [polynomial comparison](SilentMove/Compare.lean),
   [approximation](SilentMove/Cut.lean) and [moments](SilentMove/Low.lean)
   prove the transfer of the first harmonics. [The disk map](SilentMove/Twist.lean),
   [edge test](SilentMove/Geometry.lean) and [arc](SilentMove/Arc.lean) construct
   the profile.
6. [Optimality](SilentMove/Optimal.lean) proves the matching global bound.
   [Interpolation](SilentMove/Blend.lean) fills the [whole interval](SilentMove/Curve.lean).
   [The one-percent example](SilentMove/Exact.lean) checks the strict decimal bounds.

## Background

[La-orpacharapan and Pao](https://skoge.folk.ntnu.no/prost/proceedings/acc04/Papers/0205_WeM16.6.pdf)
study two flexible modes and shaped controllers for a rigid body.
[Distributed-delay input shaping](https://www.sciencedirect.com/science/article/pii/S0016003217302818)
also treats the design of continuous shaping kernels. The speed profile
here is chosen directly from all forward integrable controls.
[Courtney](https://nyjm.albany.edu/j/2010/16-11.html) proves uniqueness
for a union of arcs from Fourier data under a bound on the number of arcs.
The use of finite Blaschke products to encode arcs is related to that
work. The optimization here uses a known idle interval and a speed
ceiling and includes arbitrary integrable profiles.
We make no claim of historical priority for the ingredients or the result.

## Check the proof

Use Lean 4.36.0 and the included Mathlib manifest. Run from this directory.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[Checks](Checks.lean) includes the zero-distance case and the exact
third-mode residual. [Audit](Audit.lean) checks every theorem across the
twenty-five project modules for dependencies outside propext, Classical.choice
and Quot.sound.
