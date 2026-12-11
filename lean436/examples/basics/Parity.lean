/-!
# Why one flipped bit changes parity

The parity of a list of bits is odd when it contains an odd number of ones.
Here `true` represents a one and `false` a zero. A zero leaves parity
alone. A one toggles it. For example, `[1, 0, 1]` has even parity,
while `[1, 1, 1]` has odd parity.

A receiver can compare a message's parity with a saved parity bit. The
claim below says that flipping exactly one bit in the message always
changes the answer. It assumes the saved parity bit itself is intact.
-/

namespace BitParity

/-- Process one bit, toggling the parity for a one. -/
def addBit (bit odd : Bool) : Bool :=
  if bit then !odd else odd

/-- Read the bits from the end, starting at even parity. -/
def parity : List Bool → Bool
  | [] => false
  | bit :: rest => addBit bit (parity rest)

/-!
## A flip at the front

Fix the suffix. Its parity is the same in both messages. The original
bit and its flipped value choose opposite actions: one keeps the
suffix's parity and the other toggles it.
-/

/-- Flipping the first bit reverses the parity of the list. -/
theorem parity_flip_first (bit : Bool) (rest : List Bool) :
    parity ((!bit) :: rest) = !(parity (bit :: rest)) := by
  cases bit <;> simp [parity, addBit]

/-!
## A flip anywhere

Split the list at the changed bit. The preceding bits form a prefix
shared by both messages. The empty prefix reduces to the first theorem.
For a nonempty prefix, the first bit applies the same action to both
parities. Keeping both values or toggling both preserves the fact that
they are opposite.
-/

/-- Flipping one bit changes parity, wherever it occurs in the message. -/
theorem parity_flip (before : List Bool) (bit : Bool) (suffix : List Bool) :
    parity (before ++ ((!bit) :: suffix)) =
      !(parity (before ++ (bit :: suffix))) := by
  induction before with
  | nil => exact parity_flip_first bit suffix
  | cons first rest ih =>
    change addBit first (parity (rest ++ ((!bit) :: suffix))) =
      !(addBit first (parity (rest ++ (bit :: suffix))))
    rw [ih]
    cases first <;> simp [addBit]

/-!
Two flipped bits can leave the same parity. The second flip reverses
the effect of the first, so parity alone cannot detect every error.
-/

/-- Changing both bits can leave an even parity unchanged. -/
theorem two_flips_can_agree : parity [true, true] = parity [false, false] := by
  rfl

end BitParity
