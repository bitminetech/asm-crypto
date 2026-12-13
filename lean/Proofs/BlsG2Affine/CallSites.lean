import Models.BlsG2AffineImage

namespace Crypto.BlsG2Affine

inductive Buffer where
  | input | temporary | output
  deriving DecidableEq

inductive Operand where
  | input (index : Fin 3)
  | temporary (index : Fin 3)
  | output (index : Fin 2)
  deriving DecidableEq

def Operand.buffer : Operand → Buffer
  | .input _ => .input
  | .temporary _ => .temporary
  | .output _ => .output

def Operand.offset : Operand → Nat
  | .input i => 96 * i.val
  | .temporary i => 96 * i.val
  | .output i => 96 * i.val

inductive Operation where
  | inverse (input : Operand)
  | square (input : Operand)
  | multiply (left right : Operand)
  deriving DecidableEq

structure Site where
  output : Operand
  operation : Operation
  deriving DecidableEq

def Site.arguments (site : Site) : List Operand :=
  match site.operation with
  | .inverse input => [input, site.output]
  | .square input => [site.output, input]
  | .multiply left right => [site.output, left, right]

def Site.destination (site : Site) : Operand :=
  match site.output with
  | .output _ => .temporary 0
  | target => target

theorem Site.destination_idempotent (s : Site) : ({s with output := s.destination}).destination = s.destination := by
  cases h : s.output <;> simp [Site.destination, h]

theorem Site.destination_noninput {s : Site} (writable : s.output.buffer ≠ .input) :
    s.destination.buffer ≠ .input := by
  cases h : s.output <;> simp_all [Site.destination, Operand.buffer]

def Site.nativeArguments (site : Site) : List Operand :=
  match site.operation with
  | .inverse input | .square input => [input, site.destination]
  | .multiply left right => [left, right, site.destination]

def calls : List Site :=
  [⟨.temporary 0, .inverse (.input 2)⟩,
   ⟨.temporary 1, .square (.temporary 0)⟩,
   ⟨.temporary 2, .multiply (.temporary 1) (.temporary 0)⟩,
   ⟨.output 0, .multiply (.input 0) (.temporary 1)⟩,
   ⟨.output 1, .multiply (.input 1) (.temporary 2)⟩]

def Operation.armDelta : Operation → Int
  | .inverse _ => arm64InverseDelta
  | .square _ => arm64SquareDelta
  | .multiply .. => arm64MultiplyDelta

def Operation.x86Delta : Operation → Int
  | .inverse _ => x86InverseDelta
  | .square _ => x86SquareDelta
  | .multiply .. => x86MultiplyDelta

def Operation.riscvDelta : Operation → Int
  | .inverse _ => riscvInverseDelta
  | .square _ => riscvSquareDelta
  | .multiply .. => riscvMultiplyDelta

theorem call_counts :
    arm64CallOffsets.length = calls.length ∧ x86CallOffsets.length = calls.length ∧
      riscvCallOffsets.length = calls.length := by decide +kernel

end Crypto.BlsG2Affine
