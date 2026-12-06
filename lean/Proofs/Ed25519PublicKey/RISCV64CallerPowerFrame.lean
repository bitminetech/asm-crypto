import Proofs.Ed25519PublicKey.RISCV64CallerEncodeDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)

structure PowerCellOutside (s : CPU) (p : Addr) : Prop where
  saves : 104 ≤ (p - savedBase s).toNat
  base : 32 ≤ (p - reservedStack s 64).toNat
  accumulator : 32 ≤ (p - (reservedStack s 64 + 32#64)).toNat
  scratch : 64 ≤ (p - (reservedStack s 64 - 64#64)).toNat
  output : 32 ≤ (p - s.reg 12#5).toNat

private theorem powerComputedShape (s : CPU) : powerComputed s = powerLoop (powerEntered s) 255 := rfl
private theorem powerCopiedShape (s : CPU) : powerCopied s = writePowerOutput (powerComputed s) 4 := rfl

attribute [local irreducible] powerComputed powerEntered powerCopied powerLoop

set_option maxRecDepth 8192 in
theorem callerPower_preservesCell (s : CPU) (even : s.pc.toNat % 2 = 0)
    (output : s.reg 12#5 = s.reg 2#5) (input : PowerInputCopyGeometry s)
    (p : Addr) (away : PowerCellOutside s p) :
    (powerReturned s).mem.cells p = s.mem.cells p := by
  have stage := powerEntered_preserves_cell s input p away.saves away.base away.accumulator
  have enteredStack := powerEntry_stack s
  have computed : (powerComputed s).mem.cells p = (powerEntered s).mem.cells p := by
    rw [powerComputedShape]
    exact powerLoop_outside _ 255 p (powerEntered_roundGeometry s even)
      (by rw [enteredStack]; exact away.accumulator)
      (by rw [enteredStack]; exact away.scratch)
  have dst := (powerComputed_layout s even).1
  have scope := powerOutputAccess_fromCallerStack s even output
  have copy : (powerCopied s).mem.cells p = (powerComputed s).mem.cells p := by
    rw [powerCopiedShape, (output_prefix (powerComputed s) scope 4 (by decide)).1]
    exact writeWords_outside _ _ _ 4 p (by rw [dst]; exact away.output)
  have final : (powerReturned s).mem = (powerCopied s).mem :=
    nativePowerReturn_memory (powerCopied s)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) final).trans
    (copy.trans (computed.trans stage))

theorem stackOutsideSpan (p base : Addr) (bytes : Nat) (region : Crypto.Baseline.Region)
    (valid : region.Valid)
    (offset : Nat) (fit : offset + bytes ≤ region.bytes)
    (place : base = region.base + BitVec.ofNat 64 offset)
    (outside : ¬ region.Contains p) : bytes ≤ (p - base).toNat := by
  let n := (p - base).toNat
  change bytes ≤ n
  by_contra! small
  have addr : base + BitVec.ofNat 64 n = p := address_reconstruct base p
  rw [place, BitVec.add_assoc, ← BitVec.ofNat_add] at addr
  apply outside
  rw [← addr]
  exact caller_region_contains_offset _ valid _ (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
