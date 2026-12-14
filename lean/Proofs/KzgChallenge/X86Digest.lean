import Proofs.KzgChallenge.X86HashEntry
import Proofs.KzgFrFromDigest.X86Equal

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.Kzg.Challenge.X86_64.Digest

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read64 platformState savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromDigest.X86_64 (Result finished multiplied answer stack outputRegion
  Path LinkedReplay edgeEvents stepBound)

abbrev ChildInvocation := Crypto.Kzg.FrFromDigest.X86_64.Invocation

structure Execution {base : Val} (call : ChildInvocation base) (trace : List Event) : Prop where
  path : ∃ early middle late, Path call early middle late ∧ trace = early ++ edgeEvents call.cpu ++ middle ++ late
  steps : trace.length = stepBound
  linked : LinkedReplay base call.serialAuthority call.cpu trace (finished call.cpu)
  result : Result call (finished call.cpu)

private theorem result_limbs {base : Val} (c : ChildInvocation base) :
    readLimbs (finished c.cpu).mem (outputRegion c.cpu).base = answer c.cpu := by
  have word (i : Fin 4) :
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        Crypto.Kzg.FrMul.X86_64.outputWord (answer c.cpu) i.val := by
    rw [c.return_facts.memory, byteView_read64, c.mul_result.memory, c.ready.destination]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have low := word 0
  have midLow := word 1
  have midHigh := word 2
  have high := word 3
  simp only [Crypto.Kzg.FrMul.X86_64.outputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero, BitVec.add_zero] at low midLow midHigh high
  change (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + 8#64) = (answer c.cpu).midLow at midLow
  change (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + 16#64) = (answer c.cpu).midHigh at midHigh
  change (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + 24#64) = (answer c.cpu).high at high
  simp only [readLimbs, ← byteView_read64, low, midLow, midHigh, high]

set_option maxHeartbeats 4000000 in
theorem execute {base : Val} (c : ChildInvocation base) : ∃ trace, Execution c trace := by
  obtain ⟨early, middle, late, path⟩ := c.path
  have control := c.return_facts
  have count : (early ++ edgeEvents c.cpu ++ middle ++ late).length = stepBound := by
    simp [edgeEvents, stepBound, path.entry.event_count, path.child.event_count, path.tail.event_count,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have output : toLE 32 (readLimbs (finished c.cpu).mem (outputRegion c.cpu).base).value =
      Crypto.Kzg.FrFromDigest.referenceBytes (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) := by
    rw [result_limbs c]
    exact c.mul_value
  refine ⟨_, ⟨early, middle, late, path, rfl⟩, count, path.linked,
    ⟨control.status, ?_, output, control.pc, control.stack, control.live, control.saved,
     path.linked.keeps_platform,
     fun p _ outside => path.linked.keeps_unwritable p (fun h => outside (c.permissions.write p h))⟩⟩
  rw [control.status, output]
  exact Crypto.Kzg.FrFromDigest.pinned_result _

theorem observations_equal {base : Val} {a b : ChildInvocation base} {left right : List Event}
    (one : Execution a left) (two : Execution b right)
    (publicData : Crypto.Kzg.FrFromDigest.X86_64.SamePublic a b) : left = right := by
  obtain ⟨a₀, a₁, a₂, p, rfl⟩ := one.path
  obtain ⟨b₀, b₁, b₂, q, rfl⟩ := two.path
  exact Crypto.Kzg.FrFromDigest.X86_64.public_trace publicData p q

end Crypto.Kzg.Challenge.X86_64.Digest
