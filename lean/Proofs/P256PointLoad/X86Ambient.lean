import Proofs.BlsFp6Mul.X86Authority
import Reference.P256PointLoadEthLib
import Proofs.P256PointLoad.X86Paired
import Proofs.P256PointLoad.X86Scheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

structure Resources (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : Image, loaded r.bytes (r.address base) cpu
  executable : ∀ r : Image, CodeAuthority r.bytes (r.address base) authority
  codeValid : ∀ r : Image, (r.region base).Valid
  stackAvailable : 240 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (inputAt cpu).base.toNat % 8 = 0
  outputAligned : (outputAt cpu).base.toNat % 8 = 0
  tableAligned : (tableAt base).base.toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackOutput : (stackAt cpu).Disjoint (outputAt cpu)
  separated : ∀ p, (borrowScope base cpu).exclusive p → ¬(borrowScope base cpu).shared p
  readInput : Readable authority (inputAt cpu)
  readOutput : Readable authority (outputAt cpu)
  readStack : Readable authority (stackAt cpu)
  readReturn : Readable authority (returnAt cpu)
  readConstants : Readable authority (tableAt base)
  writeOutput : Writable authority (outputAt cpu)
  writeStack : Writable authority (stackAt cpu)
  prime : readLimbs cpu.mem (tableAt base).base = primeWords
  inverse : cpu.mem.readSize .q ((tableAt base).base + 32#64) = 1#64
  one : readLimbs cpu.mem ((tableAt base).base + 40#64) = oneWords
  encoding : readLimbs cpu.mem ((tableAt base).base + 72#64) = encodingWords
  coefficient : readLimbs cpu.mem ((tableAt base).base + 272#64) = coefficientWords


open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

private def restrict {base : Val} (c : Resources base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (borrowScope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (borrowScope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ (borrowScope base c.cpu).shared p⟩

def clipped {base : Val} (c : Resources base) : Invocation base := by
  have read (r : Region) (held : ∀ p, r.Contains p → (borrowScope base c.cpu).protected p)
      (h : Readable c.authority r) : Readable (restrict c) r :=
    ⟨h.valid, fun p hp => ⟨(h.grant p hp).1, (h.grant p hp).2, held p hp⟩⟩
  have write (r : Region) (held : ∀ p, r.Contains p → (borrowScope base c.cpu).exclusive p)
      (h : Writable c.authority r) : Writable (restrict c) r :=
    ⟨h.valid, fun p hp => ⟨(h.grant p hp).1, (h.grant p hp).2, held p hp⟩⟩
  exact { c with
    authority := restrict c
    executable := fun i =>
      ⟨fun j h => ⟨((c.executable i).code j h).1, ((c.executable i).code j h).2,
        .inl ⟨i, caller_region_contains_offset _ (c.codeValid i) j h⟩⟩,
        fun p x w => c.separated p w.2 x.2⟩
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩
    readInput := read _ (fun _ h => .inl (.inr (.inr (.inl h)))) c.readInput
    readOutput := read _ (fun _ h => .inr (.inl h)) c.readOutput
    readStack := read _ (fun _ h => .inr (.inr h)) c.readStack
    readReturn := read _ (fun _ h => .inl (.inr (.inr (.inr h)))) c.readReturn
    readConstants := read _ (fun _ h => .inl (.inr (.inl h))) c.readConstants
    writeOutput := write _ (fun _ h => .inl h) c.writeOutput
    writeStack := write _ (fun _ h => .inr h) c.writeStack }

theorem clipped_subset {base : Val} (c : Resources base) :
    Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem widen_schedule {base : Val} {borrow : BorrowScope}
    {a b : Authority} {env : Crypto.X86_64.Environment borrow} {tick : Nat}
    {s t : Cpu} {events : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedSchedule (family base) a env tick s events t) :
    LinkedSchedule (family base) b env tick s events t := by
  induction actual with
  | nil => exact .nil _ _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

end Crypto.P256.PointLoad.X86_64
