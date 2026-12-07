import Proofs.P256PointDouble.X86Invocation

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess KeepsBorrowed Region)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment ReportedAccess byteView_read)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

theorem execute_borrowed {base : Val} {a : Authority} (s : Cpu) (p : Point Montgomery)
    {scope : BorrowScope} (ownership : ScopedAuthority scope a)
    (input : InputPhase base a s)
    (work : ArithmeticGrants base a (List.finRange 34) (loadPoint s))
    (x : values (loadPoint s) 0 = p.x.raw.val)
    (y : values (loadPoint s) 1 = p.y.raw.val)
    (z : values (loadPoint s) 2 = p.z.raw.val)
    (b : values (loadPoint s) 10 = coefficient.raw.val)
    (output : ∀ t, CallSequence base a (List.finRange 34) (loadPoint s) t → OutputPhase base a t) :
    ∃ out events, LinkedReplay (family base) a s events out ∧
      (∀ event ∈ events, CallAccess scope (ReportedAccess event.1 event.2.1 event.2.2)) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      pointAt out (s.regs.get .rdi) = ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  obtain ⟨out, events, path, stack, result⟩ := execute_with_frame_grants s p input work x y z b output
  exact ⟨out, events, path, path.borrowed_accesses ownership, stack, result⟩

theorem execute_scheduled {base : Val} {a : Authority} (s : Cpu) (p : Point Montgomery)
    {scope : BorrowScope} (ownership : ScopedAuthority scope a)
    (env : Environment scope) (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read)
    (held : ∀ routine : Image, ∀ j < byteLength routine.bytes,
      scope.protected (routine.address base + BitVec.ofNat 64 j))
    (input : InputPhase base a s)
    (work : ArithmeticGrants base a (List.finRange 34) (loadPoint s))
    (x : values (loadPoint s) 0 = p.x.raw.val)
    (y : values (loadPoint s) 1 = p.y.raw.val)
    (z : values (loadPoint s) 2 = p.z.raw.val)
    (b : values (loadPoint s) 10 = coefficient.raw.val)
    (output : ∀ t, CallSequence base a (List.finRange 34) (loadPoint s) t → OutputPhase base a t)
    (outValid : (Region.mk (s.regs.get .rdi) 96).Valid)
    (outHeld : ∀ addr, (Region.mk (s.regs.get .rdi) 96).Contains addr → scope.protected addr) :
    ∃ actual events, LinkedSchedule (family base) a env tick {s with mem := m} events actual ∧
      actual.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      pointAt actual (s.regs.get .rdi) =
        ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  obtain ⟨out, events, path, stack, result⟩ := execute_with_frame_grants s p input work x y z b output
  obtain ⟨memory, scheduled, preserved⟩ := path.scheduled env ownership held tick m same
  let actual : Cpu := {out with mem := memory}
  have stable (addr : Val) (inside : (Region.mk (s.regs.get .rdi) 96).Contains addr) :
      (Crypto.X86_64.byteView actual.mem).cells addr = (Crypto.X86_64.byteView out.mem).cells addr := by
    change (Arm64.Memory.ofFn memory.read).cells addr = (Arm64.Memory.ofFn out.mem.read).cells addr
    simp [Arm64.Memory.ofFn, preserved addr (outHeld addr inside)]
  have read (off : Nat) (fit : off + 32 ≤ 96) :=
    Crypto.P256.PointLoad.read_limbs_on outValid stable off fit
  have memoryEq : pointAt actual (s.regs.get .rdi) = pointAt out (s.regs.get .rdi) := by
    unfold pointAt
    have first := read 0 (by decide)
    have second := read 32 (by decide)
    have third := read 64 (by decide)
    change readLimbs (Crypto.X86_64.byteView actual.mem) (s.regs.get .rdi + 0#64) =
      readLimbs (Crypto.X86_64.byteView out.mem) (s.regs.get .rdi + 0#64) at first
    rw [BitVec.add_zero] at first
    rw [first, second, third]
  exact ⟨actual, events, scheduled, stack, memoryEq.trans result⟩

end Crypto.P256.PointDouble.X86_64
