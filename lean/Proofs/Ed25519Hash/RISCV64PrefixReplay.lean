import Proofs.Ed25519Hash.RISCV64PrefixCopy
import Proofs.Ed25519Hash.RISCV64Replay
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode)
open Crypto.Poly1305.RISCV64 (dataEvents execute)
open Crypto.Keccak256 (byteLength)

theorem WrapperText.keep {base : Addr} {s out : CPU} {P : Addr → Prop} {events}
    (text : WrapperText base s) (path : BorrowedSailTrace P s events out) :
    WrapperText base out := by
  let extent := byteLength unixImage + 2
  have before : CallerText unixImage base extent s :=
    ⟨text.loaded, text.placement.window, text.placement.executable, by dsimp [extent]; omega⟩
  have after := before.native path
  exact ⟨⟨after.ram, after.exec, text.placement.packed⟩, after.loaded, text.even⟩

private def source (s : CPU) (i : Nat) : Addr := s.reg 10#5 + BitVec.ofNat 64 (8 * i)
private def destination (s : CPU) (i : Nat) : Addr := s.reg 11#5 + BitVec.ofNat 64 (8 * i)

structure CopyGrants (s : CPU) (words : Nat) : Prop where
  sourceRead : ∀ i < words, (Access.read (source s i) .double).permitted s.mem = true
  destinationWrite : ∀ i < words, (Access.write (destination s i) .double).permitted s.mem = true
  sourceRAM : ∀ i < words, RAMWindow (source s i) 8
  destinationRAM : ∀ i < words, RAMWindow (destination s i) 8

private theorem copyData (s : CPU) : dataEvents copyBody s =
    [.read (s.reg 10#5) .double, .write (s.reg 11#5) .double] := by
  simp (config := {decide := true}) [dataEvents, copyBody, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, CPU.write]

def copyEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyEvents s n ++ observePolyCode copyBody (copyPrefix s n)

theorem copyReplay {base : Addr} {s : CPU} {scope : BorrowScope} {words n : Nat}
    (text : WrapperText base s) (entry : s.pc = base + 48#64)
    (rights : ScopedPermissions scope s.mem) (place : PrefixPlacement s words)
    (grant : CopyGrants s words) (count : n ≤ words) :
    BorrowedSailTrace scope.protected s (copyEvents s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let mid := copyPrefix s n
    have bound : n < words := by omega
    have first := ih (by omega)
    have state := prefix_effect s words place n (by omega)
    have pc : mid.pc = base + 48#64 := by rw [state.pc, if_pos bound, entry]
    have readAddr : mid.reg 10#5 = source s n := state.sourceReg
    have writeAddr : mid.reg 11#5 = destination s n := state.destReg
    have observed (a : Access) (seen : a ∈ dataEvents copyBody mid) :
        a = .read (source s n) .double ∨ a = .write (destination s n) .double := by
      simpa only [copyData, readAddr, writeAddr, List.mem_cons, List.not_mem_nil, or_false] using seen
    have data (a : Access) (seen : a ∈ dataEvents copyBody mid) : a.permitted mid.mem = true := by
      rcases observed a seen with rfl | rfl
      · obtain ⟨aligned, read⟩ := Bool.and_eq_true_iff.mp (grant.sourceRead n bound)
        exact Bool.and_eq_true_iff.mpr ⟨aligned, first.keepsRead _ _ read⟩
      · obtain ⟨aligned, write⟩ := Bool.and_eq_true_iff.mp (grant.destinationWrite n bound)
        exact Bool.and_eq_true_iff.mpr ⟨aligned,
          (allPerm_eq_of_perm first.permissions _ _ _).trans write⟩
    have ram (a : Access) (seen : a ∈ dataEvents copyBody mid) : RAMWindow a.span.1 a.span.2 := by
      rcases observed a seen with rfl | rfl
      · exact grant.sourceRAM n bound
      · exact grant.destinationRAM n bound
    exact first.append (wrapperPhase .copy (text.keep first) pc (rights.preserved first.permissions) data ram)

set_option maxRecDepth 8192 in
theorem copyWordTrace (s : CPU) :
    observePolyCode copyBody s =
      [[.fetch s.pc 4, .read (s.reg 10#5) .double],
       [.fetch (s.pc + 4#64) 4, .write (s.reg 11#5) .double],
       [.fetch (s.pc + 8#64) 2], [.fetch (s.pc + 10#64) 2],
       [.fetch (s.pc + 12#64) 2], [.fetch (s.pc + 14#64) 2]] := by
  simp (config := {decide := true}) [observePolyCode, copyBody, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

theorem copyEvents_same {s t : CPU} {words n : Nat}
    (placeS : PrefixPlacement s words) (placeT : PrefixPlacement t words) (count : n ≤ words)
    (pc : s.pc = t.pc) (sourceReg : s.reg 10#5 = t.reg 10#5)
    (destReg : s.reg 11#5 = t.reg 11#5) :
    copyEvents s n = copyEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have viewS := prefix_effect s words placeS n (by omega)
    have viewT := prefix_effect t words placeT n (by omega)
    have currentPC : (copyPrefix s n).pc = (copyPrefix t n).pc := by
      rw [viewS.pc, viewT.pc, pc]
    have currentSrc : (copyPrefix s n).reg 10#5 = (copyPrefix t n).reg 10#5 :=
      viewS.sourceReg.trans ((congrArg (· + BitVec.ofNat 64 (8 * n)) sourceReg).trans viewT.sourceReg.symm)
    have currentDst : (copyPrefix s n).reg 11#5 = (copyPrefix t n).reg 11#5 :=
      viewS.destReg.trans ((congrArg (· + BitVec.ofNat 64 (8 * n)) destReg).trans viewT.destReg.symm)
    rw [copyEvents, copyEvents, ih (by omega), copyWordTrace, copyWordTrace, currentPC, currentSrc, currentDst]

end Crypto.Ed25519.Hash.RISCV64
