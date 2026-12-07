import Models.SHA512BlocksImage
import Proofs.SHA512OneShot.RISCV64BlockStepAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace)

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

structure LoopMemory (base : Addr) (s : CPU) (n : Nat) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 62#64
  even : s.pc.toNat % 2 = 0
  framesRAM : RAMWindow (s.reg 2#5) 640
  framesAligned : (s.reg 2#5).toNat % 8 = 0
  framesRead : ∀ j < 640, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true
  framesWrite : ∀ j < 640, s.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true
  hash : WordReadSpan s (s.reg 10#5) 8
  hashWrite : ∀ i < 8, s.mem.canWrite (s.reg 10#5 + wordOffset i) 8 = true
  table : WordReadSpan s (base + 1544#64) 80
  inputRAM : RAMWindow (s.reg 11#5) (128 * n)
  inputRead : ∀ j < 128 * n, s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 j) 1 = true

private theorem firstMemory {base : Addr} {s : CPU} {n : Nat} (m : LoopMemory base s (n+1)) :
    BlockStepMemory base s :=
  ⟨m.text, m.pc, m.even, m.framesRAM, m.framesAligned, m.framesRead, m.framesWrite, m.hash, m.hashWrite,
    m.table, m.inputRAM.prefix (by omega), fun j h => m.inputRead j (by omega)⟩

set_option maxRecDepth 8192 in
private theorem tailMemory {base : Addr} {s out : CPU} {n : Nat} {scope : BorrowScope} {events}
    (m : LoopMemory base s (n+1)) (someBlock : n ≠ 0) (path : BorrowedSailTrace scope.protected s events out)
    (pc : out.pc = s.pc) (sp : out.reg 2#5 = s.reg 2#5) (hash : out.reg 10#5 = s.reg 10#5)
    (input : out.reg 11#5 = s.reg 11#5 + 128#64) : LoopMemory base out n := by
  have same (p : Addr) (k : Nat) : out.mem.canWrite p k = s.mem.canWrite p k :=
    allPerm_eq_of_perm path.permissions _ _ _
  have shift : RAMWindow (s.reg 11#5 + 128#64) (128 * n) :=
    m.inputRAM.offset (k := 128) (size := 128 * n) (by omega) (by omega)
  refine ⟨m.text.native path, pc.trans m.pc, (congrArg (fun p : Addr => p.toNat % 2) pc).trans m.even,
    sp.symm ▸ m.framesRAM, sp.symm ▸ m.framesAligned, ?_, ?_, ?_, ?_, ?_, input.symm ▸ shift, ?_⟩
  · intro j h
    rw [sp]
    exact path.keepsRead _ 1 (m.framesRead j h)
  · intro j h
    rw [sp, same]
    exact m.framesWrite j h
  · refine ⟨hash.symm ▸ m.hash.ram, hash.symm ▸ m.hash.aligned, ?_⟩
    intro j h
    rw [hash]
    exact path.keepsRead _ 8 (m.hash.read j h)
  · intro j h
    rw [hash, same]
    exact m.hashWrite j h
  · exact ⟨m.table.ram, m.table.aligned, fun j h => path.keepsRead _ 8 (m.table.read j h)⟩
  · intro j h
    rw [input, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
    exact path.keepsRead _ 1 (m.inputRead _ (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem loopPlacement_fromMemory {base : Addr} {scope : BorrowScope} (blocks : List Block) (s : CPU)
    (operands : LoopInputs blocks s) (m : LoopMemory base s blocks.length)
    (rights : ScopedPermissions scope s.mem) (fit : blocks.length < 2^64)
    (count : s.reg 12#5 = BitVec.ofNat 64 blocks.length) : LoopPlacement blocks.length s := by
  induction blocks generalizing s with
  | nil => trivial
  | cons b more ih =>
    obtain ⟨core, next⟩ := operands
    let current := blockStep_fromMemory (firstMemory m) core rights
    refine ⟨current, ?_⟩
    by_cases empty : more = []
    · subst more
      trivial
    have later : more.length ≠ 0 := fun h => empty (List.length_eq_zero_iff.mp h)
    obtain ⟨_, path, _, _, _⟩ := runBlock_sailTracePublic current current core core rights rights ⟨rfl, fun _ _ => rfl⟩
    let entered := execute blockSetup s
    have setup := blockSetup_effect s
    have remaining : more.length < 2^64 := by simpa using Nat.lt_trans (Nat.lt_succ_self _) fit
    have counter : entered.reg 12#5 = BitVec.ofNat 64 (more.length + 1) :=
      (setup.2.2.2.2 _ (by decide) (by decide)).trans count
    have latch := blockLatch_effect entered b core more.length remaining counter
    have pc : (runBlock s).pc = s.pc := by
      rw [show (runBlock s).pc = _ from latch.1, show entered.pc = _ from setup.2.2.1,
        if_neg later, BitVec.add_assoc]
      exact BitVec.add_zero _
    have sp : (runBlock s).reg 2#5 = s.reg 2#5 := latch.2.2.2.1.trans
      (setup.2.2.2.2 _ (by decide) (by decide))
    have hash : (runBlock s).reg 10#5 = s.reg 10#5 := latch.2.2.2.2.trans
      (setup.2.2.2.2 _ (by decide) (by decide))
    have input : (runBlock s).reg 11#5 = s.reg 11#5 + 128#64 :=
      (blockLatch_messageCursor entered b core more.length remaining counter).trans
        (congrArg (· + 128#64) (setup.2.2.2.2 _ (by decide) (by decide)))
    exact ih (runBlock s) next (tailMemory m later path pc sp hash input)
      (rights.preserved path.permissions) remaining latch.2.2.1

end Crypto.SHA512OneShot.RISCV64
