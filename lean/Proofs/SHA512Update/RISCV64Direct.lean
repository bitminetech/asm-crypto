import Proofs.SHA512Update.RISCV64CallSites
import Proofs.SHA512Blocks.RISCV64OrdinaryBlockDispatch

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath Op)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)
open Crypto.SHA512Block.RISCV64 (SegmentAccess ScopedSeedPhase scalar)
open Crypto.SHA512Blocks.RISCV64 (Subcall returned)
open Crypto.SHA512Blocks.RISCV64.Caller
  (fullBuffersCode fullBuffersImage fullBuffersCheck fullBuffersDecode bufferEffect
    directEntry directCallCode directCallImage directCall_checked directCall_decode directCall_effect
    storeCount pointCount countDispatch)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def directPrepared (s : CPU) := execute fullBuffersCode s
def directTarget (s : CPU) := directEntry (directPrepared s)

theorem direct_images :
    update.take 50 ++ fullBuffersImage ++ directCallImage ++ update.drop 57 = update := by
  decide +kernel

structure DirectEntry (base : Addr) (s t : CPU) : Prop where
  target : t.pc = base + 608#64
  ret : t.reg 1#5 = base + 162#64
  stack : t.reg 2#5 = s.reg 2#5
  context : t.reg 10#5 = s.reg 8#5
  data : t.reg 11#5 = s.reg 9#5
  countPointer : t.reg 12#5 = s.reg 2#5 + 104#64
  count : t.mem.read64 (t.reg 12#5) = s.reg 12#5

theorem direct_entry {base : Addr} {s : CPU} (pc : s.pc = base + 144#64) :
    DirectEntry base s (directTarget s) := by
  let mid := directPrepared s
  have prep := bufferEffect s
  have advance : mid.pc = s.pc + 10#64 := prep.1
  have go := directCall_effect mid
  have combined (r : Reg) (isArg : r = 10#5 ∨ r = 11#5) :
      (directTarget s).reg r = mid.reg r := by
    change (directEntry mid).reg r = mid.reg r
    rcases isArg with rfl | rfl <;>
      simp (config := {decide := true}) [directEntry, directCallCode, storeCount,
        pointCount, countDispatch, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]
  refine ⟨?_, ?_, go.stack.trans prep.2.1,
    (combined 10#5 (.inl rfl)).trans prep.2.2.1, (combined 11#5 (.inr rfl)).trans prep.2.2.2.1,
    go.countPointer.trans (congrArg (· + 104#64) prep.2.1), go.countWord.trans prep.2.2.2.2.1⟩
  · rw [show (directTarget s).pc = _ from go.target, advance, pc]
    simp only [BitVec.add_assoc]
    rfl
  · rw [show (directTarget s).reg 1#5 = _ from go.link, advance, pc]
    simp only [BitVec.add_assoc]
    rfl

structure DirectPlacement (s : CPU) : Prop where
  prepare : SegmentAccess fullBuffersImage fullBuffersCode s (directPrepared s)
  call : SegmentAccess directCallImage directCallCode (directPrepared s) (directTarget s)
  core : Subcall (directTarget s) (s.reg 12#5)

private def directInputs : List Reg := [0, 2, 8, 9, 12]
private def preparedRegisters := (publicPath fullBuffersCode directInputs).getD []
private def enteredRegisters := (publicPath directCallCode preparedRegisters).getD []

theorem direct_compression_matched {a b : BorrowScope} {s t : CPU}
    (left : DirectPlacement s) (right : DirectPlacement t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow directInputs s t) :
    let n := s.reg 12#5
    ∃ events, BorrowedSailTrace a.protected s events (returned (directTarget s) n.toNat) ∧
      BorrowedSailTrace b.protected t events (returned (directTarget t) n.toNat) ∧
      events.length ≤ 16400 * n.toNat + 71 := by
  have front : publicPath fullBuffersCode directInputs = some preparedRegisters := by decide +kernel
  have call : publicPath directCallCode preparedRegisters = some enteredRegisters := by decide +kernel
  have subset : ∀ r : Reg, r ∈ ([0, 2, 10, 11, 12] : List Reg) → r ∈ enteredRegisters := by decide +kernel
  obtain ⟨_, prepareS, prepareT, args, nPrep⟩ := borrowedSegment_matchedPublic_count left.prepare right.prepare
    rightsS rightsT fullBuffersCheck.1 fullBuffersCheck.2 fullBuffersDecode front same
  obtain ⟨_, callS, callT, entered, nCall⟩ := borrowedSegment_matchedPublic_count left.call right.call
    (rightsS.preserved prepareS.permissions) (rightsT.preserved prepareT.permissions)
    directCall_checked.1 directCall_checked.2 directCall_decode call args
  have beforeS := prepareS.append callS
  have beforeT := prepareT.append callT
  have n := same.regs 12#5 (by decide)
  have subT : Subcall (directTarget t) (s.reg 12#5) := n.symm ▸ right.core
  obtain ⟨_, runS, runT, cost⟩ := left.core.publicTrace subT
    (rightsS.preserved beforeS.permissions) (rightsT.preserved beforeT.permissions)
    ⟨entered.pc, fun r h => entered.regs r (subset r h)⟩
  refine ⟨_, beforeS.append runS, beforeT.append runT, ?_⟩
  simp only [List.length_append, nPrep, nCall]
  have fixed : fullBuffersCode.length + directCallCode.length = 7 := by decide +kernel
  omega

end Crypto.SHA512Update.RISCV64
