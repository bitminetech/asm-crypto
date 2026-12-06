import Proofs.SHA512OneShot.RISCV64PadBlock
import Proofs.SHA512OneShot.RISCV64FinalClear
import Proofs.SHA512OneShot.RISCV64CompressorResult
import Proofs.SHA512Block.RISCV64SeedLengthFrame
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (tailCount)

def padDecision (s : CPU) := execute seedFinalChooseBlock s
def padExtraEntry (s : CPU) := execute extraBlockCall (padDecision s)
def padExtraReturn (s : CPU) := runCompressor 1 (padExtraEntry s)
def prepFinalLength (s : CPU) (n : Nat) :=
  if n < 112 then padDecision s else clearPrefix (execute clearSetup (padExtraReturn s)) 14

structure FinalLengthEntry (s out : CPU) : Prop where
  cursor : out.pc = s.pc + 46#64
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

set_option maxRecDepth 8192 in
theorem prepFinalLength_effect (s : CPU) (count : BitVec 64) (value : s.mem.read64 (s.reg 8#5 + 64#64) = count)
    (block : Block) (first : 112 ≤ count.toNat % 128 → CompressorInput (padExtraEntry s) [block]) :
    FinalLengthEntry s (prepFinalLength s (count.toNat % 128)) := by
  have branch := paddingDecision_effect s count value
  have test : ((count &&& 127#64) < 112#64) ↔ count.toNat % 128 < 112 := by
    rw [BitVec.lt_def, tailCount]
    rfl
  by_cases short : count.toNat % 128 < 112
  · rw [prepFinalLength, if_pos short]
    exact ⟨branch.cursor.trans (by rw [if_pos (test.mpr short)]), branch.context, branch.output, branch.buffer, branch.stack⟩
  · rw [prepFinalLength, if_neg short]
    have pressed := first (Nat.le_of_not_gt short)
    have state := compressorOperands _ _ pressed
    have called := extraBlockCall_effect (padDecision s)
    have cursor : (padDecision s).pc = s.pc + 16#64 := branch.cursor.trans (by rw [if_neg (fun h => short (test.mp h))])
    have link : (padExtraReturn s).pc = (padExtraEntry s).reg 1#5 :=
      runCompressor_returns (padExtraEntry s) [block] pressed.fit state pressed.hashDisjoint pressed.returnEven
    have stack : (padExtraReturn s).reg 2#5 = (padExtraEntry s).reg 2#5 :=
      runCompressor_stack (padExtraEntry s) [block] pressed.fit state
    have saved (i : Fin 13) := runCompressor_saved (padExtraEntry s) [block] pressed.fit state pressed.hashDisjoint i
    have clear := clearSecondBlock (padExtraReturn s)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have resume := link.trans (called.link.trans (congrArg (· + 10#64) cursor))
      have finishes := clear.1.trans (congrArg (· + 20#64) resume)
      exact finishes.trans (by simp [BitVec.add_assoc])
    · exact (clearSecondBlock_keeps _ _ (by decide) (by decide) (by decide)).trans
        ((saved 1).trans (called.context.trans branch.context))
    · exact (clearSecondBlock_keeps _ _ (by decide) (by decide) (by decide)).trans
        ((saved 2).trans (called.output.trans branch.output))
    · exact (clearSecondBlock_keeps _ _ (by decide) (by decide) (by decide)).trans
        ((saved 3).trans (called.buffer.trans branch.buffer))
    · exact (clearSecondBlock_keeps _ _ (by decide) (by decide) (by decide)).trans
        (stack.trans (called.stack.trans branch.stack))

private theorem padExtraReturn_eq (s : CPU) : padExtraReturn s = runCompressor 1 (padExtraEntry s) := rfl

attribute [local irreducible] runCompressor clearPrefix padExtraReturn

set_option maxRecDepth 8192 in
theorem prepFinalLength_outside (s : CPU) (count : BitVec 64) (value : s.mem.read64 (s.reg 8#5 + 64#64) = count)
    (block : Block) (first : 112 ≤ count.toNat % 128 → CompressorInput (padExtraEntry s) [block])
    (p : Addr) (frame : 112 ≤ count.toNat % 128 → outsideFrame (padExtraEntry s) p)
    (digest : 64 ≤ (p - s.reg 8#5).toNat) (buffer : 112 ≤ (p - s.reg 18#5).toNat) :
    (prepFinalLength s (count.toNat % 128)).mem.cells p = s.mem.cells p := by
  have branch := paddingDecision_effect s count value
  by_cases short : count.toNat % 128 < 112
  · rw [prepFinalLength, if_pos short]
    exact congrArg (fun m => m.cells p) branch.memory
  · have long := Nat.le_of_not_gt short
    let entry := padExtraEntry s
    let result := padExtraReturn s
    have pressed := first long
    have checked : OneBlockResult entry result block := by
      have resultEq : result = runCompressor 1 entry := padExtraReturn_eq s
      rw [resultEq]
      exact runCompressor_one entry block pressed
    have called := extraBlockCall_effect (padDecision s)
    have ctx : entry.reg 10#5 = s.reg 8#5 := called.hash.trans branch.context
    have base : result.reg 18#5 = s.reg 18#5 :=
      (checked.saved 3).trans (called.buffer.trans branch.buffer)
    have remains : result.mem.cells p = entry.mem.cells p :=
      checked.outside p (frame long) ((congrArg (fun a : Addr => 64 ≤ (p - a).toNat) ctx).mpr digest)
    have clear := (clearSecondBlock result).2
    have preserve : (clearPrefix (execute clearSetup result) 14).mem.cells p = result.mem.cells p :=
      (congrArg (fun m => m.cells p) clear).trans
        (writeWords_outside _ _ _ _ p ((congrArg (fun a : Addr => 112 ≤ (p - a).toNat) base).mpr buffer))
    have before : entry.mem = s.mem := called.memory.trans branch.memory
    have bytes : entry.mem.cells p = s.mem.cells p := congrArg (fun m => m.cells p) before
    have clear : (clearPrefix (execute clearSetup (padExtraReturn s)) 14).mem.cells p = s.mem.cells p :=
      (preserve.trans remains).trans bytes
    rw [prepFinalLength, if_neg short]
    exact clear

end Crypto.SHA512OneShot.RISCV64
