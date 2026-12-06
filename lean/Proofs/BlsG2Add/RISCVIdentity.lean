import Proofs.BlsG2Add.RISCVProjection
import Proofs.BlsG2Double.ZeroWords

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero reg_advance pc_advance)
open Crypto.BlsG2Double (zeroPair)
open Crypto.BlsG2Double.RISCV64 (testCycle test_grants loop loopEvents scan_loop complete_scan)
open Crypto.AES128CTR.RISCV64 (Op runDecoded DataGrants observations run_core run_keeps_register)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def testInit (s : CPU) (r : Reg) := execute (testSetup r) s
def testDone (s : CPU) (r : Reg) := loop testCycle 12 (testInit s r)
def identityDone (s : CPU) (r d : Reg) := runDecoded (masked d) (testDone s r)

def identityEvents (s : CPU) (r d : Reg) :=
  (observations (aesOps (testSetup r)) s ++ loopEvents testCycle (testInit s r) 12) ++
    observations (masked d) (testDone s r)

private theorem test_init (s : CPU) (r : Reg) :
    let t := testInit s r
    t.mem = s.mem ∧ t.reg 29#5 = s.reg r+192#64 ∧
      t.reg 7#5 = 12#64 ∧ t.reg 5#5 = 0#64 ∧ t.pc = s.pc+8#64 := by
  simp [testInit,testSetup,imm,execute,scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_zero,reg_advance,pc_advance,
    show s.reg 0#5 = 0#64 from reg_zero s,BitVec.add_assoc]

theorem identity_native {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} {r d : Reg}
    (ready : AtWrapper c.cpu s off) (nonzero : d ≠ 0#5) (side : Bool)
    (source : s.reg r = BlsG2Add.source (layout c.cpu) side)
    (setup : checkFragment riscvInstructions off (aesOps (testSetup r)) = true)
    (cycle : checkFragment riscvInstructions (off+8) (aesOps testCycle) = true)
    (close : checkFragment riscvInstructions (off+24) (masked d) = true) :
    let out := identityDone s r d
    Path c.cpu s (identityEvents s r d) out ∧ out.mem = s.mem ∧
    out.pc = c.cpu.pc+BitVec.ofNat 64 (off+32) ∧
    out.reg d = mask (zeroPair (inputValue (layout c.cpu) s.mem side 2)) := by
  let init := testInit s r
  let middle := testDone s r
  have enter := fragment_path ready.placed ready.pc setup (DataGrants.no_memory _ _ rfl)
  obtain ⟨mem,ptr,count,zero,loc⟩ := test_init s r
  have onLoop : init.pc = c.cpu.pc+BitVec.ofNat 64 (off+8) := by
    change init.pc = _ at loc
    rw [loc,ready.pc,BitVec.ofNat_add,BitVec.add_assoc]
  have scanned : Path c.cpu init (loopEvents testCycle init 12) middle := by
    apply loop_path (enter.keeps_placed ready.placed) cycle 12
    · intro i fits
      change (loop testCycle i init).pc = _
      rw [(scan_loop init count i (by omega)).2,if_neg (by omega : i ≠ 12)]
      exact onLoop
    · intro i fits
      have known := (scan_loop init count i (by omega)).1
      apply test_grants
      change (Access.read ((loop testCycle i init).reg 29#5) .double).permitted (loop testCycle i init).mem = true
      rw [known.cursor,known.memory,show init.mem = s.mem from mem,show init.reg 29#5 = _ from ptr,source]
      rw [BitVec.add_assoc,← show BitVec.ofNat 64 192 = 192#64 from rfl,← BitVec.ofNat_add]
      exact ready.windows.source side (192+8 * i) (by omega) (by change _ ≤ 288; omega)
  have finished := scan_loop init count 12 (by decide)
  have maskPC : middle.pc = c.cpu.pc+BitVec.ofNat 64 (off+24) := by
    change (loop testCycle 12 init).pc = _
    rw [finished.2,if_pos rfl,onLoop,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have proofSoFar := enter.append scanned
  have last := Path.one (proofSoFar.keeps_placed ready.placed) .wrapper close maskPC
    (DataGrants.no_memory _ _ (by cases d; rfl))
  obtain ⟨outMem,exactMask,outPC⟩ := masked_value middle d nonzero
  have acc := complete_scan init count zero
  change (loop testCycle 12 init).reg 5#5 = _ at acc
  change init.mem = s.mem at mem
  change init.reg 29#5 = _ at ptr
  refine ⟨proofSoFar.append last,outMem.trans (finished.1.memory.trans mem),?_,?_⟩
  · change (runDecoded (masked d) middle).pc = _
    rw [outPC,maskPC,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · change (runDecoded (masked d) middle).reg d = _
    rw [exactMask,show middle.reg 5#5 = _ from acc,mem,ptr,source]
    rw [BlsG2Double.zero_components]
    rfl

end Crypto.BlsG2Add.RISCV64
