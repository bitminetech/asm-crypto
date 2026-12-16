import Proofs.BlsG2InSubgroup.RISCVCollect
import Proofs.BlsG2InSubgroup.RISCVRun
import Proofs.BlsG2InSubgroup.Flag
import Proofs.BlsG2InSubgroup.RISCVFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)


open Crypto.X25519.Invert.RISCV64 (observations_append dataGrants_append)
private theorem reload (s : CPU) (i : Fin 5) :
    (execute leave s).reg (savedReg i.val) =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (864 + 8 * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [leave,savedReg,saved,frameSlot,frameSlots,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc] <;> rfl

theorem leave_effect (s : CPU) :
    let t := execute leave s
    t.mem = s.mem ∧ t.reg 10 = s.reg 10 ∧ t.reg 2 = s.reg 2 + 912#64 ∧ t.pc = t.reg 1 &&& ~~~1#64 := by
  simp (config := {decide := true}) [leave,savedReg,saved,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,CPU.reg,
    BitVec.add_assoc] <;> rfl

structure Returned (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : t.reg 10 = 0#64


theorem leave_kept (s : CPU) : Untouched s (execute leave s) := by
  intro i hi
  fin_cases i <;>
    simp (config := {decide := true}) [leave,saved,frameSlot,frameSlots,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc] at hi ⊢

theorem release {entry s : CPU} (a : Saved entry s) (valid : (frame entry).Valid)
    (sp : s.reg 2 = entry.reg 2 - 912#64) (even : (entry.reg 1).toNat % 2 = 0)
    (kept : Untouched entry s) (ok : s.reg 10 = 0#64) :
    Returned entry (execute leave s) := by
  obtain ⟨_,status,stack,pc⟩ := leave_effect s
  have back (i : Fin 5) : (execute leave s).reg (savedReg i.val) = entry.reg (savedReg i.val) := by
    rw [reload,sp,BitVec.ofNat_add,← BitVec.add_assoc,
      show entry.reg 2 - 912#64 + BitVec.ofNat 64 864 = (frame entry).base by
        change _ = entry.reg 2-48#64; bv_omega]
    exact a.word valid i
  refine ⟨?_,?_,?_,status.trans ok⟩
  · have link : (execute leave s).reg 1 = entry.reg 1 := back 0
    rw [pc,link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ even
  · rw [stack,sp,BitVec.sub_add_cancel]
  · intro i
    have h := kept.trans (leave_kept s)
    fin_cases i
    · exact back 0
    · exact h 1 (by decide)
    · exact back 1
    · exact back 2
    · exact back 3
    · exact back 4
    all_goals exact h _ (by decide)

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations leave s = observations leave t := by
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [leave,saved,observations, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc, pc,stack]

#print axioms release
end Crypto.BlsG2InSubgroup.RISCV64
