import Proofs.BlsClearCofactor.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

abbrev Trace := List (List Access)

theorem start_grants (s : CPU)
    (writes : ∀ i < 13,
      (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants start s := by
  rw [start,Crypto.X25519.Invert.RISCV64.dataGrants_append]
  exact ⟨enter_grants s writes,rfl,rfl,rfl,trivial⟩

theorem finish_grants (s : CPU)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants finish s := by
  refine ⟨rfl,leave_grants _ ?_⟩
  intro i hi
  simpa (config := {decide := true}) [Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg] using reads i hi

theorem block_grants (s : CPU) (n : Site) : DataGrants (block n) s := by
  fin_cases n <;> repeat first | exact rfl | exact trivial | constructor

theorem start_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations start s = observations start t := by
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [start,enter,saved,savePointers,observations, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc, pc,stack]

theorem finish_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations finish s = observations finish t := by
  have stack : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [finish,leave,saved,observations, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc, pc,stack]

theorem block_public (n : Site) {s t : CPU} (pc : s.pc = t.pc) :
    observations (block n) s = observations (block n) t := by
  fin_cases n <;>
    simp (config := {decide := true}) [block,op,plan,setup,arg,addrReg,Slot.offset,jump,observations, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc, pc]

#print axioms block_public
end Crypto.BlsClearCofactor.RISCV64
