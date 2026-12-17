import Proofs.KzgComputeBlobKzgProof.RISCVFinish
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}

structure Marked (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (es : Trace) (off : Nat) (status : Addr)
    (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u es last v
  intact : Intact c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.pc = base + BitVec.ofNat 64 off
  result : v.reg 10#5 = status

theorem mark_success (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 150#64)

    : ∃ last v, Marked c env tick m u (successTrace base) 152 0 last v := by
  obtain ⟨path,rights⟩ := success_path h pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view h.code path rights
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm
  have regs (i : Reg) : v.reg i = (runCode success u).reg i := by unfold CPU.reg;rw [← same.registers]
  refine ⟨last,v,run,h.transport eq,Preserved.of_cells c eq,
    ⟨(regs _).trans ?_,(regs _).trans ?_,(regs _).trans ?_⟩,
    same.pc.symm.trans ?_,(regs _).trans ?_⟩
  all_goals
    simp (config := {decide := true}) [tiny,shortCode,success,runCode, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.step,
      Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, Crypto.RISCV64.reg_zero, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put,
      r.stack,r.gp,r.tp,pc,BitVec.add_assoc]
  all_goals rfl

theorem mark_tiny (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 182#64)

    : ∃ last v, Marked c env tick m u (tinyTrace base) 184 1 last v := by
  obtain ⟨path,rights⟩ := tiny_path h pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view h.code path rights
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm
  have regs (i : Reg) : v.reg i = (runCode tiny u).reg i := by unfold CPU.reg;rw [← same.registers]
  refine ⟨last,v,run,h.transport eq,Preserved.of_cells c eq,
    ⟨(regs _).trans ?_,(regs _).trans ?_,(regs _).trans ?_⟩,
    same.pc.symm.trans ?_,(regs _).trans ?_⟩
  all_goals
    simp (config := {decide := true}) [tiny,shortCode,success,runCode, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.step,
      Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, Crypto.RISCV64.reg_zero, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put,
      r.stack,r.gp,r.tp,pc,BitVec.add_assoc]
  all_goals rfl

theorem mark_reject (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 214#64)

    : ∃ last v, Marked c env tick m u (rejectTrace base) 216 13 last v := by
  obtain ⟨path,rights⟩ := reject_path h pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view h.code path rights
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm
  have regs (i : Reg) : v.reg i = (runCode reject u).reg i := by unfold CPU.reg;rw [← same.registers]
  refine ⟨last,v,run,h.transport eq,Preserved.of_cells c eq,
    ⟨(regs _).trans ?_,(regs _).trans ?_,(regs _).trans ?_⟩,
    same.pc.symm.trans ?_,(regs _).trans ?_⟩
  all_goals
    simp (config := {decide := true}) [reject,invalidCode,success,runCode, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.step,
      Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, Crypto.RISCV64.reg_zero, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put,
      r.stack,r.gp,r.tp,pc,BitVec.add_assoc]
  all_goals rfl

#print axioms mark_tiny
#print axioms mark_success

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
