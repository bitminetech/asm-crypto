import Proofs.KzgComputeChallenge.RISCVFinish
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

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
    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 148#64)

    : ∃ last v, Marked c env tick m u (successTrace base) 150 0 last v := by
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

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
def reject := invalidCode.take 1
def rejectFragment := reject.filterMap projectWrapper
theorem reject_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 212 rejectFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 212 rejectFragment = true
  decide +kernel
theorem reject_lift : rejectFragment.map Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core = reject := by decide +kernel

def rejectTrace (base : Addr) : Trace := [[.fetch (base + 212#64) 2]]

theorem reject_trace (pc : u.pc = base + 212#64) : observations rejectFragment u = rejectTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem reject_path (h : Intact c u) (pc : u.pc = base + 212#64) :
    Replay (images base) u (rejectTrace base) (runCode reject u) ∧
    Allowed rom base s size (rejectTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute rejectFragment u = runCode reject u := by rw [lifted_execute,reject_lift]
    rw [← reject_trace pc,← steps]
    exact fragment_replay (r := ()) (reject_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [rejectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 212 2 (by decide +kernel)

theorem mark_tiny (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 180#64)

    : ∃ last v, Marked c env tick m u (tinyTrace base) 182 1 last v := by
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
    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 212#64)

    : ∃ last v, Marked c env tick m u (rejectTrace base) 214 13 last v := by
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

#print axioms mark_reject
#print axioms mark_tiny
#print axioms mark_success

end Crypto.Kzg.ComputeChallenge.RISCV64
