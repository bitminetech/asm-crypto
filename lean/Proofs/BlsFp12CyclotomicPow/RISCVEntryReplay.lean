import Proofs.BlsFp12CyclotomicPow.RISCVContext

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)

def shape (ops : List Crypto.Poly1305.RISCV64.Op) := ops.map Crypto.AES128CTR.RISCV64.Op.core

def enterOps : List Crypto.Poly1305.RISCV64.Op :=
  [Crypto.Poly1305.RISCV64.scalar (.addi 2 2 (-624#64)) 4,
   Crypto.Poly1305.RISCV64.scalar (.store .double 1 2 576) 4, Crypto.Poly1305.RISCV64.scalar (.store .double 9 2 584) 4,
   Crypto.Poly1305.RISCV64.scalar (.store .double 18 2 592) 4, Crypto.Poly1305.RISCV64.scalar (.store .double 19 2 600) 4,
   Crypto.Poly1305.RISCV64.scalar (.store .double 20 2 608) 4]

def leaveOps : List Crypto.Poly1305.RISCV64.Op :=
  [Crypto.Poly1305.RISCV64.scalar (.addi 10 0 0) 2,
   Crypto.Poly1305.RISCV64.scalar (.load .double 1 2 576) 4, Crypto.Poly1305.RISCV64.scalar (.load .double 9 2 584) 4,
   Crypto.Poly1305.RISCV64.scalar (.load .double 18 2 592) 4, Crypto.Poly1305.RISCV64.scalar (.load .double 19 2 600) 4,
   Crypto.Poly1305.RISCV64.scalar (.load .double 20 2 608) 4, Crypto.Poly1305.RISCV64.scalar (.addi 2 2 624) 4, Crypto.Poly1305.RISCV64.scalar .ret 2]

def allocate := enterOps.take 1
def spill := enterOps.drop 1
def release := leaveOps.take 6
def finish := leaveOps.drop 6

theorem save_partition : saveFrame = allocate.map .core ++ spill.map .core := rfl

theorem frame_checks :
    checkFragment 0 (allocate.map .core) = true ∧
    checkFragment 4 (spill.map .core) = true ∧
    checkFragment 0x18 captureArgs = true ∧
    checkFragment 0xcc restoreFrame = true ∧
    sizedPhaseChecked 624 [] [] (shape allocate) = true ∧
    sizedPhaseChecked 624 [] [2] (shape spill) = true ∧
    sizedPhaseChecked 624 [2] [] (shape release) = true ∧
    sizedPhaseChecked 624 [] [] (shape finish) = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem frame_grants {bytes : Nat} {reads writes : List Crypto.RISCV64.Reg}
    {ops : List Crypto.Poly1305.RISCV64.Op} {s : CPU}
    (windows : SizedWindows bytes reads writes s)
    (checked : sizedPhaseChecked bytes reads writes (shape ops) = true) :
    DataGrants (ops.map .core) s := by
  have data := sized_phase_grants windows checked
  clear windows checked
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      Crypto.AES128CTR.RISCV64.DataGrants (shape tail) (op.step s) at data
    exact ⟨data.1, ih data.2⟩

theorem allocate_effect (s : CPU) :
    let out := execute (allocate.map .core) s
    out.pc = s.pc + 4#64 ∧ out.reg 2#5 = (scratch s).base ∧ out.mem = s.mem := by
  rw [scratch_base]
  simp (config := {decide := true}) [allocate, enterOps, execute,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.put, CPU.reg, CPU.advance, BitVec.sub_eq_add_neg]

theorem spilled_offset (s : CPU) (n : Nat) :
    (scratch s).base + BitVec.ofNat 64 n = (stack s).base + BitVec.ofNat 64 (3104 + n) := by
  change s.reg 2#5 - 3728#64 + 3104#64 + BitVec.ofNat 64 n = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem capture_run {base : Addr} (c : Invocation base) :
    let out := execute capture c.cpu
    Path c.cpu c.cpu (observations capture c.cpu) out ∧ Pointers c.cpu out ∧ out.pc = c.cpu.pc + 32#64 ∧
      Context c.cpu out := by
  let first := execute (allocate.map .core) c.cpu
  let second := execute (spill.map .core) first
  have initial := fragment_observations frame_checks.1
    (show c.cpu.pc = c.cpu.pc + BitVec.ofNat 64 0 by simp) c.placed
    (frame_grants ⟨by simp, by simp⟩ frame_checks.2.2.2.2.1)
  have entered := allocate_effect c.cpu
  have place1 : Placed c.cpu first := by
    have mem : first.mem = c.cpu.mem := entered.2.2
    exact ⟨fun i => by rw [mem]; exact c.placed.image i,
      fun i => by rw [mem]; exact c.placed.execute i, fun x i h => by rw [mem]; exact c.placed.suffix x i h, c.placed.even⟩
  have access : SizedWindows 624 [] [2] first := by
    refine ⟨by simp, ?_⟩
    intro r mem n align fit
    obtain rfl : r = 2#5 := by simpa using mem
    rw [entered.2.1, spilled_offset]
    exact initial.granted _ (c.writeStack _ (by omega) (by change 3104 + n + 8 ≤ 3728; omega))
  have spilled := fragment_observations frame_checks.2.1 entered.1 place1
    (frame_grants access frame_checks.2.2.2.2.2.1)
  have saved : second = execute saveFrame c.cpu := by rw [save_partition, execute_append]
  have atArgs : second.pc = c.cpu.pc + 24#64 := by rw [saved]; exact (save_effect c.cpu).2.1
  have oldRegs : second.regs = (c.cpu.put 2#5 (scratch c.cpu).base).regs := by rw [saved]; exact (save_effect c.cpu).1
  have memory : second.mem = savedMemory c.cpu := by rw [saved]; exact (save_effect c.cpu).2.2
  have framing := initial.append spilled
  have ctx : Context c.cpu second :=
    ⟨fun p stack _ => by rw [memory]; exact saved_outside c p (fun h => stack (savedArea_inside c p h)),
     fun p _ => by rw [memory], framing.permissions, framing.granted⟩
  have grant : DataGrants captureArgs second := by
    refine ⟨rfl, rfl, ?_, trivial⟩
    let projected := (scalar (.add 18 0 10) 2).step ((scalar (.add 9 0 12) 2).step second)
    have addr : projected.reg 11#5 = (exponentRegion c.cpu).base := by
      have baseReg : second.reg 11#5 = c.cpu.reg 11#5 := by
        unfold CPU.reg
        rw [oldRegs]
        exact by simp (config := {decide := true}) [CPU.put]
      simp (config := {decide := true}) [projected, scalar_step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, baseReg, exponentRegion]
    change (Access.read (projected.reg 11#5 + 0#64) .double).permitted projected.mem && true = true
    rw [addr, BitVec.add_zero]
    simpa using ctx.grants _ c.readExponent
  have args := fragment_observations frame_checks.2.2.1 atArgs (ctx.placed c) grant
  have effect := capture_effect c
  have endEq : execute capture c.cpu = execute captureArgs second := by rw [capture, execute_append, saved]
  have after : Context c.cpu (execute capture c.cpu) := ctx.of_mem_eq (effect.2.2.trans memory.symm)
  refine ⟨?_, effect.1, effect.2.1, after⟩
  rw [endEq, capture, save_partition, observations_append, observations_append, execute_append]
  exact initial.append (spilled.append args)

theorem branch_run {base : Addr} (c : Invocation base) (s : CPU) (ctx : Context c.cpu s)
    (pc : s.pc = c.cpu.pc + 0x20#64) (pointers : Pointers c.cpu s) :
    let out := publicBranch.step s
    Path c.cpu s [[Access.fetch (c.cpu.pc + 0x20#64) 4]] out ∧ Pointers c.cpu out ∧ Context c.cpu out ∧
      out.pc = c.cpu.pc + (if exponent c.cpu = 0#64 then 0x24#64 else 0x5c#64) := by
  have loaded := ctx.placed c
  have grants : (publicBranch.accesses s).all (Access.permitted s.mem) = true := by
    change (Access.fetch s.pc 4).permitted s.mem && true = true
    simpa using loaded.fetch_permitted 0x20 4 pc (by decide +kernel) (by decide)
  have step := step_at loaded 0x20 publicBranch pc (by decide) wrapper_sites.2.1 grants
  have lifted : Path c.cpu s [publicBranch.accesses s] (publicBranch.step s) := by
    simpa using Path.wrapper loaded.loaded (loaded.execute .wrapper) step (.nil _)
  have shape : publicBranch.step s =
      if exponent c.cpu = 0#64 then s.advance 4 else {s with pc := s.pc + 60#64} := by
    simp only [publicBranch, scalar_step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken]
    have zero : s.reg 0 = 0#64 := Crypto.RISCV64.reg_zero s
    rw [zero]
    change (if (s.reg 19 != 0#64) = true then _ else _) = _
    have word : s.reg 19 = exponent c.cpu := pointers.exponent
    rw [word]
    by_cases z : exponent c.cpu = 0#64 <;> simp [z]
  refine ⟨by simpa only [show publicBranch.accesses s = [Access.fetch s.pc 4] from rfl, pc] using lifted, ?_, ?_, ?_⟩
  · rw [shape]
    split <;> exact ⟨pointers.dst, pointers.src, pointers.exponent, pointers.sp⟩
  · apply ctx.of_mem_eq
    rw [shape]
    split <;> rfl
  · rw [shape]
    split <;> simp [CPU.advance, pc, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.RISCV64
