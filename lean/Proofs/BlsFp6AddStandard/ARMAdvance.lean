import Proofs.BlsFp6AddStandard.ARMCoefficient

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp6AddStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.BlsFp2AddStandard.ARM64 (entered entered_fields savedMemory)

def arguments (off : BitVec 12) (s : State) : State :=
  let a := s.writeReg64 .x0 (s.readReg64 .x19 + off.zeroExtend 64)
  let b := a.writeReg64 .x1 (s.readReg64 .x20 + off.zeroExtend 64)
  let out := b.writeReg64 .x2 (s.readReg64 .x21 + off.zeroExtend 64)
  out.setPC (s.pc + 12#64)

theorem args_effect (off : BitVec 12) (s : State) : runDecoded (args off) s = arguments off s := by
  simp (config := {decide := true}) [args, runDecoded, arguments,
    Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21]

theorem args_regs (off : BitVec 12) (s : State) :
    (arguments off s).readReg64 .x0 = s.readReg64 .x19 + off.zeroExtend 64 ∧
    (arguments off s).readReg64 .x1 = s.readReg64 .x20 + off.zeroExtend 64 ∧
    (arguments off s).readReg64 .x2 = s.readReg64 .x21 + off.zeroExtend 64 := by
  simp (config := {decide := true}) [arguments, State.readReg64, State.writeReg64, State.setPC,
    RegFile.read, RegFile.write]

theorem args_keeps (off : BitVec 12) (s : State) (r : BitVec 5) (reg : r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 2#5) :
    (arguments off s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [arguments, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
    reg.1, reg.2.1, reg.2.2]

structure PointerRegisters (start s : State) : Prop where
  a : s.readReg64 .x19 = start.readReg64 .x0
  b : s.readReg64 .x20 = start.readReg64 .x1
  dest : s.readReg64 .x21 = start.readReg64 .x2

theorem start_pointers (base : Word) (s : State) : PointerRegisters s (start base s) := by
  have fields := entered_fields s
  exact ⟨(invoke_reg base 28 (entered s) 19#5 (by decide)).trans fields.2.2.2.2.2.2.2.1,
    (invoke_reg base 28 (entered s) 20#5 (by decide)).trans fields.2.2.2.2.2.2.2.2.1,
    (invoke_reg base 28 (entered s) 21#5 (by decide)).trans fields.2.2.2.2.2.2.2.2.2⟩

theorem child_pointers {base : Word} {c : Call base} {i s t}
    (going : PointerRegisters c.cpu s) (back : ChildEffect c i s t) : PointerRegisters c.cpu t :=
  ⟨(back.keeps.regs 19 (by decide)).trans going.a,
    (back.keeps.regs 20 (by decide)).trans going.b,
    (back.keeps.regs 21 (by decide)).trans going.dest⟩

theorem child_inputs {base : Word} {c : Call base} {i s t}
    (going : Ready c i s) (back : ChildEffect c i s t) {trace} (route : Path base s trace t) :
    SharedInputs c t := by
  refine ⟨?_, fun p => (route.keeps_permissions p).trans (going.inputs.perms p)⟩
  intro p shared
  apply (going.inputs.cells p shared).trans
  apply (back.unchanged p ?_ ?_).symm
  · intro onStack
    exact shared_disjoint c shared (lower_member c.stackExtent onStack)
  · intro onLane
    have onOut := lane_member rfl c.dstExtent onLane
    rcases shared with code | code | code | constants | a | b
    · exact c.outputWrapper p ⟨onOut, code⟩
    · exact c.outputChild p ⟨onOut, code⟩
    · exact c.outputScalar p ⟨onOut, code⟩
    · exact c.outputPool p ⟨onOut, constants⟩
    · exact c.outputLeft p ⟨onOut, a⟩
    · exact c.outputRight p ⟨onOut, b⟩

def midOffset (i : Fin 3) : Nat := 16 + 16 * i.val
abbrev callOffset (i : Fin 3) : Nat := midOffset i + 12
def midState (i : Fin 3) (s : State) : State := arguments (BitVec.ofNat 12 (laneOffset i)) s
def next (base : Word) (i : Fin 3) (s : State) : State := invoke base (callOffset i) (midState i s)

theorem nonfirst_call_sites {i : Fin 3} (second : i ≠ 0) :
    callOffset i = 44 ∨ callOffset i = 60 := by
  fin_cases i <;> simp_all [callOffset, midOffset]

theorem next_stage {base : Word} {c : Call base} {i s} (second : i ≠ 0)
    (pc : s.pc = base + BitVec.ofNat 64 (midOffset i)) (live : s.status = .Running)
    (loaded : (wrapper base).CodeLoaded s.mem) :
    ∃ events, Replay (wrapper base) s (args (BitVec.ofNat 12 (laneOffset i))) events (midState i s) ∧
      Path base s (events ++ [instructionObservation (branch (callOffset i)) (midState i s)]) (next base i s) := by
  have checked : Crypto.Poly1305.ARM64.checkStraightLine wrapper (midOffset i)
      (args (BitVec.ofNat 12 (laneOffset i))) = true := by
    fin_cases i
    · exact (second rfl).elim
    · exact checked_fragments.2.2.1
    · exact checked_fragments.2.2.2.2.1
  have effect : runDecoded (args (BitVec.ofNat 12 (laneOffset i))) s = midState i s :=
    args_effect _ _
  obtain ⟨events, replay, path⟩ := wrapper_path checked pc loaded ((congrArg State.status effect).trans live)
  rw [effect] at replay path
  have atBranch : (midState i s).pc = base + BitVec.ofNat 64 (callOffset i) := by
    change s.pc + 12#64 = _
    rw [pc, callOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨events, replay, path.append (branch_path atBranch (.inr (nonfirst_call_sites second))
    (path.keeps_code loaded) live)⟩

theorem next_ready {base : Word} {c : Call base} {i s} (second : i ≠ 0)
    (live : s.status = .Running) (sp : s.sp = c.cpu.sp - 48#64) (pointers : PointerRegisters c.cpu s)
    (inputs : SharedInputs c s)
    (childLoaded : (child base).CodeLoaded s.mem)
    (scalarLoaded : (Crypto.BlsFp2AddStandard.ARM64.scalar (childBase base)).CodeLoaded s.mem) :
    Ready c i (next base i s) := by
  have addr : (BitVec.ofNat 12 (laneOffset i)).zeroExtend 64 = BitVec.ofNat 64 (laneOffset i) := by
    fin_cases i <;> decide
  have regs := args_regs (BitVec.ofNat 12 (laneOffset i)) s
  rw [addr, pointers.a, pointers.b, pointers.dest] at regs
  refine ⟨rfl, childLoaded, scalarLoaded, live, ?_, ?_, ?_, ?_, ?_, ?_, ⟨inputs.cells, inputs.perms⟩⟩
  · exact (invoke_reg base _ (midState i s) 0#5 (by decide)).trans regs.1
  · exact (invoke_reg base _ (midState i s) 1#5 (by decide)).trans regs.2.1
  · exact (invoke_reg base _ (midState i s) 2#5 (by decide)).trans regs.2.2
  · change ((next base i s).sp &&& 15#64 == 0#64) = true
    rw [next, invoke_sp]
    change ((s.sp &&& 15#64) == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (outer_aligned c)
  · rw [next, invoke_link]
    rcases nonfirst_call_sites second with site | site <;> rw [site]
    · exact Crypto.BlsFp2AddStandard.ARM64.branch_align base c.alignedCode true
    · simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, Nat.add_mod, c.alignedCode]
  · rw [next, invoke_sp]
    exact sp

theorem next_pointers (base : Word) (i : Fin 3) {s t : State} (before : PointerRegisters s t) :
    PointerRegisters s (next base i t) := by
  exact ⟨(invoke_reg base _ (midState i t) 19#5 (by decide)).trans
      ((args_keeps _ t 19#5 (by decide)).trans before.a),
    (invoke_reg base _ (midState i t) 20#5 (by decide)).trans
      ((args_keeps _ t 20#5 (by decide)).trans before.b),
    (invoke_reg base _ (midState i t) 21#5 (by decide)).trans
      ((args_keeps _ t 21#5 (by decide)).trans before.dest)⟩

end Crypto.BlsFp6AddStandard.ARM64
