import Proofs.BlsXmd.ARMCode
import Proofs.KzgChallenge.ARMCopy

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.Kzg.Challenge.ARM64 (finishBlock decrement_branches)

/-- The two DST copies consume x24. The remaining four sites consume x11. -/
def source (dst : Bool) : Reg := if dst then .x24 else .x11

def skip : Instr := .cbz .W64 false .x12 20#64

def readByte (dst : Bool) : Instr := .ldr .W32 .B8 false .x9 (.PostIndex (source dst) 1)
def storeByte : Instr := .str .B8 .x9 (.PostIndex .x10 1)
def decrease : Instr := .addSubImm .W64 .SUBS .x12 .x12 1 false
def again : Instr := .bCond .NE (-12#64)
def cycle (dst : Bool) := [readByte dst,storeByte,decrease,again]

def guardState (s : State) := s.setPC
  (if s.readReg64 .x12 = 0#64 then s.pc + 20#64 else s.pc + 4#64)

theorem guard_step (s : State) :
    Arm64.execInstWithSvc Arm64.noSyscalls skip s = guardState s := by
  by_cases empty : s.readReg64 .x12 = 0#64 <;>
    simp (config := { decide := true }) [skip,guardState,Arm64.execInstWithSvc,
      State.readReg,State.setPC,State.advancePC,empty]

def afterRead (dst : Bool) (s : State) : State :=
  let p := s.readReg64 (source dst)
  let next := s.writeReg64 (source dst) (p+1)
  (next.writeReg .W32 .x9 ((s.mem.read8 p).zeroExtend 64)).advancePC

def afterStore (s : State) : State :=
  let p := s.readReg64 .x10
  let next := s.setMem (s.mem.write8 p ((s.readReg64 .x9).truncate 8))
  (next.writeReg64 .x10 (p+1)).advancePC

theorem load_step (dst : Bool) (s : State)
    (r : s.mem.canRead (s.readReg64 (source dst)) 1 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (readByte dst) s = afterRead dst s := by
  cases dst <;> simp only [source,Bool.false_eq_true,if_true,if_false,Reg.x11,Reg.x24] at r
  all_goals
    simp (config := { decide := true }) [readByte,source,afterRead,Arm64.execInstWithSvc,
      Arm64.execLdr,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode,Arm64.MemWidth.bytes,Memory.readSized,Reg.x11,Reg.x24,r]

theorem store_step (s : State) (w : s.mem.canWrite (s.readReg64 .x10) 1 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls storeByte s = afterStore s := by
  simp only [Reg.x10] at w
  simp (config := { decide := true }) [storeByte,afterStore,Arm64.execInstWithSvc,Arm64.execStr,
    Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,
    Arm64.MemWidth.bytes,Memory.writeSized,Reg.x10,w]

def advance (dst : Bool) (s : State) : State := finishBlock (afterStore (afterRead dst s))

structure Ready (dst : Bool) (s : State) : Prop where
  read : s.mem.canRead (s.readReg64 (source dst)) 1 = true
  write : s.mem.canWrite (s.readReg64 .x10) 1 = true

theorem cycle_step (dst : Bool) (s : State) (g : Ready dst s) :
    runDecoded (cycle dst) s = advance dst s := by
  change runDecoded [decrease,again] (Arm64.execInstWithSvc Arm64.noSyscalls storeByte
    (Arm64.execInstWithSvc Arm64.noSyscalls (readByte dst) s)) = _
  rw [load_step _ _ g.read,store_step _ (by cases dst <;> exact g.write)]
  exact decrement_branches _

structure Effect (dst : Bool) (s out : State) : Prop where
  src : out.readReg64 (source dst) = s.readReg64 (source dst) + 1#64
  dest : out.readReg64 .x10 = s.readReg64 .x10 + 1#64
  count : out.readReg64 .x12 = s.readReg64 .x12 - 1#64
  other : ∀ r : Reg, r ≠ .x9 → r ≠ .x10 → r ≠ source dst → r ≠ .x12 →
    out.readReg64 r = s.readReg64 r
  stack : out.sp = s.sp
  live : out.status = s.status
  pc : out.pc = s.pc + if s.readReg64 .x12 = 1#64 then 16 else 0
  memory : out.mem = s.mem.write8 (s.readReg64 .x10) (s.mem.read8 (s.readReg64 (source dst)))

theorem cycle_effect (dst : Bool) (s : State) : Effect dst s (advance dst s) := by
  cases dst <;> refine ⟨rfl,rfl,rfl,?_,rfl,rfl,?_,?_⟩
  all_goals
    first
    | intro r h0 h1 h2 h3
      unfold advance finishBlock afterStore afterRead
      cases r <;> simp_all [source,State.readReg64,State.writeReg64,State.writeReg,
        State.setPState,State.setPC,State.advancePC,State.setMem,Arm64.RegFile.read,Arm64.RegFile.write,
        Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x24]
    | change s.pc + 4#64 + 4#64 + (if s.readReg64 .x12 - 1#64 = 0#64 then 8 else -8) = _
      have last : s.readReg64 .x12 - 1#64 = 0#64 ↔ s.readReg64 .x12 = 1#64 := by bv_omega
      by_cases final : s.readReg64 .x12 = 1#64 <;> simp [last,final,BitVec.add_assoc]
    | simp (config := { decide := true }) [advance,finishBlock,afterStore,afterRead,source,
        State.readReg64,State.writeReg64,State.writeReg,State.setPState,State.setPC,
        State.advancePC,State.setMem,Arm64.RegFile.read,Arm64.RegFile.write,
        Reg.x11,Reg.x24,BitVec.truncate_eq_setWidth]

#print axioms guard_step
#print axioms load_step
#print axioms store_step
#print axioms cycle_step
#print axioms cycle_effect

end Crypto.BlsXmd.ARM64
