import Proofs.BlsFinalExponentiation.ARMShort

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFp12CyclotomicPow.ARM64 (PlatformFrame save_alignment)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Mul (element isCanonical coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree)
open Crypto.HMACSHA256 (stackRegion_valid)
open Arm64 (State)

variable {base : Word}

def setup : List Arm64.Instr :=
  [move .x19 .x2,move .x20 .x0,addImm .x21 .x1 8,
   .adr false .x22 (BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentOffset))]

def setupTrace (pc sp : Word) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
   ⟨pc+8#64,pc+12#64,sp,sp,[]⟩,⟨pc+12#64,pc+16#64,sp,sp,[]⟩]

theorem setup_effect (s : State) :
    let t := runDecoded setup s
    t.readReg64 .x19 = s.readReg64 .x2 ∧ t.readReg64 .x20 = s.readReg64 .x0 ∧
    t.readReg64 .x21 = s.readReg64 .x1 + 8#64 ∧ t.readReg64 .x22 = s.pc + 24912#64 ∧
    t.pc = s.pc + 16#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    decodedEvents setup s = setupTrace s.pc s.sp := by
  simp (config := {decide := true}) [setup,setupTrace,move,addImm,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,
    Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,addWithCarry64_add,Arm64.shiftVal,
    Arm64.shift64,arm64ExponentDelta,arm64ExponentOffset,BitVec.add_assoc]

structure Captured (c : Invocation base) (t : State) : Prop where
  path : LinkedExecution base c.cpu (guardTrace base c.cpu.sp (c.cpu.readReg64 .x1) c.size ++
    setupTrace (base + 48#64) (c.cpu.sp - 96#64)) t
  cursor : Cursor base (c.cpu.sp - 96#64) c.layout 64 t
  platform : PlatformFrame c.cpu t
  memory : t.mem = frameMem c.cpu 96#64
  canonical : isCanonical t.mem c.layout.input
  input : element t.mem c.layout.input = element c.cpu.mem (c.cpu.readReg64 .x0)

theorem setup_resources (c : Invocation base) (fit : needed ≤ c.size)
    {t : State} {events} (run : LinkedExecution base c.cpu events t)
    (memory : t.mem = frameMem c.cpu 96#64) : Resources base c.layout t := by
  have r := c.resources fit
  have stable (p : Word) (hit : Constant base p) : t.mem.cells p = c.cpu.mem.cells p := by
    rw [memory]
    exact c.saved p (fun inside => (c.separated p (.inl (c.save_inside p inside))).1 hit)
  refine ⟨r.placement,r.valid,r.table,r.aligned,fun i => run.keeps_code (r.loaded i),
    r.data.keep r.placement stable, fun p hit => path_readable run _ _ (r.tables p hit),
    fun i p hit => path_readable run _ _ (r.inputs i p hit),
    fun p hit => path_readable run _ _ (r.area p hit),?_⟩
  intro p hit
  obtain ⟨write,other⟩ := r.write p hit
  refine ⟨?_,other⟩
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.keeps_permissions]

theorem setup_input (c : Invocation base) (m : Arm64.Memory) (memory : m = frameMem c.cpu 96#64) :
    isCanonical m c.layout.input ∧ element m c.layout.input = element c.cpu.mem (c.cpu.readReg64 .x0) := by
  have eq (i : Fin 2) := fp6_bytes_agree m c.cpu.mem (coefficient_valid c.valid.source i)
    (fun p hit => by
      rw [memory]
      exact c.saved p (fun stk => c.stackInput p ⟨c.save_inside p stk,coefficient_inside c.valid.source i p hit⟩))
  have ptr : c.layout.input = (buffers c.cpu c.size).src := rfl
  rw [ptr]
  constructor
  · intro i
    rw [eq i]
    exact c.canonical i
  · unfold element
    have low := eq 0
    have high := eq 1
    simp [coefficientAt] at low high
    rw [low,high]
    rfl

theorem capture_run (c : Invocation base) {s : State} (g : Guard c s) (fit : needed ≤ c.size) :
    Captured c (runDecoded setup s) := by
  have pc : s.pc = base + BitVec.ofNat 64 48 := by
    rw [g.pc,distance,if_pos fit,BitVec.add_assoc]
    rfl
  obtain ⟨x,y,z,w,next,m,sp,live,obs⟩ := setup_effect s
  have code : checkStraightLine program 48 setup = true := fragments.2.2.2.2.1
  have setupRun := linear_path code pc (g.path.keeps_code (c.loaded .wrapper)) (live.trans g.live)
  rw [obs,pc,g.sp] at setupRun
  have path := g.path.append setupRun
  have memory := m.trans g.memory
  have keep := decoded_register_frame (fun n => n == 18) setup s (by decide +kernel)
  have input := setup_input c _ memory
  refine ⟨path,⟨?_,live.trans g.live,sp.trans g.sp,?_,c.room,rfl,stackRegion_valid _ _ c.room,
    ⟨x.trans g.arg2,y.trans g.arg0,?_,?_⟩,setup_resources c fit path memory,by intro bad; omega⟩,
    g.platform.trans ⟨keep.regs 18#5 (by decide),keep.vectors,keep.fpsr,keep.threadPointer⟩,
    memory,input.1,input.2⟩
  · rw [next,pc,BitVec.add_assoc]
    rfl
  · rw [State.spAligned,sp,g.sp]
    simp [save_alignment _ (eq_of_beq c.stackAligned)]
  · rw [z,g.arg1]
    rfl
  · rw [w,pc,BitVec.add_assoc]
    rfl

end Crypto.BlsFinalExponentiation.ARM64
