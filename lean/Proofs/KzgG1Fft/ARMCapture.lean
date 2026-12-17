import Proofs.KzgG1Fft.ARMExit

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


structure Context where
  entry : State
  k : Nat

abbrev Context.frame (c : Context) := layoutAt c.entry
abbrev Context.req (c : Context) := request c.entry c.k
abbrev Context.base (c : Context) := c.entry.pc
def captured (c : Context) := runDecoded setup c.entry
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
def pointers := setupOps.drop 8
theorem capture_bytes : setup = callerEnter 320 ++ pointers := by decide +kernel
def strideAt (c : Context) := c.base + BitVec.ofInt 64 Image.arm64StrideDelta
def Live (s : State) := s.status = .Running
def entryEvents (c : Context) := decodedEvents setup c.entry

structure Initialized (c : Context) (s : State) : Prop where
  stack : s.sp = c.frame.low
  vals : s.readReg64 .x19 = c.req.vals
  size : s.readReg64 .x20 = (savedMemory c.entry).read64 c.req.count
  roots : s.readReg64 .x21 = c.req.table
  localBase : s.readReg64 .x22 = c.frame.low
  state : s.readReg64 .x0 = c.req.vals
  count : s.readReg64 .x1 = c.req.count
  stride : s.readReg64 .x2 = strideAt c
  memory : view s = savedMemory c.entry
  pc : s.pc = c.base + 52#64
  live : Live s

theorem initial_effect (c : Context) (live : Live c.entry) (aligned : c.entry.spAligned = true)
    (frameAligned : (c.entry.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, c.entry.mem.canWrite (c.entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (count : (savedMemory c.entry).canRead c.req.count 8 = true) :
    Initialized c (captured c) := by
  unfold captured
  rw [capture_bytes,run_append,enter_caller _ _ aligned frameAligned writable]
  simp (config := {decide := true}) [Context.req,request,State.readReg64,RegFile.read,savedMemory] at count
  constructor <;>
    simp (config := {decide := true}) [State.spAligned,reserveLocals,enteredState,view,savedMemory,Live,runDecoded,pointers,setupOps,
      execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,execLdr,Memory.readSized,MemWidth.bytes,checkAddrSPAligned,
      AddrMode.baseReg,checkRegSPAligned,evalAddrMode,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.setPC,State.advancePC,RegFile.read,RegFile.write,
      BitVec.add_assoc,BitVec.sub_sub,count,execAddSubImm,evalAddSub,addWithCarry64_add,strideAt,Context.req,request,Context.base,Context.frame,layoutAt,
      Stack.low,Image.arm64StrideDelta]
  all_goals exact live

#print axioms initial_effect

end Crypto.Kzg.G1Fft.ARM64
