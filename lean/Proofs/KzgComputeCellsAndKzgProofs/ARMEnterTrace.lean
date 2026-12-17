import Proofs.KzgComputeCellsAndKzgProofs.ARMFirst

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents frameEnterEvents save_code_events
  decodedEvents_append enter_code enteredState)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

def straightObs (pc sp : Word) : InstructionObservation := ⟨pc,pc+4#64,sp,sp,[]⟩

def beforeTrace (base sp : Word) :=
  frameEnterEvents base sp 96 ++
    [straightObs (base + 28#64) (sp - 96#64),straightObs (base + 32#64) (sp - 96#64),
     straightObs (base + 36#64) (sp - 96#64),straightObs (base + 40#64) (sp - 96#64),
     straightObs (base + 44#64) (sp - 96#64),straightObs (base + 48#64) (sp - 96#64),straightObs (base + 52#64) (sp - 96#64)]

def enterTrace (base sp ptr next : Word) :=
  beforeTrace base sp ++
   [⟨base + 56#64,base + 60#64,sp - 96#64,sp - 96#64,[⟨false,ptr,8⟩]⟩,
    straightObs (base + 60#64) (sp - 96#64),
    ⟨base + 64#64,next,sp - 96#64,sp - 96#64,[]⟩]

theorem before_trace (s : State) (save : SaveGrants s) :
    decodedEvents beforeLoad s = beforeTrace s.pc s.sp := by
  rw [beforeLoad,decodedEvents_append,save_code_events s 96 save.aligned save.saveAligned save.writes,
      enter_code s 96 save.aligned save.saveAligned save.writes]
  let t := enteredState s 96
  change _ ++ [straightObs t.pc t.sp,straightObs (t.pc + 4#64) t.sp,
      straightObs (t.pc + 4#64 + 4#64) t.sp,straightObs (t.pc + 4#64 + 4#64 + 4#64) t.sp,
      straightObs (t.pc + 4#64 + 4#64 + 4#64 + 4#64) t.sp,straightObs (t.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) t.sp,straightObs (t.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) t.sp] = _
  simp [beforeTrace,t,enteredState,BitVec.add_assoc]

theorem load_trace (s : State) (read : s.mem.canRead (s.readReg64 .x21) 8 = true) :
    instructionObservation loadSize s =
      ⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨false,s.readReg64 .x21,8⟩]⟩ := by
  unfold instructionObservation
  change InstructionObservation.mk _ (execute loadSize s).pc _ (execute loadSize s).sp _ = _
  rw [load_size s read]
  simp [loadSize,dataAccesses,evalAddrMode,State.advancePC,State.setPC,State.writeReg64,
    State.readReg64,State.readReg,MemWidth.bytes]
  all_goals rfl

theorem enter_trace (s : State) (save : SaveGrants s)
    (read : (frameMem s 96).canRead (s.readReg64 .x2) 8 = true) :
    decodedEvents (enterCode ++ [capacityBranch]) s =
      enterTrace s.pc s.sp (s.readReg64 .x2) (runDecoded (enterCode ++ [capacityBranch]) s).pc := by
  change decodedEvents (beforeLoad ++ [loadSize,compareSize,capacityBranch]) s =
    enterTrace s.pc s.sp _ (runDecoded (beforeLoad ++ [loadSize,compareSize,capacityBranch]) s).pc
  rw [decodedEvents_append,before_trace _ save,run_append,before_effect _ save]
  let t := saved s
  let u := execute loadSize t
  let v := execute compareSize u
  change _ ++ [instructionObservation loadSize t,instructionObservation compareSize u,
    instructionObservation capacityBranch v] = enterTrace s.pc s.sp _ (execute capacityBranch v).pc
  have read' : t.mem.canRead (t.readReg64 .x21) 8 = true := read
  have cmp : instructionObservation compareSize u = straightObs u.pc u.sp := rfl
  have branch : instructionObservation capacityBranch v =
      ⟨v.pc,(execute capacityBranch v).pc,v.sp,v.sp,[]⟩ := by
    have sp : (execute capacityBranch v).sp = v.sp := by
      unfold v
      rw [capacity_effect]
      rfl
    unfold instructionObservation
    change InstructionObservation.mk _ _ _ (execute capacityBranch v).sp _ = _
    rw [sp]
    rfl
  have pos : v.pc = u.pc + 4#64 := rfl
  have stk : v.sp = u.sp := rfl
  have up : u.pc = s.pc + 56#64 + 4#64 := by unfold u;rw [load_size t read'];rfl
  have us : u.sp = s.sp - 96#64 := by unfold u;rw [load_size t read'];rfl
  rw [load_trace _ read',cmp,branch,pos,stk,up,us,enterTrace]
  rw [show t.pc = s.pc + 56#64 from rfl,show t.sp = s.sp - 96#64 from rfl,show t.readReg64 .x21 = s.readReg64 .x2 from rfl]
  simp only [BitVec.add_assoc]
  rfl
end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
