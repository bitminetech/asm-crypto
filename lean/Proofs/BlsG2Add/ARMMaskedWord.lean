import Proofs.BlsG2Add.ARMSelectCode
import Proofs.BlsG2Add.Selection

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)

def wordAddress (s : State) (r : Reg) : Word := s.readReg64 r + s.readReg64 .x13

def readWord (s : State) (r : Reg) : Word := s.mem.read64 (wordAddress s r)

def mixWord (left right bits : Word) : Word := left ^^^ ((right ^^^ left) &&& bits)

def finalWord (s : State) : Word :=
  mixWord (mixWord (mixWord (mixWord (readWord s .x26) (readWord s .sp) (s.readReg64 .x23))
    (readWord s .x27) (s.readReg64 .x22)) (readWord s .x19) (s.readReg64 .x25))
    (readWord s .x20) (s.readReg64 .x24)

structure WordAccess (s : State) : Prop where
  aligned : s.spAligned = true
  infinity : s.mem.canRead (wordAddress s .x26) 8 = true
  doubled : s.mem.canRead (wordAddress s .sp) 8 = true
  generic : s.mem.canRead (wordAddress s .x27) 8 = true
  first : s.mem.canRead (wordAddress s .x19) 8 = true
  second : s.mem.canRead (wordAddress s .x20) 8 = true
  result : s.mem.canWrite (wordAddress s .x21) 8 = true

private theorem index_flag (value : Word) :
    (Arm64.AddWithCarry64 (value+8#64) 18446744073709551327#64 true).2.z =
      ((value+8#64) == 288#64) := by
  have bits : (1#65 + (18446744073709551327#65 + (value+8#64).zeroExtend 65)).setWidth 64 =
        (value+8#64)-288#64 := by
    rw [BitVec.setWidth_add _ _ (by decide),BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth,BitVec.sub_eq_add_neg]
    bv_omega
  simp [Arm64.AddWithCarry64,bits]
  bv_omega

structure CycleEffect (s t : State) : Prop where
  value : t.mem = s.mem.write64 (wordAddress s .x21) (finalWord s)
  index : t.readReg64 .x13 = s.readReg64 .x13 + 8#64
  status : t.status = s.status
  pc : t.pc = s.pc + 80#64
  limit : t.pstate.z = ((s.readReg64 .x13+8#64) == 288#64)
  stack : t.sp = s.sp
  frame : ∀ r ∈ ([.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] : List Reg),
    t.readReg64 r = s.readReg64 r

theorem cycle_effect (s : State) (g : WordAccess s) :
    CycleEffect s (runDecoded selectCycle s) := by
  rcases g with ⟨aligned,inf,dbl,gen,first,second,dst⟩
  unfold State.spAligned at aligned
  simp [wordAddress,State.readReg64,State.readReg,Arm64.RegFile.read,Arm64.Reg.sp,Arm64.Reg.x13,
    Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x26,Arm64.Reg.x27] at inf dbl gen first second dst
  have kept :
      ∀ r ∈ ([.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] : List Reg),
        (runDecoded selectCycle s).readReg64 r = s.readReg64 r := by
    intro r held
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [selectCycle,selectWith,indexed,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.execStr,
        Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.execAddSubImm,Arm64.evalAddSub,
        Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.extendVal,
        Arm64.Memory.readSized,Arm64.Memory.writeSized,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
        State.setMem,State.setPState,State.advancePC,State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.sp,Arm64.Reg.xzr,
        Arm64.Reg.x9,Arm64.Reg.x10,Arm64.Reg.x13,Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,
        Arm64.Reg.x23,Arm64.Reg.x24,Arm64.Reg.x25,Arm64.Reg.x26,Arm64.Reg.x27,
        State.spAligned,aligned,inf,dbl,gen,first,second,dst,addWithCarry64_add,BitVec.add_assoc]
  refine ⟨?_,?_,?_,?_,?_,?_,kept⟩ <;>
    simp [selectCycle,selectWith,indexed,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.execStr,
      Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.execAddSubImm,Arm64.evalAddSub,
      Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.extendVal,
      Arm64.Memory.readSized,Arm64.Memory.writeSized,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
      State.setMem,State.setPState,State.advancePC,State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.sp,Arm64.Reg.xzr,
      Arm64.Reg.x9,Arm64.Reg.x10,Arm64.Reg.x13,Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,
      Arm64.Reg.x23,Arm64.Reg.x24,Arm64.Reg.x25,Arm64.Reg.x26,Arm64.Reg.x27,wordAddress,readWord,finalWord,mixWord,
      State.spAligned,aligned,inf,dbl,gen,first,second,dst,addWithCarry64_add,BitVec.add_assoc,index_flag]

theorem final_word_selected (s : State) (pZero qZero sameX sameY : Bool)
    (p : s.readReg64 .x24 = mask pZero) (q : s.readReg64 .x25 = mask qZero)
    (x : s.readReg64 .x22 = mask (!sameX)) (y : s.readReg64 .x23 = mask sameY) :
    finalWord s =
      (if pZero then readWord s .x20 else if qZero then readWord s .x19 else
        if sameX then if sameY then readWord s .sp else readWord s .x26 else readWord s .x27) := by
  unfold finalWord
  rw [p,q,x,y]
  exact selectedWord_eq pZero qZero sameX sameY (readWord s .x19) (readWord s .x20)
    (readWord s .sp) (readWord s .x27) (readWord s .x26)

end Crypto.BlsG2Add.ARM64
