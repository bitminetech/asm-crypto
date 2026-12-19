import Proofs.P256Sign.Publication
import Proofs.P256Sign.ARMSerialize

namespace Crypto.P256.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.P256.ModAdd.ARM64 (WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def okCode : List Instr := [.moveWide .W64 .MOVZ .x0 0 0]
def success := ((emit false ++ fetchWords 160) ++ emit true) ++ okCode

theorem success_bytes (os) : span os 333 17 = success := by cases os <;> decide +kernel

private theorem ok_effect (s : State) :
    let t := runDecoded okCode s
    t.readReg64 .x0 = 0 ∧ t.readReg64 .x18 = s.readReg64 .x18 ∧ Kept 4 s t := by
  refine ⟨?_,?_,rfl,rfl,rfl,?_,?_⟩
  all_goals try
    intro i lo hi
    have neq : i ≠ 0#5 := by bv_omega
    simp [okCode,runDecoded,execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,Reg.x0,State.advancePC,neq]
  all_goals simp (config := {decide := true}) [okCode,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,State.advancePC]

private theorem ok_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents okCode s = decodedEvents okCode t := by
  simp [okCode,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,
    State.advancePC,State.writeReg,State.writeReg64,pc,sp]

def slot (s : State) := s.sp + 160#64

structure CanWrite (s : State) : Prop where
  ready : Ready s
  reads : Reads s.mem (slot s)
  wr : WriteBlock s.mem (target false s)
  ws : WriteBlock s.mem (target true s)
  stack : Clear (slot s) (s.readReg64 .x21)
  pool : Clear (loadAt s) (s.readReg64 .x21)

structure Success (s t : State) : Prop where
  output : Published s.mem t.mem (s.readReg64 .x21) (limbs s) (readLimbs s.mem (slot s))
  status : t.readReg64 .x0 = 0
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 68#64
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18

def first (s : State) := runDecoded (emit false) s
def loadedS (s : State) := runDecoded (fetchWords 160) (first s)
def second (s : State) := runDecoded (emit true) (loadedS s)

structure Phases (s : State) : Prop where
  a : Written false s (first s)
  reads : Reads (first s).mem ((first s).sp + 160#64)
  b : Kept 12 (first s) (loadedS s)
  writes : WriteBlock (loadedS s).mem (target true (loadedS s))
  d : Written true (loadedS s) (second s)
  words : limbs (loadedS s) = readLimbs s.mem (slot s)

attribute [local irreducible] runDecoded

theorem Kept.keep {n s t} (h : Kept n s t) :
    t.readReg64 .x21 = s.readReg64 .x21 ∧ loadAt t = loadAt s ∧ t.readReg64 .x18 = s.readReg64 .x18 :=
  ⟨h.saved 21 (by decide) (by decide),h.saved 26 (by decide) (by decide),h.saved 18 (by decide) (by decide)⟩

theorem phases (s : State) (h : CanWrite s) : Phases s := by
  have a : Written false s (first s) := emit_effect false s h.wr
  have e : Emitted s.mem (first s).mem (s.readReg64 .x21) (limbs s) := emit_output false _ h.wr
  have reads : Reads (first s).mem ((first s).sp + 160#64) := by
    rw [a.memory,a.stack]
    intro i
    exact writeWords_canRead _ _ _ _ _ _ (h.reads i)
  have f : limbs (loadedS s) = readLimbs (first s).mem ((first s).sp + 160#64) ∧
      Kept 12 (first s) (loadedS s) := fetch_effect _ 160 reads
  have b := f.2
  have writes : WriteBlock (loadedS s).mem (target true (loadedS s)) := by
    have ptr : target true (loadedS s) = target true s := by
      simp only [target,b.keep.1,a.output]
    rw [ptr,b.memory,a.memory]
    obtain ⟨i,j,k,l⟩ := h.ws
    constructor <;> simp only [writeWords_canWrite,i,j,k,l]
  refine ⟨a,reads,b,writes,emit_effect true _ writes,?_⟩
  rw [f.1,a.stack]
  exact e.unchanged h.stack

theorem success_effect (s : State) (h : CanWrite s) : Success s (runDecoded success s) := by
  obtain ⟨a,_,b,w,d,y⟩ := phases s h
  obtain ⟨code,plat,last⟩ := ok_effect (second s)
  rw [success,run_append,run_append,run_append]
  change Success s (runDecoded okCode (second s))
  refine ⟨⟨(first s).mem,emit_output false _ h.wr,?_⟩,code,?_,?_,?_,?_⟩
  · rw [last.memory]
    have e : Emitted (loadedS s).mem (second s).mem ((loadedS s).readReg64 .x21 + 32#64)
        (limbs (loadedS s)) := emit_output true _ w
    rw [b.memory,b.keep.1,a.output,y] at e
    exact e
  · rw [last.stack,d.stack,b.stack,a.stack]
  · rw [last.pc,d.pc,b.pc,a.pc]; simp [BitVec.add_assoc]
  · rw [last.live,d.live,b.live,a.live,h.ready.live]
  · rw [plat,d.platform,b.keep.2.2,a.platform]

private theorem same_register {s t : State} {i : BitVec 5} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (reg : s.readReg64 (.gpr i) = t.readReg64 (.gpr i)) : PublicRegisters [i] s t :=
  ⟨pc,sp,by intro j h; rw [List.mem_singleton] at h; subst j; exact reg⟩

theorem success_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pool : loadAt s = loadAt t) (out : s.readReg64 .x21 = t.readReg64 .x21)
    (hs : CanWrite s) (ht : CanWrite t) : decodedEvents success s = decodedEvents success t := by
  obtain ⟨a,ar,b,cw,d,_⟩ := phases s hs
  obtain ⟨i,ir,j,kw,l,_⟩ := phases t ht
  have ap : (first s).pc = (first t).pc := by rw [a.pc,i.pc,pc]
  have bp : (loadedS s).pc = (loadedS t).pc := by rw [b.pc,j.pc,ap]
  have dp : (second s).pc = (second t).pc := by rw [d.pc,l.pc,bp]
  have am : (first s).sp = (first t).sp := by rw [a.stack,i.stack,sp]
  have bm : (loadedS s).sp = (loadedS t).sp := by rw [b.stack,j.stack,am]
  have dm : (second s).sp = (second t).sp := by rw [d.stack,l.stack,bm]
  have pool' : loadAt (first s) = loadAt (first t) := a.orderPtr.trans (pool.trans i.orderPtr.symm)
  have out' : (loadedS s).readReg64 .x21 = (loadedS t).readReg64 .x21 := by
    rw [b.keep.1,j.keep.1,a.output,i.output,out]
  have r := emit_public false (same_register (i := 21) pc sp out) hs.ready.live ht.ready.live hs.wr ht.wr
  have x := (fetch_public 160 (same_register (i := 26) ap am pool')
    (a.live.trans hs.ready.live) (i.live.trans ht.ready.live) ar ir).1
  have z := emit_public true (same_register (i := 21) bp bm out')
    (b.live.trans (a.live.trans hs.ready.live)) (j.live.trans (i.live.trans ht.ready.live)) cw kw
  have last := ok_public dp dm
  simp only [second,loadedS,first] at x z last
  simp only [success,decodedEvents_append,run_append,r,x,z,last]

end Crypto.P256.Sign.ARM64
