import Proofs.Secp256k1Sign.Publication
import Proofs.Secp256k1Sign.ARMSerialize

namespace Crypto.Secp256k1.Sign.ARM64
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
def success := (((emit false ++ fetchWords 160) ++ normalize) ++ emit true) ++ okCode

theorem success_bytes (os) : span os 331 31 = success := by cases os <;> decide +kernel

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
  pc : t.pc = s.pc + 124#64
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18

def first (s : State) := runDecoded (emit false) s
def loadedS (s : State) := runDecoded (fetchWords 160) (first s)
def reduced (s : State) := runDecoded normalize (loadedS s)
def second (s : State) := runDecoded (emit true) (reduced s)

structure Phases (s : State) : Prop where
  a : Written false s (first s)
  reads : Reads (first s).mem ((first s).sp + 160#64)
  b : Kept 12 (first s) (loadedS s)
  ready : Ready (loadedS s)
  c : Kept 56 (loadedS s) (reduced s)
  writes : WriteBlock (reduced s).mem (target true (reduced s))
  d : Written true (reduced s) (second s)
  words : limbs (reduced s) = lowWords (readLimbs s.mem (slot s))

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
  have table : loadAt (loadedS s) = loadAt s := b.keep.2.1.trans a.orderPtr
  have ready : Ready (loadedS s) := by
    refine ⟨b.live.trans (a.live.trans h.ready.live),?_,?_⟩
    · rw [b.memory,table,a.memory]
      intro i
      exact writeWords_canRead _ _ _ _ _ _ (h.ready.readable i)
    · rw [b.memory,table,e.unchanged h.pool]; exact h.ready.table
  have low : limbs (reduced s) = lowWords (limbs (loadedS s)) ∧ Kept 56 (loadedS s) (reduced s) :=
    low_effect _ ready
  have c := low.2
  have writes : WriteBlock (reduced s).mem (target true (reduced s)) := by
    have ptr : target true (reduced s) = target true s := by
      simp only [target,c.keep.1,b.keep.1,a.output]
    rw [ptr,c.memory,b.memory,a.memory]
    obtain ⟨i,j,k,l⟩ := h.ws
    constructor <;> simp only [writeWords_canWrite,i,j,k,l]
  refine ⟨a,reads,b,ready,c,writes,emit_effect true _ writes,?_⟩
  rw [low.1,f.1,a.stack]
  exact congrArg lowWords (e.unchanged h.stack)

theorem success_effect (s : State) (h : CanWrite s) : Success s (runDecoded success s) := by
  obtain ⟨a,_,b,ready,c,w,d,y⟩ := phases s h
  obtain ⟨code,plat,last⟩ := ok_effect (second s)
  rw [success,run_append,run_append,run_append,run_append]
  change Success s (runDecoded okCode (second s))
  refine ⟨⟨(first s).mem,emit_output false _ h.wr,?_⟩,code,?_,?_,?_,?_⟩
  · rw [last.memory]
    have e : Emitted (reduced s).mem (second s).mem ((reduced s).readReg64 .x21 + 32#64)
        (limbs (reduced s)) := emit_output true _ w
    rw [c.memory,b.memory,c.keep.1,b.keep.1,a.output,y] at e
    exact e
  · rw [last.stack,d.stack,c.stack,b.stack,a.stack]
  · rw [last.pc,d.pc,c.pc,b.pc,a.pc]; simp [BitVec.add_assoc]
  · rw [last.live,d.live,c.live,ready.live]
  · rw [plat,d.platform,c.keep.2.2,b.keep.2.2,a.platform]

private theorem same_register {s t : State} {i : BitVec 5} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (reg : s.readReg64 (.gpr i) = t.readReg64 (.gpr i)) : PublicRegisters [i] s t :=
  ⟨pc,sp,by intro j h; rw [List.mem_singleton] at h; subst j; exact reg⟩

theorem success_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pool : loadAt s = loadAt t) (out : s.readReg64 .x21 = t.readReg64 .x21)
    (hs : CanWrite s) (ht : CanWrite t) : decodedEvents success s = decodedEvents success t := by
  obtain ⟨a,ar,b,br,c,cw,d,_⟩ := phases s hs
  obtain ⟨i,ir,j,jr,k,kw,l,_⟩ := phases t ht
  have ap : (first s).pc = (first t).pc := by rw [a.pc,i.pc,pc]
  have bp : (loadedS s).pc = (loadedS t).pc := by rw [b.pc,j.pc,ap]
  have cp : (reduced s).pc = (reduced t).pc := by rw [c.pc,k.pc,bp]
  have dp : (second s).pc = (second t).pc := by rw [d.pc,l.pc,cp]
  have am : (first s).sp = (first t).sp := by rw [a.stack,i.stack,sp]
  have bm : (loadedS s).sp = (loadedS t).sp := by rw [b.stack,j.stack,am]
  have cm : (reduced s).sp = (reduced t).sp := by rw [c.stack,k.stack,bm]
  have dm : (second s).sp = (second t).sp := by rw [d.stack,l.stack,cm]
  have pool' : loadAt (first s) = loadAt (first t) := a.orderPtr.trans (pool.trans i.orderPtr.symm)
  have pool'' : loadAt (loadedS s) = loadAt (loadedS t) := by rw [b.keep.2.1,j.keep.2.1,pool']
  have out' : (reduced s).readReg64 .x21 = (reduced t).readReg64 .x21 := by
    rw [c.keep.1,k.keep.1,b.keep.1,j.keep.1,a.output,i.output,out]
  have r := emit_public false (same_register (i := 21) pc sp out) hs.ready.live ht.ready.live hs.wr ht.wr
  have x := (fetch_public 160 (same_register (i := 26) ap am pool')
    (a.live.trans hs.ready.live) (i.live.trans ht.ready.live) ar ir).1
  have y := low_public (same_register (i := 26) bp bm pool'') br jr
  have z := emit_public true (same_register (i := 21) cp cm out')
    (c.live.trans br.live) (k.live.trans jr.live) cw kw
  have last := ok_public dp dm
  simp only [second,reduced,loadedS,first] at x y z last
  simp only [success,decodedEvents_append,run_append,r,x,y,z,last]

end Crypto.Secp256k1.Sign.ARM64
