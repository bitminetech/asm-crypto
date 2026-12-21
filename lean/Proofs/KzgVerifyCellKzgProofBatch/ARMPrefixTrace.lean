import Proofs.KzgVerifyCellKzgProofBatch.ARMScreenTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance

open Crypto.Kzg.BatchImages.ARM64 (startCode)
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame)
open Payload (ops pointer)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

variable {l : Layout} {v : Input} {s t : State}

private theorem offsets (s : State)
    (a : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x23 + 8#64) 8 = true) :
    decodedEvents ops s = observations s.pc s.sp (s.pc + 40#64)
      [load (s.readReg64 .x20 + 8#64),[],[],load (s.readReg64 .x21 + 8#64),[],
       load (s.readReg64 .x22 + 8#64),[],load (s.readReg64 .x23 + 8#64),[]] := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [ops,pointer,move,decodedEvents,instructionObservation,
    dataAccesses,observations,load,execInstWithSvc,execLdr,execAddSubShift,execAddSubImm,
    execLogicalShift,evalLogical,evalAddSub,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,a,b,c,d,BitVec.add_assoc]

private theorem samePayload (h : Entry l v s) (g : Entry l v t) (u w : State)
    (left : CountChecks.frame u = expected l s) (right : CountChecks.frame w = expected l t)
    (pos : u.pc = w.pc) (stk : stack s = stack t) :
    decodedEvents ops u = decodedEvents ops w := by
  unfold CountChecks.frame expected at left right
  rw [Frame.mk.injEq] at left right
  obtain ⟨mem,sp,ptr,_,_,_,keys,_⟩ := left
  obtain ⟨mem',sp',ptr',_,_,_,keys',_⟩ := right
  have indices : u.readReg64 .x21 = l.indices.area.base := congrFun ptr .indices
  have indices' : w.readReg64 .x21 = l.indices.area.base := congrFun ptr' .indices
  have cells : u.readReg64 .x22 = l.cells.area.base := congrFun ptr .cells
  have cells' : w.readReg64 .x22 = l.cells.area.base := congrFun ptr' .cells
  have proofs : u.readReg64 .x23 = l.proofs.area.base := congrFun ptr .proofs
  have proofs' : w.readReg64 .x23 = l.proofs.area.base := congrFun ptr' .proofs
  rw [offsets u
    (by rw [mem,keys]; exact BatchImages.header_read h.space.valid.commitments (h.read .commitments) 8 (by decide))
    (by rw [mem,indices]; exact BatchImages.header_read h.space.valid.indices (h.read .indices) 8 (by decide))
    (by rw [mem,cells]; exact BatchImages.header_read h.space.valid.cells (h.read .cells) 8 (by decide))
    (by rw [mem,proofs]; exact BatchImages.header_read h.space.valid.proofs (h.read .proofs) 8 (by decide)),
    offsets w
    (by rw [mem',keys']; exact BatchImages.header_read g.space.valid.commitments (g.read .commitments) 8 (by decide))
    (by rw [mem',indices']; exact BatchImages.header_read g.space.valid.indices (g.read .indices) 8 (by decide))
    (by rw [mem',cells']; exact BatchImages.header_read g.space.valid.cells (g.read .cells) 8 (by decide))
    (by rw [mem',proofs']; exact BatchImages.header_read g.space.valid.proofs (g.read .proofs) 8 (by decide)),
    pos,sp,sp',stk,keys,keys',indices,indices',cells,cells',proofs,proofs']

def prefixLog (s : State) := screen s ++ decodedEvents ops (compared s).1

private theorem cost (code : List Instr) (s : State) :
    (decodedEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [decodedEvents,List.length_cons,ih]

attribute [local irreducible] compared

theorem Entry.prefixTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v) :
    prefixLog s = prefixLog t ∧ (prefixLog s).length = 41 := by
  obtain ⟨p,f,n⟩ := h.compare space
  obtain ⟨q,d,_⟩ := g.compare space
  constructor
  · rw [prefixLog,prefixLog,h.screenTrace g pc sp space]
    have pos : (compared s).1.pc = (compared t).1.pc := by rw [p,q,pc]
    rw [samePayload h g _ _ f d pos (by simp only [stack,sp])]
  · obtain ⟨c,k,_⟩ := same
    simp only [prefixLog,screen,front,List.length_append,cost,n,Counts.reads,c,k,
      ne_eq,not_true_eq_false,if_false]
    rfl

#print axioms Entry.prefixTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
