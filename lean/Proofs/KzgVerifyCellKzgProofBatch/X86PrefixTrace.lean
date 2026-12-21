import Proofs.KzgVerifyCellKzgProofBatch.X86ScreenTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 850000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

open Crypto.Kzg.BatchImages.X86_64 (startCode)
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame)
open Payload (ops pointer)
open X86
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsXmd.X86_64 (addRR)

variable {l : Layout} {v : Input} {s t : Cpu}

private theorem offsets (s : Cpu) (live : s.ms = none) :
    rangeEvents ops s = record s.rip ops
      [[rd (s.regs.get .rbp + 8)],[],[rd (s.regs.get .r12 + 8)],[],
       [rd (s.regs.get .r13 + 8)],[],[rd (s.regs.get .r14 + 8)],[],[],[]] := by
  simp (config := {decide := true}) [ops,pointer,record,rangeEvents,load_word_effect,addRR,
    move_effect,live,Regs.get_set_ne,rd,BitVec.add_assoc]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,move,loadWord,
    fromReg,Ea.addr,Ea.offset,Size.bytes,Regs.get_set_ne]

private theorem samePayload (h : Entry l v s) (g : Entry l v t) (u w : Cpu)
    (left : CountChecks.frame u = expected l s) (right : CountChecks.frame w = expected l t)
    (pos : u.rip = w.rip) :
    rangeEvents ops u = rangeEvents ops w := by
  unfold CountChecks.frame expected at left right
  rw [Frame.mk.injEq] at left right
  obtain ⟨mem,sp,ptr,_,live,_,_,keys,_⟩ := left
  obtain ⟨mem',sp',ptr',_,live',_,_,keys',_⟩ := right
  have indices : u.regs.get .r12 = l.indices.area.base := congrFun ptr .indices
  have indices' : w.regs.get .r12 = l.indices.area.base := congrFun ptr' .indices
  have cells : u.regs.get .r13 = l.cells.area.base := congrFun ptr .cells
  have cells' : w.regs.get .r13 = l.cells.area.base := congrFun ptr' .cells
  have proofs : u.regs.get .r14 = l.proofs.area.base := congrFun ptr .proofs
  have proofs' : w.regs.get .r14 = l.proofs.area.base := congrFun ptr' .proofs
  rw [offsets u (live.trans h.live),offsets w (live'.trans g.live),pos,keys,keys',
    indices,indices',cells,cells',proofs,proofs']

def prefixLog (s : Cpu) := screen s ++ rangeEvents ops (compared s).1

private theorem cost (code : List Instr) (s : Cpu) :
    (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [rangeEvents,List.length_cons,ih]

attribute [local irreducible] compared

theorem Entry.prefixTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v)
    (target : canonical (s.rip + 2352#64) = true) :
    prefixLog s = prefixLog t ∧ (prefixLog s).length = 37 := by
  obtain ⟨p,f,n⟩ := h.compare space target
  obtain ⟨q,d,_⟩ := g.compare space (by rwa [← pc])
  constructor
  · rw [prefixLog,prefixLog,h.screenTrace g pc sp space target]
    have pos : (compared s).1.rip = (compared t).1.rip := by rw [p,q,pc]
    rw [samePayload h g _ _ f d pos]
  · obtain ⟨c,k,_⟩ := same
    simp only [prefixLog,screen,front,List.length_append,cost,n,Counts.reads,c,k,
      ne_eq,not_true_eq_false,if_false]
    rfl

#print axioms Entry.prefixTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
