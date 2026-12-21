import Proofs.KzgVerifyCellKzgProofBatch.ARMStartTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance

open Crypto.Kzg.BatchImages.ARM64 (startCode start_effect guardPC listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (checks)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def started (s : State) := (runDecoded (startCode .cell) s)
def guarded (s : State) := runDecoded guardOps (started s)
def front (s : State) :=
  decodedEvents (startCode .cell) s ++ decodedEvents guardOps (started s)
def screen (s : State) :=
  front s ++ decodedEvents [advance] (guarded s) ++ (compared s).2

variable {l : Layout} {v : Input} {s t : State}

private theorem args (h : Entry l v s) :
    (started s).pc = s.pc + guardPC .cell ∧ (started s).readReg64 .x24 = l.work ∧
    (started s).sp = (stack s).body ∧
    (started s).mem.canRead ((started s).readReg64 .x24) 8 = true ∧
    CountFits ((started s).readReg64 .x26) ∧
    ((started s).readReg64 .x26).toNat = v.commitments.size ∧
    (capacity (started s)).toNat = v.capacity := by
  obtain ⟨_,pos,stk,mem,_,_,work,rest⟩ :=
    start_effect .cell s h.frame.align h.frame.aligned h.frame.write h.frame.list
  have n : (started s).readReg64 .x26 = listCount s := rest.2.2.2.2
  refine ⟨pos,work.trans h.work,stk,?_,n.symm ▸ h.fits,?_,?_⟩
  · unfold started
    rw [mem,work]
    exact h.frame.scratch
  · rw [n,h.count]
  · unfold capacity started
    rw [mem,work]
    exact h.cap

attribute [local irreducible] beginChecks

theorem Entry.frontTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : front s = front t := by
  obtain ⟨a,b,c,d,e,f,i⟩ := args h
  obtain ⟨j,k,m,n,o,q,r⟩ := args g
  rw [front,front,h.startTrace g pc sp]
  have pos := a.trans ((congrArg (· + guardPC .cell) pc).trans j.symm)
  have stk : stack s = stack t := by simp only [stack,sp]
  rw [stk] at c
  rw [guard_same _ _ d n pos (c.trans m.symm) (b.trans k.symm) e o
    (BitVec.toNat_inj.mp (f.trans q.symm)) (BitVec.toNat_inj.mp (i.trans r.symm))]

private theorem advanceTrace (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    decodedEvents [advance] (guarded s) =
      [⟨s.pc + 84#64,s.pc + 88#64,(stack s).body,(stack s).body,[]⟩] := by
  obtain ⟨pos,_,sp,read,fit,n,cap⟩ := args h
  have pc := (guard_effect (started s) fit read).1
  rw [pos,n,cap,if_neg (Nat.not_lt_of_le space),BitVec.add_assoc] at pc
  have stk : (guarded s).sp = (started s).sp := by
    unfold guarded
    generalize started s = u at read ⊢
    change (Crypto.ChaCha20.ARM64.execute capacityBranch
      (Crypto.ChaCha20.ARM64.execute compareSize (Crypto.ChaCha20.ARM64.execute amount
      (Crypto.ChaCha20.ARM64.execute scale (Crypto.ChaCha20.ARM64.execute loadSize u))))).sp = _
    rw [capacity_effect,amount_effect,scaled,load_size u read]
    rfl
  change (guarded s).pc = s.pc + 84#64 at pc
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    advance,execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,
    pc,stk,sp,BitVec.add_assoc]

theorem Entry.screenTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (space : required v.commitments.size ≤ v.capacity) :
    screen s = screen t := by
  have stk : stack s = stack t := by simp only [stack,sp]
  obtain ⟨p,f⟩ := h.beginChecks_effect space
  obtain ⟨q,d⟩ := g.beginChecks_effect space
  have left : CountChecks.Valid v (stack s).body l.ptr (CountChecks.frame (beginChecks s)) :=
    f.symm ▸ h.valid
  have right : CountChecks.Valid v (stack t).body l.ptr (CountChecks.frame (beginChecks t)) :=
    d.symm ▸ g.valid
  rw [← stk] at right
  rw [← pc] at q
  have rule := CountChecks.rule v s.pc (stack s).body l.ptr
  have eq := (rule.paired (s := beginChecks s) (t := beginChecks t) left right p q).2.2.2
  rw [screen,screen,h.frontTrace g pc sp,advanceTrace h space,advanceTrace g space,
    compared,compared,eq,pc,stk]

#print axioms Entry.frontTrace
#print axioms Entry.screenTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
