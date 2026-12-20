import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderDomain
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)

def middle (s : State) := runDecoded domain (initial s)
def out (s : State) := runDecoded reset (middle s)

structure Entry (s : State) (r : Region) (n : Nat) : Prop where
  ptr : buffer s = (work r n).base
  num : count s = BitVec.ofNat 64 n
  constants : Constants s.mem r (s.pc + 11428#64)
  access : Access s
  readLo : s.mem.canRead (s.pc + 11428#64) 8 = true
  readHi : s.mem.canRead (s.pc + 11436#64) 8 = true
  store : ∀ j : Fin 4, s.mem.canWrite ((work r n).base + BitVec.ofNat 64 (24+8*j.val)) 8 = true

variable {s : State} {r : Region} {n cap : Nat}

theorem Entry.literal (h : Entry s r n) (ready : Ready r cap n) : Literal (initial s) := by
  obtain ⟨ptr,_,pc,_,_,mem⟩ := metadata s h.access
  rw [h.ptr] at ptr mem
  have constants := h.constants.preserved ready (count s) 3 (by decide)
  constructor
  · rw [pc,mem,BitVec.add_assoc];exact writeWords_canRead _ _ _ _ _ _ h.readLo
  · rw [pc,mem,BitVec.add_assoc];exact writeWords_canRead _ _ _ _ _ _ h.readHi
  · rw [pc,mem,BitVec.add_assoc];exact constants.low
  · rw [pc,mem,BitVec.add_assoc];have high := constants.high;rw [BitVec.add_assoc] at high;exact high
  all_goals rw [ptr,mem,Crypto.HMACSHA256.ARM64.writeWords_canWrite]
  · exact h.store 0
  · exact h.store 1
  · exact h.store 2
  · exact h.store 3

theorem Entry.result (h : Entry s r n) (ready : Ready r cap n) :
    (out s).readReg64 .x28 = (work r n).base + 56#64 ∧ (out s).readReg64 .x26 = 0#64 ∧
    (out s).readReg64 .x25 = BitVec.ofNat 64 n ∧ (out s).pc = s.pc+64#64 ∧
    (out s).sp = s.sp ∧ (out s).status = s.status ∧
    (out s).mem = init s.mem (work r n).base (BitVec.ofNat 64 n) := by
  obtain ⟨p,c,pc,sp,live,m⟩ := metadata s h.access
  obtain ⟨p',c',pc',sp',live',m'⟩ := domain_effect _ (h.literal ready)
  obtain ⟨x,i,y,pos,stack,ok,mem⟩ := reset_effect (middle s)
  unfold middle at x i y pos stack ok mem
  unfold out middle
  rw [x,i,y,pos,stack,ok,mem,m',p',c',pc',sp',live',m,p,c,pc,sp,live,h.ptr,h.num,initialized]
  simp only [BitVec.add_assoc]
  repeat' constructor

theorem decoded (s : State) : runDecoded ops s = out s := rfl

#print axioms Entry.literal
#print axioms Entry.result
#print axioms decoded
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
