import Proofs.BlsMillerLoop.ARMGatePath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}


theorem Carried.pointers (h : Carried s t) (a : Pointers b s) : Pointers b t :=
  ⟨h.x19.trans a.acc,h.x22.trans a.work⟩

def copiedState (sq : Bool) (s : Arm64.State) := moving sq s 72

structure Transferred (base : Word) (b : Buffers) (k : Stack) (sq add : Bool) (s t : Arm64.State) : Prop where
  active : Active base b k t
  kept : Carried s t
  result : CopyBack b (b.src sq) (memory s) (memory t)
  impact : Impact b k (memory s) (memory t)
  pos : t.pc = base + BitVec.ofNat 64 (copyEnd sq add)

theorem Active.transferBack (h : Active base b k s) (a : Pointers b s) (sq add : Bool)
    (pos : s.pc = base + BitVec.ofNat 64 (copySite sq add)) :
    let t := copiedState sq s
    Path base s (transferTrace b sq s.pc s.sp 72) t ∧ Transferred base b k sq add s t := by
  have v := h.access.frame.buffers
  have rd := fun p (hit : b.scratch.Contains p) => h.access.reads p (.inr (.inr (.inl hit)))
  have wr := fun p (hit : b.output.Contains p) => h.access.writes p (.inl hit)
  obtain ⟨path,g,c,sp,live,next⟩ := transfer sq add v a h.live h.placed pos
    (BlsMiller.word_reads (m := s.mem) (v.src sq).1
      (fun p hit => rd p ((v.src sq).2 p hit)) (n := 72) (Nat.le_refl _))
    (BlsMiller.word_writes (m := s.mem) v.output wr (n := 72) (Nat.le_refl _))
  have run : Path base s (transferTrace b sq s.pc s.sp 72) (copiedState sq s) := path
  have f := g.impact h.fits h.access.frame
  exact ⟨run,⟨h.advance run sp live,c,g,f,next⟩⟩

theorem Active.copy_pair
    (h : Active base b k s) (g : Active base b k t)
    (a : Pointers b s) (d : Pointers b t) (sq add : Bool)
    (pos : s.pc = base + BitVec.ofNat 64 (copySite sq add))
    (pos' : t.pc = base + BitVec.ofNat 64 (copySite sq add)) :
    ∃ es : List InstructionObservation, es.length ≤ 362 ∧
    Path base s es (copiedState sq s) ∧ Path base t es (copiedState sq t) ∧
    Transferred base b k sq add s (copiedState sq s) ∧
    Transferred base b k sq add t (copiedState sq t) := by
  obtain ⟨p,x⟩ := h.transferBack a sq add pos
  obtain ⟨q,y⟩ := g.transferBack d sq add pos'
  have pc : s.pc = t.pc := by rw [pos,pos']
  have trace : transferTrace b sq s.pc s.sp 72 = transferTrace b sq t.pc t.sp 72 := by
    rw [pc,h.top,g.top]
  rw [← trace] at q
  refine ⟨_,?_,p,q,x,y⟩
  rw [transfer_length]
  cases sq <;> decide

#print axioms Carried.pointers
#print axioms Active.transferBack
#print axioms Active.copy_pair

end Crypto.BlsMillerLoop.ARM64
