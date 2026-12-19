import Proofs.BlsMillerLoop.RISCVGatePath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}


theorem Carried.pointers (h : Carried s t) (a : Pointers b s) : Pointers b t :=
  ⟨h.s9.trans a.acc,h.s20.trans a.work⟩

def copiedState (sq : Bool) (s : Crypto.RISCV64.CPU) := loop copyCycle 72 (execute (setCopy sq) s)

structure Transferred (start : CPU) (b : Buffers) (k : Stack) (sq : Bool) (s t : Crypto.RISCV64.CPU) : Prop where
  active : Active start b k t
  kept : Carried s t
  result : CopyBack b (b.src sq) (memory s) (memory t)
  impact : Impact b k (memory s) (memory t)
  pos : t.pc = start.pc + BitVec.ofNat 64 (copyEnd sq)

theorem Active.transferBack (h : Active start b k s) (a : Pointers b s) (sq : Bool)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (copySite sq)) :
    let t := copiedState sq s
    Path start s (transferTrace s sq) t ∧ Transferred start b k sq s t := by
  have v := h.access.frame.buffers
  have rd := fun p (hit : b.scratch.Contains p) => h.access.reads p (.inr (.inr (.inl hit)))
  have wr := fun p (hit : b.output.Contains p) => h.access.writes p (.inl hit)
  have al : (b.src sq).toNat % 8 = 0 := by
    cases sq
    · exact h.aligned.temp
    · exact h.aligned.work
  obtain ⟨path,g,c,sp,next⟩ := transfer sq v a h.placed.wrapper pos
    (BlsMiller.RISCV64.read_window (m := s.mem) (v.src sq).1 al
      (fun p hit => rd p ((v.src sq).2 p hit)))
    (BlsMiller.RISCV64.write_window (m := s.mem) v.output h.aligned.acc wr)
  have run : Path start s (transferTrace s sq) (copiedState sq s) := .wrapper path
  have f := g.impact h.fits h.access.frame
  exact ⟨run,⟨h.advance run sp,c,g,f,next⟩⟩

theorem Active.copy_pair {other : CPU}
    (h : Active start b k s) (g : Active other b k t) (same : start.pc = other.pc)
    (a : Pointers b s) (d : Pointers b t) (sq : Bool)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (copySite sq))
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (copySite sq)) :
    ∃ es : Trace, es.length ≤ 435 ∧
    Path start s es (copiedState sq s) ∧ Path other t es (copiedState sq t) ∧
    Transferred start b k sq s (copiedState sq s) ∧
    Transferred other b k sq t (copiedState sq t) := by
  obtain ⟨p,x⟩ := h.transferBack a sq pos
  obtain ⟨q,y⟩ := g.transferBack d sq pos'
  have pc : s.pc = t.pc := by rw [pos,pos',same]
  have trace : transferTrace s sq = transferTrace t sq := by
    exact transfer_public pc a d sq
  rw [← trace] at q
  refine ⟨_,?_,p,q,x,y⟩
  rw [transfer_length]

#print axioms Carried.pointers
#print axioms Active.transferBack
#print axioms Active.copy_pair

end Crypto.BlsMillerLoop.RISCV64
