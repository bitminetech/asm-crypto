import Proofs.BlsMillerLoop.X86GatePath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

omit [FeatureProfile] in
theorem Carried.pointers (h : Carried s t) (a : Pointers b s) : Pointers b t :=
  ⟨h.rbx.trans a.acc,h.r13.trans a.work⟩

def copiedState (sq : Bool) (s : X86.Cpu) := moving sq s 72

structure Transferred (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (sq add : Bool) (s t : X86.Cpu) : Prop where
  active : Active start auth b k t
  kept : Carried s t
  result : CopyBack b (b.src sq) (memory s) (memory t)
  impact : Impact b k (memory s) (memory t)
  pos : t.rip = start.rip + BitVec.ofNat 64 (copyEnd sq add)

theorem Active.transferBack (h : Active start auth b k s) (a : Pointers b s) (sq add : Bool)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (copySite sq add)) :
    let t := copiedState sq s
    Path start auth s (transferTrace b sq s.rip 72) t ∧ Transferred start auth b k sq add s t := by
  have v := h.access.frame.buffers
  have rd := fun p (hit : b.scratch.Contains p) => h.access.reads p (.inr (.inr (.inl hit)))
  have wr := fun p (hit : b.output.Contains p) => h.access.writes p (.inl hit)
  obtain ⟨path,g,c,sp,live,next⟩ := transfer sq add v a h.live h.placed pos
    rd wr
  have run : Path start auth s (transferTrace b sq s.rip 72) (copiedState sq s) := path
  have f := g.impact h.fits h.access.frame
  exact ⟨run,⟨h.advance run sp live f.outside,c,g,f,next⟩⟩

theorem Active.copy_pair {other : Cpu} {auth' : Authority}
    (h : Active start auth b k s) (g : Active other auth' b k t) (same : start.rip = other.rip)
    (a : Pointers b s) (d : Pointers b t) (sq add : Bool)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (copySite sq add))
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (copySite sq add)) :
    ∃ es : List Event, es.length ≤ 361 ∧
    Path start auth s es (copiedState sq s) ∧ Path other auth' t es (copiedState sq t) ∧
    Transferred start auth b k sq add s (copiedState sq s) ∧
    Transferred other auth' b k sq add t (copiedState sq t) := by
  obtain ⟨p,x⟩ := h.transferBack a sq add pos
  obtain ⟨q,y⟩ := g.transferBack d sq add pos'
  have pc : s.rip = t.rip := by rw [pos,pos',same]
  have trace : transferTrace b sq s.rip 72 = transferTrace b sq t.rip 72 := by
    rw [pc]
  rw [← trace] at q
  refine ⟨_,?_,p,q,x,y⟩
  rw [transfer_length]

#print axioms Carried.pointers
#print axioms Active.transferBack
#print axioms Active.copy_pair

end Crypto.BlsMillerLoop.X86_64
