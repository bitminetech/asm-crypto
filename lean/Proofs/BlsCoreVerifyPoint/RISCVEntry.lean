import Proofs.BlsCoreVerifyPoint.RISCVLaunch
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


structure Entry (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (a : CPU) : Prop where
  inputs : Arguments l (stack a) msg dst
  data : Contents l msg dst (memory a)
  regs : EntryRegs l msg base a
  valid : BlsG1Neg.Valid (BlsG1Double.readPoint (memory a) l.point)
  literal : dst.region.base = base + BitVec.ofInt 64 riscvDstDelta
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 16 + savedOffset 16 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 16 slot) .double).permitted a.mem = true
  output : (Access.write l.valid .double).permitted a.mem = true
  header : (Access.write l.work.base .double).permitted a.mem = true
  test : (Access.read (stack a).body .double).permitted a.mem = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s

theorem Entry.capture (_p : Entry l msg dst base a) : Captured a (start a) :=
  capture_effect a

theorem Entry.effect (p : Entry l msg dst base a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.space p.capture

def cleared (a : CPU) := updated false (start a)

structure Cleared (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 CallSite.parse.start
  trail : Trail l (stack a) (memory (start a)) (memory s)
  zero : (memory s).read64 l.valid = 0

theorem Entry.clear (p : Entry l msg dst base a) : Cleared l msg base a (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  obtain ⟨next,pc,mem⟩ := active.write (base := base) false pos
  refine ⟨next,pc,?_,?_⟩
  · unfold cleared
    rw [mem]
    exact Trail.clear p.inputs.space (by change 16 ≤ 128;decide) _
  · unfold cleared
    rw [mem]
    exact BlsPairingCheck.read_stored _ _ _

theorem Entry.after_clear (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory (cleared a)) := p.effect.trans p.clear.trail.toEffect

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.clear
#print axioms Entry.after_clear

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
