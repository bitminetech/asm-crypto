import Proofs.BlsMillerLoop.Areas
import Proofs.BlsMillerLoop.Callee

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

/-- Between the first argument move and transfer of control only the
    outgoing return slot may have changed. -/
def Dispatch (k : Stack) (m n : Arm64.Memory) :=
  ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p

variable {k : Stack} {m n : Arm64.Memory} {b : Buffers} {v : State}
  {add : Bool} {left right : List Row} {r : Row} {f : Fp12}

theorem Dispatch.stable (d : Dispatch k m n) (fits : k.fits)
    {a : Region} (apart : k.full.Disjoint a) : Unchanged m n a :=
  fun p hit => d p (fun link => apart p ⟨Stack.link_in fits p link,hit⟩)

theorem Dispatch.holds (d : Dispatch k m n) (fits : k.fits) (frame : Frame b k.full)
    (h : Holds b m v) : Holds b n v :=
  h.keep frame.buffers (d.stable fits frame.entries) (d.stable fits frame.output)

theorem Dispatch.walk (d : Dispatch k m n) (fits : k.fits) (frame : Frame b k.full)
    (h : Walk b m add left right f) : Walk b n add left right f :=
  d.holds fits frame h

theorem Dispatch.pending (d : Dispatch k m n) (fits : k.fits) (frame : Frame b k.full)
    (len : left.length + (right.length + 1) = b.count)
    (h : Pending b m add left right r f) : Pending b n add left right r f :=
  h.keep frame.buffers len (d.stable fits frame.entries) (d.stable fits frame.output)
    ((d.stable fits frame.scratch).sub frame.buffers.line_in)

theorem Dispatch.localFrame (d : Dispatch k m n) (fits : k.fits) :
    Unchanged m n k.localFrame :=
  fun p hit => d p (fun slot => Stack.link_local fits p ⟨slot,hit⟩)

#print axioms Dispatch.stable
#print axioms Dispatch.holds
#print axioms Dispatch.walk
#print axioms Dispatch.pending
#print axioms Dispatch.localFrame

end Crypto.BlsMillerLoop
