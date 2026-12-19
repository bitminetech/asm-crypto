import Proofs.BlsMillerLoop.RISCVTransferBack
import Proofs.BlsMillerLoop.RISCVFieldPair
import Proofs.BlsMillerLoop.RISCVEvents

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

structure Calls (start : CPU) (b : Buffers) (k : Stack) (s : Crypto.RISCV64.CPU) : Prop where
  anchor : ∃ initial : Crypto.RISCV64.CPU, k = stack initial
  aligned : Aligned b
  stackAligned : k.child.toNat % 16 = 0

theorem Calls.after (g : Calls start b k s) (_path : Path start s es t) :
    Calls start b k t :=
  ⟨g.anchor,g.aligned,g.stackAligned⟩

def Site.linkValue (site : Site) (base : Word) := base + BitVec.ofNat 64 (site.offset + 4)


theorem Site.link (site : Site) (base : Word) (s : Crypto.RISCV64.CPU) :
    (site.child base s).reg 1 = site.linkValue base :=
  call_link base site.offset site.delta _

structure Launched (start : CPU) (b : Buffers) (k : Stack) (site : Site) (s : Crypto.RISCV64.CPU) : Prop where
  args : Prepared s (execute site.args s) (BitVec.ofNat 64 site.argBytes)
  path : Path start s (site.trace s) (site.child start.pc s)
  dispatch : Dispatch k (memory s) (memory (site.child start.pc s))
  ready : FieldReady b k start (site.child start.pc s)

theorem Active.launch (h : Active start b k s) (g : Calls start b k s) (site : Site)
    (pos : s.pc = start.pc + BitVec.ofNat 64 site.beginAt)
    (prep : Prepared s (execute site.args s) (BitVec.ofNat 64 site.argBytes)) :
    Launched start b k site s := by
  obtain ⟨o,eq⟩ := g.anchor
  have sp : s.reg 2 = (stack o).body := h.top.trans (congrArg Stack.body eq)
  have fits : (stack o).fits := eq ▸ h.fits
  have top : (site.child start.pc s).reg 2 = k.child :=
    (prep.child start.pc site.offset site.delta sp).trans (congrArg Stack.child eq.symm)
  have dispatch : Dispatch k (memory s) (memory (site.child start.pc s)) := by
    rw [eq]
    exact prep.dispatch start.pc site.offset site.delta sp fits
  have path := site.replay h.placed.wrapper pos prep
  refine ⟨prep,path,dispatch,g.aligned,h.fits,top,by rw [top];exact g.stackAligned,
    ⟨h.access.frame,fun p hit => keep_read path p (h.access.reads p hit),
      fun p hit => keep_write path p (h.access.writes p hit)⟩,path.mapped h.placed,?_⟩
  rw [site.link,Site.linkValue,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,h.placed.wrapper.even,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  cases site <;> decide

#print axioms Calls.after
#print axioms Site.link
#print axioms Active.launch

end Crypto.BlsMillerLoop.RISCV64
