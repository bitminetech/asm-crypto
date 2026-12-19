import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record Acc Unchanged AtEntry)
open Crypto.BlsMillerLoop.RISCV64 (Returned)
open Crypto.HMACSHA256 (stackRegion)

variable {s t : Crypto.RISCV64.CPU} {l : Layout} {base : Word} {st : Stack} {ys : List BlsMillerLoop.Pair}
  {answer : Bool} {xs : List Pair} {f : EthLib.Cryptography.Bls.Fp12}

theorem returned_miller (h : BlsMillerLoop.RISCV64.Outcome s t ys) : Returned s t :=
  ⟨⟨h.saved 2,h.saved 5,h.saved 8,
    h.saved 3,h.saved 4,h.saved 6,h.saved 7,h.saved 9,h.saved 10,
    h.platform.1,h.platform.2,h.saved 1,h.saved 11,h.saved 12⟩,
    h.link,h.stack⟩

theorem MillerArgs.same (h : MillerArgs l ys.length s) (g : MillerArgs l ys.length t)
    (small : ys.length ≤ 4) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2)
    (link : s.reg 1 = t.reg 1) : BlsMillerLoop.RISCV64.SamePublic s t :=
  ⟨pc,sp,link,(h.buffers small).trans (g.buffers small).symm⟩

theorem MillerArgs.entry (h : MillerArgs l ys.length s) (scan : Scan l answer xs (memory s) f ys) :
    AtEntry (BlsMillerLoop.RISCV64.buffers s) (memory s) ys := by
  rw [h.buffers scan.balance.size]
  exact scan.miller

theorem MillerArgs.result (h : MillerArgs l ys.length s)
    (frame : Frame l st.full) (fits : st.fits) (room : 2896 ≤ st.depth)
    (top : s.reg 2 = st.child) (pos : 0 < ys.length) (small : ys.length ≤ 4)
    (r : BlsMillerLoop.RISCV64.Outcome s t ys) :
    Returned s t ∧ Impact l st (memory s) (memory t) ∧
    Acc (memory t) l.temp (BlsMillerLoop.reference ys) ∧
    Unchanged (memory s) (memory t) (record l.work) := by
  have loc : (BlsMillerLoop.RISCV64.stack s).full = stackRegion st.child 2896 := by
    rw [miller_stack,top]
  have out := r.acc
  have kept := r.frame
  rw [h.buffers small] at out kept
  refine ⟨returned_miller r,Impact.loop frame fits room loc pos small kept,out,?_⟩
  refine frame.loop_acc ?_ pos small kept
  rw [loc]
  exact Stack.child_in fits room

#print axioms returned_miller
#print axioms MillerArgs.same
#print axioms MillerArgs.entry
#print axioms MillerArgs.result

end Crypto.BlsPairingCheck.RISCV64
