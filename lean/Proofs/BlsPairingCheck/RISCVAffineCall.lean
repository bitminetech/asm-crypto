import Proofs.BlsPairingCheck.RISCVCoordinates
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.RISCVCarry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsMillerLoop.RISCV64 (Returned)
open Crypto.HMACSHA256 (stackRegion)

variable {t : Crypto.RISCV64.CPU} {l : Layout} {i k : Nat} {base : Word} {st : Stack} {p : Pair}

theorem returned_g1 {c : BlsG1Affine.RISCV64.Invocation base} (h : BlsG1Affine.RISCV64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.regs 9 (by decide),h.regs 20 (by decide),h.regs 23 (by decide),
    h.regs 18 (by decide),h.regs 19 (by decide),h.regs 21 (by decide),
    h.regs 22 (by decide),h.regs 24 (by decide),h.regs 25 (by decide),
    h.regs 3 (by decide),h.regs 4 (by decide),h.regs 8 (by decide),
    h.regs 26 (by decide),h.regs 27 (by decide)⟩,
    h.returns,h.stack⟩

theorem G1Args.effect {call : BlsG1Affine.RISCV64.Invocation base}
    (h : G1Args l i k call.cpu) (fits : st.fits) (room : 1376 ≤ st.depth)
    (v : Frame l st.full) (hk : k < 4)
    (top : call.cpu.reg 2 = st.child)
    (r : BlsG1Affine.RISCV64.SerialResult call t) :
    Effect (l.g1Dest k) st.full (memory call.cpu) (memory t) ∧
    Impact l st (memory call.cpu) (memory t) := by
  have effect : Effect (l.g1Dest k) (stackRegion st.child 1376) (memory call.cpu) (memory t) := by
    intro q outside frame
    rw [← h.dest] at outside
    rw [← top,← g1_stack] at frame
    exact r.frame q frame outside
  exact ⟨effect.expand (fun _ z => z) (Stack.child_in fits room),
    effect.impact v fits room (v.g1Dest hk).inside⟩

theorem returned_g2 {c : BlsG2Affine.RISCV64.Invocation base} (h : BlsG2Affine.RISCV64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.regs 9 (by decide),h.regs 20 (by decide),h.regs 23 (by decide),
    h.regs 18 (by decide),h.regs 19 (by decide),h.regs 21 (by decide),
    h.regs 22 (by decide),h.regs 24 (by decide),h.regs 25 (by decide),
    h.regs 3 (by decide),h.regs 4 (by decide),h.regs 8 (by decide),
    h.regs 26 (by decide),h.regs 27 (by decide)⟩,
    h.returns,h.stack⟩

theorem G2Args.effect {call : BlsG2Affine.RISCV64.Invocation base}
    (h : G2Args l i k call.cpu) (fits : st.fits) (room : 1648 ≤ st.depth)
    (v : Frame l st.full) (hk : k < 4)
    (top : call.cpu.reg 2 = st.child)
    (r : BlsG2Affine.RISCV64.SerialResult call t) :
    Effect (l.g2Dest k) st.full (memory call.cpu) (memory t) ∧
    Impact l st (memory call.cpu) (memory t) := by
  have effect : Effect (l.g2Dest k) (stackRegion st.child 1648) (memory call.cpu) (memory t) := by
    intro q outside frame
    rw [← h.dest] at outside
    rw [← top,← g2_stack] at frame
    exact r.frame q frame outside
  exact ⟨effect.expand (fun _ z => z) (Stack.child_in fits room),
    effect.impact v fits room (v.g2Dest hk).inside⟩

#print axioms returned_g1
#print axioms G1Args.effect
#print axioms returned_g2
#print axioms G2Args.effect

end Crypto.BlsPairingCheck.RISCV64
