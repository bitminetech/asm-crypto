import Proofs.Secp256k1PointMul.RISCVBoundaryTrace

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

structure PublicInput (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  basePoint : s.reg 10#5 = t.reg 10#5
  scalar : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5
  returnAddress : s.reg 1#5 = t.reg 1#5

theorem entry_public {base : Addr} {s t : CPU} (a : Invocation base s) (b : Invocation base t)
    (same : PublicInput s t) : entryEvents s = entryEvents t ∧ RegisterFrame (entered s) (entered t) := by
  have original := save_public (a.pc.trans b.pc.symm) same.stack
  obtain ⟨_, apc, _, _⟩ := save_entry a
  obtain ⟨_, bpc, _, _⟩ := save_entry b
  have setup : _ := pointer_public (apc.trans bpc.symm)
  obtain ⟨preA, pcA, ptrA, _⟩ := point_pointers a
  obtain ⟨preB, pcB, ptrB, _⟩ := point_pointers b
  have stack (u v : CPU) {x y} (left : EntryFrame base s u x) (right : EntryFrame base t v y) :
      u.reg 2#5 = v.reg 2#5 :=
    left.stack.trans ((congrArg (· - 400#64) same.stack).trans right.stack.symm)
  have copy := copy_public copyInputLayout 12 40 (boundary_checked 0).2.2.1 (pcA.trans pcB.symm)
    (by unfold source; rw [show (pointedCPU s).reg copyInputLayout.fromReg =
      (pointedCPU t).reg copyInputLayout.fromReg from ptrA.point.trans (same.basePoint.trans ptrB.point.symm)])
    (by unfold destination; rw [show (pointedCPU s).reg copyInputLayout.toReg =
      (pointedCPU t).reg copyInputLayout.toReg from stack _ _ preA preB])
  obtain ⟨copyA, nextA, _, _⟩ := copy_initial a
  obtain ⟨copyB, nextB, _, _⟩ := copy_initial b
  have zeroLeft := zero_public 0 112 (boundary_checked 0).2.2.2.1 (nextA.trans nextB.symm)
    (stack _ _ copyA copyB)
  obtain ⟨leftA, leftPCA, poolA, _, _, _⟩ := zero_initial_x a
  obtain ⟨leftB, leftPCB, poolB, _, _, _⟩ := zero_initial_x b
  have one := copy_public copyOneLayout 4 120 (boundary_checked 0).2.2.2.2.1 (leftPCA.trans leftPCB.symm)
    (by unfold source; rw [show (zeroX s).reg copyOneLayout.fromReg =
      (zeroX t).reg copyOneLayout.fromReg from poolA.pool.trans poolB.pool.symm])
    (by unfold destination; rw [show (zeroX s).reg copyOneLayout.toReg =
      (zeroX t).reg copyOneLayout.toReg from stack _ _ leftA leftB])
  obtain ⟨oneA, onePCA, _, _⟩ := copy_initial_y a
  obtain ⟨oneB, onePCB, _, _⟩ := copy_initial_y b
  have zeroRight := zero_public 64 144 (boundary_checked 0).2.2.2.2.2.1 (onePCA.trans onePCB.symm)
    (stack _ _ oneA oneB)
  obtain ⟨_, za, _, _, _, _⟩ := zero_initial_z a
  obtain ⟨_, zb, _, _, _, _⟩ := zero_initial_z b
  have seed := seed_public (za.trans zb.symm)
  obtain ⟨frameA, _, _, refsA, _⟩ := entered_boundary a
  obtain ⟨frameB, _, _, refsB, _⟩ := entered_boundary b
  refine ⟨?_, ⟨(stack _ _ frameA frameB).symm,
    refsB.scalar.trans (same.scalar.symm.trans refsA.scalar.symm),
    refsB.output.trans (same.output.symm.trans refsA.output.symm), refsB.pool.trans refsA.pool.symm⟩⟩
  unfold entryEvents zeroZEvents oneYEvents zeroXEvents copiedEvents pointedEvents
  change observations enterPointers (savedCPU s) = observations enterPointers (savedCPU t) at setup
  change observations copyInput (pointedCPU s) = observations copyInput (pointedCPU t) at copy
  change observations copyOne (zeroX s) = observations copyOne (zeroX t) at one
  rw [original, setup, copy, zeroLeft, one, zeroRight, seed]

theorem execute_pair_bounded {base : Addr} {s t : CPU} (a : Invocation base s) (b : Invocation base t)
    (p q : Point) (raw : PointAdd.RISCV64.pointAt s (input s).base = residues p)
    (other : PointAdd.RISCV64.pointAt t (input t).base = residues q) (same : PublicInput s t) :
    ∃ outA outB events, Replay (imagesAt base) s events outA ∧ Replay (imagesAt base) t events outB ∧
      Result s outA (reference (readLimbs s.mem (exponent s).base).value p) ∧
      Result t outB (reference (readLimbs t.mem (exponent t).base).value q) ∧
      events.length ≤ instructionBound := by
  obtain ⟨l, lt, left, lr, ll, lf, lpc, lfpc, lsp⟩ := execute_native a p raw
  obtain ⟨r, rt, right, rr, rl, rf, rpc, rfpc, rsp⟩ := execute_native b q other
  obtain ⟨start, inputs⟩ := entry_public a b same
  obtain ⟨rounds, outputs⟩ := ll.public rl inputs
  have copied := copy_public copyOutputLayout 12 242 (boundary_checked 0).2.2.2.2.2.2.2.1
    (lpc.trans rpc.symm)
    (by unfold source; rw [show l.reg copyOutputLayout.fromReg = r.reg copyOutputLayout.fromReg from outputs.stack.symm])
    (by unfold destination; rw [show l.reg copyOutputLayout.toReg = r.reg copyOutputLayout.toReg from outputs.output.symm])
  have ret := restore_public (lfpc.trans rfpc.symm)
    (lsp.trans ((congrArg (· - 400#64) same.stack).trans rsp.symm))
  have ends : finishEvents l = finishEvents r := by
    change observations copyOutput l = observations copyOutput r at copied
    rw [finishEvents, finishEvents, copied, ret]
  have trace : (entryEvents s ++ lt) ++ finishEvents l = (entryEvents t ++ rt) ++ finishEvents r := by
    rw [start, rounds, ends]
  exact ⟨returned l, returned r, _, left, trace.symm ▸ right, lr, rr, native_bound ll⟩

theorem execute_pair {base : Addr} {s t : CPU} (a : Invocation base s) (b : Invocation base t)
    (p q : Point) (raw : PointAdd.RISCV64.pointAt s (input s).base = residues p)
    (other : PointAdd.RISCV64.pointAt t (input t).base = residues q) (same : PublicInput s t) :
    ∃ outA outB events, Replay (imagesAt base) s events outA ∧ Replay (imagesAt base) t events outB ∧
      Result s outA (reference (readLimbs s.mem (exponent s).base).value p) ∧
      Result t outB (reference (readLimbs t.mem (exponent t).base).value q) := by
  obtain ⟨l,r,ev,p₀,q₀,rl,rr,_⟩ := execute_pair_bounded a b p q raw other same
  exact ⟨l,r,ev,p₀,q₀,rl,rr⟩

end Crypto.Secp256k1.PointMul.RISCV64
