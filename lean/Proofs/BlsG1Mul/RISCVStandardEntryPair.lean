import Proofs.BlsG1Mul.RISCVStandardEntryReadyPair

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure EntryResources (s : CPU) : Prop where
  loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem
  grants : ImageGrants s s
  stack : EntryStackRights s
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  linkAligned : (s.reg 1#5).toNat % 2 = 0
  inputs : EntryInputs s
  literal : EntryLiteral s
  output : EntryOutput (addBase s.pc) s
  child : EntryChildCode s

theorem entry_return_pair (a b : CPU) {p q : G1 Fp}
    (ra : EntryResources a) (rb : EntryResources b)
    (pa : pointValue a.mem (a.reg 10#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 10#5) = coordinates q)
    (curveA : onCurve p) (curveB : onCurve q)
    (samePC : a.pc = b.pc) (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameResult : a.reg 12#5 = b.reg 12#5) (sameScalar : a.reg 11#5 = b.reg 11#5)
    (samePoint : a.reg 10#5 = b.reg 10#5) :
    ∃ x y events, Replay (imagesAt a) a events x ∧ Replay (imagesAt a) b events y ∧
      ReturnFacts a x ∧ ReturnFacts b y ∧ x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      pointValue x.mem (a.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 11#5)).value p) ∧
      pointValue y.mem (b.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 11#5)).value q) ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 11#5)).value p)
        (G1.mulNat p (readLimbs a.mem (a.reg 11#5)).value) = true ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 11#5)).value q)
        (G1.mulNat q (readLimbs b.mem (b.reg 11#5)).value) = true ∧
      (∀ addr, ¬(entryStack a).Contains addr → ¬(pointRegion (a.reg 12#5)).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(entryStack b).Contains addr → ¬(pointRegion (b.reg 12#5)).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = traceCount := by
  have aReady := entry_ready a ra.loaded ra.grants ra.stack ra.stackAligned ra.inputs ra.literal ra.output ra.child pa
  have bReady := entry_ready b rb.loaded rb.grants rb.stack rb.stackAligned rb.inputs rb.literal rb.output rb.child pb
  exact capture_return_pair a b aReady.info bReady.info aReady.resources bReady.resources aReady.stackValid bReady.stackValid
    aReady.outputAway bReady.outputAway ra.linkAligned rb.linkAligned curveA curveB samePC sameSP sameResult sameScalar samePoint

#print axioms entry_return_pair
end Crypto.BlsG1Mul.Standard.RISCV64
