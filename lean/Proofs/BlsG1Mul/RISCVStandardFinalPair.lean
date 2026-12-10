import Proofs.BlsG1Mul.RISCVStandardChildCounts
import Proofs.BlsG1Mul.RISCVStandardFinalChild
import Proofs.BlsG1Mul.RISCVStandardChildPublicBases

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_register)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_canonical (s : CPU) {p q : G1 Fp}
    (first : s.reg 10#5 = s.reg 2#5) (second : s.reg 11#5 = s.reg 21#5)
    (left : pointValue s.mem (s.reg 2#5) = coordinates p)
    (right : pointValue s.mem (s.reg 21#5) = coordinates q) :
    ∀ side i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.Standard.RISCV64.layout s) s.mem side i < modulus := by
  intro side i
  cases side
  · change fieldValue s.mem (s.reg 10#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
    rw [first]
    exact canonical_point_value left i
  · change fieldValue s.mem (s.reg 11#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
    rw [second]
    exact canonical_point_value right i

theorem final_group_pair (entry a b : CPU) {p q r u : G1 Fp}
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (raa : (a.reg 1#5).toNat % 2 = 0) (rab : (b.reg 1#5).toNat % 2 = 0)
    (fa : a.reg 10#5 = a.reg 2#5) (fb : b.reg 10#5 = b.reg 2#5)
    (sa : a.reg 11#5 = a.reg 21#5) (sb : b.reg 11#5 = b.reg 21#5)
    (oa : a.reg 12#5 = a.reg 9#5) (ob : b.reg 12#5 = b.reg 9#5)
    (ca : AddCode a) (cb : AddCode b) (la : LiteralResources a) (lb : LiteralResources b)
    (da : FinalOutputResources a) (db : FinalOutputResources b)
    (pca : a.pc = addBase entry.pc) (pcb : b.pc = addBase entry.pc)
    (pa : pointValue a.mem (a.reg 2#5) = coordinates p)
    (qa : pointValue a.mem (a.reg 21#5) = coordinates q)
    (pb : pointValue b.mem (b.reg 2#5) = coordinates r)
    (qb : pointValue b.mem (b.reg 21#5) = coordinates u)
    (same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic a b) :
    ∃ x y events, Crypto.RISCV64.Linked.Replay (imagesAt entry) a events x ∧
      Crypto.RISCV64.Linked.Replay (imagesAt entry) b events y ∧
      pointValue x.mem (a.reg 9#5) = coordinates (p.add q) ∧
      pointValue y.mem (b.reg 9#5) = coordinates (r.add u) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts a x ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts b y ∧
      x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      (∀ addr, ¬(Crypto.BlsG1Add.Standard.RISCV64.scopeAt a).exclusive addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(Crypto.BlsG1Add.Standard.RISCV64.scopeAt b).exclusive addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = Crypto.BlsG1Add.Standard.RISCV64.scalarAddCount := by
  let ra := final_resources a wa spa raa fa sa oa ca la da (final_canonical a fa sa pa qa)
  let rb := final_resources b wb spb rab fb sb ob cb lb db (final_canonical b fb sb pb qb)
  let ca' := Crypto.BlsG1Add.Standard.RISCV64.clipped ra
  let cb' := Crypto.BlsG1Add.Standard.RISCV64.clipped rb
  let sca := Crypto.BlsG1Add.Standard.RISCV64.scopeAt a
  let scb := Crypto.BlsG1Add.Standard.RISCV64.scopeAt b
  have seenA : ca'.cpu = view sca a := rfl
  have seenB : cb'.cpu = view scb b := rfl
  have placeA : ca'.cpu.pc = addBase entry.pc := pca
  have placeB : cb'.cpu.pc = addBase entry.pc := pcb
  obtain ⟨x,evA,pathA,traceA,resultA,frameA⟩ := add_child_transcript entry a ca' sca seenA placeA
  obtain ⟨y,evB,pathB,traceB,resultB,frameB⟩ := add_child_transcript entry b cb' scb seenB placeB
  have sameView : Crypto.BlsG1Add.Standard.RISCV64.SamePublic ca'.cpu cb'.cpu := by
    change Crypto.BlsG1Add.Standard.RISCV64.SamePublic (view sca a) (view scb b)
    exact ⟨by simpa only [view_pc] using same.pc, by simpa only [view_register] using same.sp,
      by simpa only [view_register] using same.first, by simpa only [view_register] using same.second,
      by simpa only [view_register] using same.result, by simpa only [view_register] using same.link⟩
  have equal := add_public_bases ca' cb' sameView traceA traceB
  rw [← equal] at pathB
  have valueA := add_value_restored a x (view sca x) ca' sca seenA rfl resultA
  have valueB := add_value_restored b y (view scb y) cb' scb seenB rfl resultB
  have retA := resultA.caller
  have retB := resultB.caller
  rw [seenA] at retA
  rw [seenB] at retB
  have returnedA : Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts a x :=
    ⟨by simpa only [view_pc, view_register] using retA.pc,
     by simpa only [view_register] using retA.sp,
     fun i => by simpa only [view_register] using retA.saved i⟩
  have returnedB : Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts b y :=
    ⟨by simpa only [view_pc, view_register] using retB.pc,
     by simpa only [view_register] using retB.sp,
     fun i => by simpa only [view_register] using retB.saved i⟩
  have statusA : x.reg 10#5 = 0#64 := by simpa only [view_register] using resultA.status
  have statusB : y.reg 10#5 = 0#64 := by simpa only [view_register] using resultB.status
  refine ⟨x,y,evA,pathA,pathB,?_,?_,returnedA,returnedB,statusA,statusB,frameA,frameB,Crypto.BlsG1Add.Standard.RISCV64.scalar_add_count traceA⟩
  · change pointValue x.mem (a.reg 12#5) =
      Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint a.mem (a.reg 10#5))
        (Crypto.BlsG1Double.readPoint a.mem (a.reg 11#5)) at valueA
    rw [fa, sa, oa] at valueA
    simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point pa).2,
      (Crypto.BlsG1Mul.decoded_point qa).2] using valueA
  · change pointValue y.mem (b.reg 12#5) =
      Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint b.mem (b.reg 10#5))
        (Crypto.BlsG1Double.readPoint b.mem (b.reg 11#5)) at valueB
    rw [fb, sb, ob] at valueB
    simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point pb).2,
      (Crypto.BlsG1Mul.decoded_point qb).2] using valueB

#print axioms final_group_pair
end Crypto.BlsG1Mul.Standard.RISCV64
