import Proofs.Ed25519PublicKey.RISCV64ReboundPointResult
import Proofs.Ed25519PublicKey.RISCV64PointMulReference
import Proofs.Ed25519PublicKey.RISCV64PointInitReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase)
open Crypto.Ed25519.PublicKey (basePoint pruneScalar neutral PointWords)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.ARM64.Imported (read8_of_cell)

attribute [local irreducible] mulEntryPointers pointMulEntry mulLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
structure ReboundMulInputs (call : CPU) (seed : Vector UInt8 32) : Type where
  snapshot : SnapshotDisjoint (mulEntryPointers call) 12#5 256
  geometry : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry call) i)
  baseWord : let ready := mulEntryPointers call
    (pointAt ready (ready.reg 12#5)).point = basePoint
  scalarArg : ∀ j : Fin 32,
    call.mem.read8 (call.reg 11#5 + BitVec.ofNat 64 j.val) =
      scalarByte (pruneScalar (hashSeed seed)) j.val
  scalarEntry : ∀ j : Fin 32,
    let addr := call.reg 11#5 + BitVec.ofNat 64 j.val
    128 ≤ (addr - reservedStack call 384).toNat ∧
      128 ≤ (addr - (reservedStack call 384 + 256#64)).toNat ∧ 104 ≤ (addr - savedBase call).toNat
  baseFrame : ∀ i < 256, ∀ j : Fin 128, PointMulRoundOutside (mulLoop (pointMulEntry call) i)
    ((pointMulEntry call).reg 2#5 + 256#64 + BitVec.ofNat 64 j.val)
  scalarFrame : ∀ i < 256, ∀ j : Fin 32, PointMulRoundOutside (mulLoop (pointMulEntry call) i)
    (call.reg 11#5 + BitVec.ofNat 64 j.val)

set_option maxRecDepth 8192 in
private theorem reboundMulBase (call : CPU) {seed : Vector UInt8 32}
    (inv : ReboundMulInputs call seed) (i : Nat) (bound : i < 256) :
    let loop := mulLoop (pointMulEntry call) i
    (pointAt (mulDoubled loop) (loop.reg 2#5 + 256#64)).point = basePoint := by
  have frame := mulRound_basePoint (pointMulEntry call) i (fun j hj => inv.geometry j (by omega))
    (fun j hj k => inv.baseFrame j (by omega) k) (fun k => (inv.baseFrame i bound k).double)
  have copied := pointMulEntry_basePoint call inv.snapshot
  exact (congrArg PointWords.point frame).trans ((congrArg PointWords.point copied).trans inv.baseWord)

set_option maxRecDepth 8192 in
private theorem reboundMulScalar (call : CPU) {seed : Vector UInt8 32}
    (inv : ReboundMulInputs call seed) (i : Fin 256) (j : Fin 32) :
    let added := mulAdded (mulLoop (pointMulEntry call) i.val)
    added.mem.read8 (added.reg 9#5 + BitVec.ofNat 64 j.val) =
      scalarByte (pruneScalar (hashSeed seed)) j.val := by
  let loop := mulLoop (pointMulEntry call) i.val
  let added := mulAdded loop
  let addr := call.reg 11#5 + BitVec.ofNat 64 j.val
  have setup := pointMulEntry_initial call inv.snapshot
  have inLoop := mulLoop_keeps (pointMulEntry call) 9#5 (.inr rfl) i.val (fun n hn => inv.geometry n (by omega))
  have inRound := mulAdded_keeps loop (inv.geometry i.val i.isLt) 9#5 (.inr rfl)
  have value : added.reg 9#5 = call.reg 11#5 := (inRound.trans inLoop).trans setup.scalar
  have isolated := inv.scalarFrame i.val i.isLt j
  have rounds := mulRound_scalarByte (pointMulEntry call) i.val addr
    (fun n hn => inv.geometry n (by omega))
    (fun n hn => inv.scalarFrame n (by omega) j) isolated.double isolated.add
  have entry := inv.scalarEntry j
  have kept := pointMulEntry_outside call inv.snapshot addr entry.1 entry.2.1 entry.2.2
  exact (congrArg (fun p => added.mem.read8 (p + BitVec.ofNat 64 j.val)) value).trans
    (rounds.trans ((read8_of_cell _ kept).trans (inv.scalarArg j)))

set_option maxRecDepth 8192 in
def reboundMul_referenceInput (call : CPU) {seed : Vector UInt8 32}
    (inv : ReboundMulInputs call seed) :
    PointMulReferenceInput (pointMulEntry call) basePoint (pruneScalar (hashSeed seed)) := by
  have initial := pointMulEntry_initial call inv.snapshot
  refine ⟨initial.neutralPoint, inv.geometry, reboundMulBase call inv, ?_, ?_⟩
  · intro i fit
    exact mulRound_index (pointMulEntry call) ⟨i, fit⟩ initial.index (fun n hn => inv.geometry n (by omega))
  · intro i fit
    exact reboundMulScalar call inv ⟨i, fit⟩ ⟨(255 - i) / 8, by omega⟩

end Crypto.Ed25519.PublicKey.RISCV64
