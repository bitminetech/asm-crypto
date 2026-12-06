import Proofs.Ed25519PublicKey.RISCV64PublicKeyReference
import Proofs.Ed25519PublicKey.RISCV64PointMulIndex

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute reservedStack savedBase)
open Crypto.Ed25519.PublicKey (basePoint reference)
open Crypto.ARM64.Imported (read8_of_cell)

def mulStart (s : CPU) := pointMulEntry (publicKeyMultiplyEntry s)
def mulRound (s : CPU) (i : Nat) := mulLoop (mulStart s) i
def basePointAddr (s : CPU) (j : Fin 128) := (mulStart s).reg 2#5 + 256#64 + BitVec.ofNat 64 j.val
def scalarByteAddr (s : CPU) (j : Fin 32) := (publicKeyMultiplyEntry s).reg 11#5 + BitVec.ofNat 64 j.val

attribute [local irreducible] execute mulLoop mulDoubled mulAdded pointMulEntry expandReturned mulEntryPointers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure MulOperandPlacement (s : CPU) where
  snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256
  geometry : ∀ i < 256, PointMulIterationGeometry (mulRound s i)
  baseWord : let ready := mulEntryPointers (publicKeyMultiplyEntry s)
    (pointAt ready (ready.reg 12#5)).point = basePoint
  scalarArg : ∀ j : Fin 32,
    (publicKeyMultiplyEntry s).mem.read8 (scalarByteAddr s j) =
      (publicKeyExpanded s).mem.read8 ((publicKeyExpandEntry s).reg 10#5 + BitVec.ofNat 64 j.val)
  scalarEntry : ∀ j : Fin 32,
    let call := publicKeyMultiplyEntry s
    let addr := scalarByteAddr s j
    128 ≤ (addr - reservedStack call 384).toNat ∧
      128 ≤ (addr - (reservedStack call 384 + 256#64)).toNat ∧ 104 ≤ (addr - savedBase call).toNat
  baseFrame : ∀ i < 256, ∀ j : Fin 128, PointMulRoundOutside (mulRound s i) (basePointAddr s j)
  scalarFrame : ∀ i < 256, ∀ j : Fin 32, PointMulRoundOutside (mulRound s i) (scalarByteAddr s j)

set_option maxRecDepth 8192 in
theorem publicKey_mulBase (s : CPU) (inv : MulOperandPlacement s) (i : Nat) (bound : i < 256) :
    (pointAt (mulDoubled (mulRound s i)) ((mulRound s i).reg 2#5 + 256#64)).point = basePoint := by
  have frame := mulRound_basePoint (mulStart s) i (fun j hj => inv.geometry j (by omega))
    (fun j hj k => inv.baseFrame j (by omega) k) (fun k => (inv.baseFrame i bound k).double)
  have copied := pointMulEntry_basePoint (publicKeyMultiplyEntry s) inv.snapshot
  exact (congrArg Crypto.Ed25519.PublicKey.PointWords.point frame).trans
    ((congrArg Crypto.Ed25519.PublicKey.PointWords.point copied).trans inv.baseWord)

set_option maxRecDepth 8192 in
theorem publicKey_mulScalar (s : CPU) (inv : MulOperandPlacement s) (i : Fin 256) (j : Fin 32) :
    (mulAdded (mulRound s i.val)).mem.read8 ((mulAdded (mulRound s i.val)).reg 9#5 + BitVec.ofNat 64 j.val) =
      (publicKeyExpanded s).mem.read8 ((publicKeyExpandEntry s).reg 10#5 + BitVec.ofNat 64 j.val) := by
  have fit := i.isLt
  have setup := pointMulEntry_initial (publicKeyMultiplyEntry s) inv.snapshot
  have inLoop := mulLoop_keeps (mulStart s) 9#5 (.inr rfl) i.val (fun n hn => inv.geometry n (by omega))
  have inRound := mulAdded_keeps (mulRound s i.val) (inv.geometry i.val fit) 9#5 (.inr rfl)
  have addr := (inRound.trans inLoop).trans setup.scalar
  rw [addr]
  change (mulAdded (mulRound s i.val)).mem.read8 (scalarByteAddr s j) = _
  have isolated := inv.scalarFrame i.val fit j
  have rounds := mulRound_scalarByte (mulStart s) i.val (scalarByteAddr s j)
    (fun n hn => inv.geometry n (by omega))
    (fun n hn => inv.scalarFrame n (by omega) j) isolated.double isolated.add
  have entry := inv.scalarEntry j
  have kept := pointMulEntry_outside (publicKeyMultiplyEntry s) inv.snapshot (scalarByteAddr s j) entry.1 entry.2.1 entry.2.2
  exact rounds.trans ((read8_of_cell _ kept).trans (inv.scalarArg j))

set_option maxRecDepth 8192 in
theorem publicKey_mulIndex (s : CPU) (inv : MulOperandPlacement s) (i : Fin 256) :
    (mulAdded (mulRound s i.val)).reg 18#5 = BitVec.ofNat 64 (255 - i.val) := by
  have fit := i.isLt
  exact mulRound_index (mulStart s) i (pointMulEntry_initial (publicKeyMultiplyEntry s) inv.snapshot).index
    (fun n hn => inv.geometry n (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure PublicKeyReadPlacement (s : CPU) (seed : Vector UInt8 32) where
  expand : ExpandInvocation (publicKeyExpandEntry s) seed
  operands : MulOperandPlacement s
  multiplyOutput : PointOutputDisjoint (mulComputed (publicKeyMultiplyEntry s))
  encode : EncodeReferencePlacement (publicKeyEncodeEntry s)
  pointRead : encodingPoint (publicKeyEncodeEntry s) =
    pointAt (publicKeyMultiplied s) ((publicKeyMultiplyEntry s).reg 10#5)
  destination : (publicKeyEncodeEntry s).reg 10#5 = s.reg 11#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem publicKeyReturned_referenceFromOperands (s : CPU) (seed : Vector UInt8 32)
    (inv : PublicKeyReadPlacement s seed) :
    fieldAt (publicKeyReturned s) (s.reg 11#5) = reference seed := by
  apply publicKeyReturned_reference s seed
  exact ⟨inv.expand, inv.operands.snapshot, inv.operands.geometry, publicKey_mulBase s inv.operands,
    fun i hi => publicKey_mulIndex s inv.operands ⟨i, hi⟩, publicKey_mulScalar s inv.operands,
    inv.multiplyOutput, inv.encode, inv.pointRead, inv.destination⟩

end Crypto.Ed25519.PublicKey.RISCV64
