import Proofs.Secp256k1Sign.ARMLeafEffect
import Proofs.Secp256k1PointAdd.ARMFieldTrace

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.P256.PointLoad.ARM64 (FieldOp childOffset)
open PointAdd.ARM64 (fieldCode fieldRun fieldImage field_replay FieldEffect)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd (Words)

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000

def leafBase (os : SignImage.ARM64.System) (base : BitVec 64) (j : Fin 9) :=
  base + destination os (operation (scalarSite j)) - childOffset (fieldKind j)

def leafImage (os : SignImage.ARM64.System) (base : BitVec 64) (j : Fin 9) :=
  fieldImage (leafBase os base j) (fieldKind j)

def leafEvents (j : Fin 9) (s : State) := decodedEvents (fieldCode (fieldKind j)) s

variable {os base sp pool j s t}

theorem AtScalar.leaf_replay (p : AtScalar os base sp pool j s)
    (code : (leafImage os base j).CodeLoaded s.mem) {words : Words}
    (out : FieldEffect (fieldKind j) s (fieldRun (fieldKind j) s) words) :
    Replay (leafImage os base j) s (fieldCode (fieldKind j)) (leafEvents j s) (fieldRun (fieldKind j) s) := by
  have pc : s.pc = leafBase os base j + childOffset (fieldKind j) := by
    rw [p.pc,leafBase]
    bv_omega
  obtain ⟨_,path⟩ := field_replay pc code (out.live.trans p.live)
  rw [path.decoded_events] at path
  exact path

private theorem leaf_same {addr : BitVec 64} {k : FieldOp} {s t : State} {a b}
    (l : Replay (fieldImage addr k) s (fieldCode k) a (fieldRun k s))
    (r : Replay (fieldImage addr k) t (fieldCode k) b (fieldRun k t))
    (same : PublicRegisters [0,1,2,3,30] s t) : a = b := by
  cases k with
  | mul => exact Crypto.Ed25519.ScalarMul.ARM64.publicTrace l r same
  | add => exact Crypto.Ed25519.ScalarAdd.ARM64.public_trace l r same
  | sub => exact Crypto.Secp256k1.ModSub.ARM64.public_trace l r same

theorem AtScalar.leaf_public (p : AtScalar os base sp pool j s) (q : AtScalar os base sp pool j t)
    (l : Replay (leafImage os base j) s (fieldCode (fieldKind j)) (leafEvents j s) (fieldRun (fieldKind j) s))
    (r : Replay (leafImage os base j) t (fieldCode (fieldKind j)) (leafEvents j t) (fieldRun (fieldKind j) t)) :
    leafEvents j s = leafEvents j t := by
  apply leaf_same (addr := leafBase os base j) (k := fieldKind j) l r
  refine ⟨p.pc.trans q.pc.symm,p.stack.trans q.stack.symm,?_⟩
  intro reg h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  exacts [p.lhs.trans q.lhs.symm,p.rhs.trans q.rhs.symm,p.modulus.trans q.modulus.symm,
    p.output.trans q.output.symm,p.link.trans q.link.symm]

end Crypto.Secp256k1.Sign.ARM64
