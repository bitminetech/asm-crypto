import Proofs.Ed25519PublicKey.X86FieldReplay
import Proofs.SHA512Block.X86SeedDirectCall

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation PointCall additionCalls doublingCalls)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (seedDecode MachineSeedAccess MachineSeedPath SeedCallPlacement SeedCallView
  seedCall seedCall_replays)
open Crypto.X86_64.FieldReplay (decodeAt)

def pointCallList : PointOperation → List PointCall
  | .addition => additionCalls
  | .doubling => doublingCalls

def callAt (op : PointOperation) (i : Fin (pointCallList op).length) := (pointCallList op).get i

def callSite (op : PointOperation) (i : Fin (pointCallList op).length) := (callOffsets op)[i.val]!

def callDelta (op : PointOperation) (i : Fin (pointCallList op).length) :=
  BitVec.ofNat 64 (fieldTarget op (callAt op i).operation) - BitVec.ofNat 64 (callSite op i + 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem pointCall_exact (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length,
      callSite op i < 2^64 ∧ decodeAt seedDecode (pointImage op) (callSite op i) = some (seedCall (callDelta op i)) := by
  cases op <;> decide +kernel

def fieldCallSiteCpu (op : PointOperation) (i : Fin (pointCallList op).length) (s : Cpu) :=
  run (pointArgs (callAt op i)) s

def fieldCalled (op : PointOperation) (i : Fin (pointCallList op).length) (s : Cpu) :=
  step (seedCall (callDelta op i)) (fieldCallSiteCpu op i s)

def fieldCallReturned (op : PointOperation) (i : Fin (pointCallList op).length) (s : Cpu) :=
  execute (fieldOperations (callAt op i).operation) (fieldCalled op i s)

structure PointCallAccess (op : PointOperation) (i : Fin (pointCallList op).length)
    (base : Val) (authority : Authority) (s : Cpu) : Prop where
  args : MachineSeedAccess seedDecode (pointImage op) base authority s (pointArgs (callAt op i))
  branch : SeedCallPlacement (pointImage op) base authority (fieldCallSiteCpu op i s) (callSite op i) (callDelta op i)
  field : FieldPlacement (callAt op i).operation (base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation))
    authority (fieldCalled op i s)

structure PointCallPath (op : PointOperation) (i : Fin (pointCallList op).length)
    (base : Val) (authority : Authority) (s : Cpu) : Prop where
  args : MachineSeedPath seedDecode (pointImage op) base authority s (fieldCallSiteCpu op i s)
  branch : SeedCallView (pointImage op) base authority (fieldCallSiteCpu op i s) (fieldCalled op i s) (callDelta op i)
  field : FieldPath (callAt op i).operation (base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation)) authority
    (fieldCalled op i s) (fieldCallReturned op i s)

set_option maxRecDepth 8192 in
theorem pointCall_replays (op : PointOperation) (i : Fin (pointCallList op).length)
    (base : Val) (authority : Authority) (s : Cpu) (place : PointCallAccess op i base authority s) :
    PointCallPath op i base authority s := by
  have args := MachineSeedPath.fragment place.args
  have checked := pointCall_exact op i
  have branch := seedCall_replays (pointImage op) base authority (fieldCallSiteCpu op i s) (callSite op i) (callDelta op i)
    checked.1 checked.2 place.branch
  have call := field_replays (callAt op i).operation (base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation))
    authority (fieldCalled op i s) place.field
  exact ⟨args, branch, call⟩

end Crypto.Ed25519.PublicKey.X86_64
