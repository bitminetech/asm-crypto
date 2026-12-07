import Proofs.P256PointAdd.X86Transfer

namespace Crypto.P256.PointAdd.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldCode fieldRead)
open Crypto.X86_64.LocalReplay (Replay)
open Crypto.X86_64.FieldReplay (fetch)
open PointAddImage.X86_64 (instructions)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def branchTarget (base : Val) (i : CallIndex) : Val :=
  base + BitVec.ofInt 64 (target (operation i).kind)

inductive CallSequence (base : Val) (authority : Authority) : List CallIndex → Cpu → Cpu → Prop where
  | nil (s : Cpu) : CallSequence base authority [] s s
  | cons {i remaining s out} {events} {words : Words}
      (entry : Entered base i s (entered i s))
      (branch : fetch Crypto.P256.PointLoad.X86_64.decodeChunk instructions base
        (execute (arguments (operation i)) s) = some (jump i))
      (work : SlotGeometry s)
      (calleeStack : ChildStack i s)
      (inputs : fieldInputs (operation i).kind (entered i s))
      (returns : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true)
      (modulus : (fieldRead (entered i s) .rcx).value = prime)
      (body : Replay (fieldImage (operation i).kind) (branchTarget base i) authority (entered i s)
        (fieldCode (operation i).kind) events (performed i s))
      (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words)
      (tail : CallSequence base authority remaining (performed i s) out) :
      CallSequence base authority (i :: remaining) s out

theorem call_sequence_values {base : Val} {authority : Authority} {indices : List CallIndex} {s t : Cpu}
    (run : CallSequence base authority indices s t) :
    values t = (indices.map operation).foldl (step evalResidue) (values s) := by
  induction run with
  | nil => rfl
  | cons entry _ work stack inputs returns modulus _ effect _ ih =>
    simpa only [List.map_cons, List.foldl_cons, field_step entry work stack inputs returns modulus effect] using ih

theorem linked_schedule {base : Val} {authority : Authority} {s t : Cpu} (first second : Point Montgomery)
    (run : CallSequence base authority (List.finRange 43) s t)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (b : values s 14 = coefficient.raw.val) :
    finish (values t) = ⟨(reference first second).x.raw.val, (reference first second).y.raw.val, (reference first second).z.raw.val⟩ := by
  have operations : (List.finRange 43).map operation = schedule := by decide +kernel
  rw [call_sequence_values run, operations]
  exact scheduled_residue (values s) first second firstX firstY firstZ secondX secondY secondZ b

end Crypto.P256.PointAdd.X86_64
