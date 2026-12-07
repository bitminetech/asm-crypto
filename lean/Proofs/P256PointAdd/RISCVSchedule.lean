import Proofs.P256PointAdd.RISCVTransfer

namespace Crypto.P256.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.RISCV64 (fieldImage FieldEffect)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def branchTarget (base : Addr) (i : CallIndex) : Addr :=
  base + BitVec.ofInt 64 (target (operation i).kind)

inductive CallSequence (base : Addr) : List CallIndex → CPU → CPU → Prop where
  | nil (s : CPU) : CallSequence base [] s s
  | cons {i remaining s out} {trace body} {words : Words}
      (entry : Entered base i s (entered i s))
      (work : SlotGeometry s)
      (calleeStack : (operation i).kind = .mul → ChildStack i s)
      (modulus : (readLimbs s.mem (s.reg 27)).value = prime)
      (head : Replay image base s (arguments (operation i) ++ [jump i]) trace (entered i s))
      (leaf : Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage (operation i).kind) (branchTarget base i)
        (entered i s) body (performed i s))
      (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words)
      (observed : body = Crypto.AES128CTR.RISCV64.observations
        (Crypto.P256.PointLoad.RISCV64.fieldCode (operation i).kind) (entered i s))
      (tail : CallSequence base remaining (performed i s) out) :
      CallSequence base (i :: remaining) s out

theorem call_sequence_values {base : Addr} {indices : List CallIndex} {s t : CPU}
    (run : CallSequence base indices s t) :
    values t = (indices.map operation).foldl (step evalResidue) (values s) := by
  induction run with
  | nil => rfl
  | cons entry work stack modulus _ _ effect _ _ ih =>
    simpa only [List.map_cons, List.foldl_cons, field_step entry work stack modulus effect] using ih

theorem linked_schedule {base : Addr} {s t : CPU} (first second : Point Montgomery)
    (run : CallSequence base (List.finRange 43) s t)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (b : values s 14 = coefficient.raw.val) :
    finish (values t) = ⟨(reference first second).x.raw.val, (reference first second).y.raw.val, (reference first second).z.raw.val⟩ := by
  have operations : (List.finRange 43).map operation = schedule := by decide +kernel
  rw [call_sequence_values run, operations]
  exact scheduled_residue (values s) first second firstX firstY firstZ secondX secondY secondZ b

end Crypto.P256.PointAdd.RISCV64
