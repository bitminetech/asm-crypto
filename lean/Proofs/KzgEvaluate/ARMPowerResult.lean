import Proofs.KzgEvaluate.ARMPowerCall
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.ARM64 (Invocation exponentAt powerResult inputValue resultValue)
open Crypto.Kzg.FrInverse (decodeValue decode_encodeValue)

theorem Launch.powExponent (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x) :
    exponentAt t = FrPow.ExponentWords.ofNat 4096 := by
  rw [exponentAt,h.powExp]
  exact congrArg FrPow.ExponentWords.ofNat v.exponent

theorem Launch.powResult (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x)
    (z : Invocation c.powBase) (e : z.cpu = t) :
    ChildReturn t (powerResult t) ∧
    FieldCall c.frame (temp c.frame) (view t) (view (powerResult t)) (Fr.powNat x 4096) := by
  subst t
  have p := z.execute
  refine ⟨⟨p.pc,p.sp,p.running,
    p.saved 2,p.saved 3,p.saved 4,p.saved 5,p.saved 6,p.saved 7,p.saved 8,p.saved 9,p.saved 10⟩,?_,?_⟩
  · have raw := p.raw
    have src : inputValue z.cpu = encodeValue x := by
      rw [inputValue,h.powSrc];exact v.input
    rw [resultValue,h.powOut,src,decode_encodeValue,h.powExponent v] at raw
    exact raw
  · intro i hp hq
    exact p.frame i (mt (h.powScratch.inside i) hp) (by rw [h.powOut];exact hq)

end Crypto.Kzg.Evaluate.ARM64
