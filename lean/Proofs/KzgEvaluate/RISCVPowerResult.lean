import Proofs.KzgEvaluate.RISCVPowerCall
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.RISCV64 (Invocation exponentAt serial answer originalFr)
open Crypto.Kzg.FrInverse (decodeValue decode_encodeValue)

theorem Launch.powExponent (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x) :
    exponentAt t = FrPow.ExponentWords.ofNat 4096 := by
  rw [exponentAt,h.powExp]
  exact congrArg FrPow.ExponentWords.ofNat v.exponent

theorem Launch.ofPowResult (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x)
    (z : Invocation c.powBase) (e : z.cpu = t)
    (p : FrPow.RISCV64.SerialResult z u) :
    ChildReturn t u ∧
    FieldCall c.frame (temp c.frame) (view t) (view u) (Fr.powNat x 4096) := by
  subst t
  refine ⟨⟨p.pc,p.stack,
    p.saved 2,p.saved 3,p.saved 4,p.saved 5,p.saved 6,p.saved 7,p.saved 8,p.saved 9,p.saved 10⟩,?_,?_⟩
  · have raw := p.result
    have src : originalFr z.cpu = x := by
      rw [originalFr,h.powSrc]
      exact (congrArg decodeValue v.input).trans (decode_encodeValue x)
    rw [answer,src,h.powExponent v,h.powOut] at raw
    exact raw
  · intro i hp hq
    exact p.frame i (mt (h.powScratch.inside i) hp) (by rw [h.powOut];exact hq)

theorem Launch.powResult (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x)
    (z : Invocation c.powBase) (e : z.cpu = t) :
    ChildReturn t (serial t) ∧
    FieldCall c.frame (temp c.frame) (view t) (view (serial t)) (Fr.powNat x 4096) := by
  subst t
  exact h.ofPowResult v z rfl z.serial_result.2

end Crypto.Kzg.Evaluate.RISCV64
