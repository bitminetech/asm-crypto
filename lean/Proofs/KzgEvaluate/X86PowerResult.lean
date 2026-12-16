import Proofs.KzgEvaluate.X86PowerCall
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.X86_64 (Invocation exponentAt serial answer originalFr)
open Crypto.Kzg.FrInverse (decodeValue decode_encodeValue)

theorem Launch.powExponent (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x) :
    exponentAt t = FrPow.ExponentWords.ofNat 4096 := by
  rw [exponentAt,h.powExp]
  exact congrArg FrPow.ExponentWords.ofNat v.exponent

theorem Launch.powResult (h : Launch c .power s t) (v : PowerInput c.req c.frame (view t) x)
    (z : Invocation c.powBase) (e : z.cpu = t) :
    ChildReturn t (serial t) ∧
    FieldCall c.frame (temp c.frame) (view t) (view (serial t)) (Fr.powNat x 4096) := by
  subst t
  have p := z.finish_result
  refine ⟨⟨p.pc,p.stack,p.live,
    p.saved 0,p.saved 1,p.saved 2,p.saved 3,p.saved 4,p.saved 5⟩,?_,?_⟩
  · have raw := p.value
    have src : originalFr z.cpu = x := by
      rw [originalFr,h.powSrc]
      exact (congrArg decodeValue v.input).trans (decode_encodeValue x)
    rw [answer,src,h.powExponent v,h.powOut] at raw
    exact raw
  · intro i hp hq
    exact p.frame i (mt (h.powScratch.inside i) hp) (by rw [h.powOut];exact hq)

end Crypto.Kzg.Evaluate.X86_64
