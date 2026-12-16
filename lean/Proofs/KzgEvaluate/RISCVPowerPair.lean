import Proofs.KzgEvaluate.RISCVPowerResult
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


abbrev powerCost := FrPow.RISCV64.serialBound

theorem raw_power_pair {l r : Address} (eq : l = r) (a : Invocation l) (b : Invocation r)
    (h : Launch c .power s u) (g : Launch d .power t v)
    (hv : PowerInput c.req c.frame (view u) x) (gv : PowerInput d.req d.frame (view v) y)
    (ea : a.cpu = u) (eb : b.cpu = v) (same : Public c d) :
    ∃ es, FrPow.RISCV64.LinkedReplay l u es (serial u) ∧
      FrPow.RISCV64.LinkedReplay r v es (serial v) ∧ es.length ≤ powerCost := by
  subst r
  have pub : FrPow.RISCV64.PublicCall a b := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals rw [ea,eb]
    · rw [h.stack,g.stack,same.stack]
    · exact congrArg Region.base (h.powSrc.trans ((congrArg Request.point same.req).trans g.powSrc.symm))
    · exact congrArg Region.base (h.powExp.trans ((congrArg acc same.stack).trans g.powExp.symm))
    · exact congrArg Region.base (h.powOut.trans ((congrArg temp same.stack).trans g.powOut.symm))
    · rw [h.ret,g.ret,same.base]
    · rw [h.powExponent hv,g.powExponent gv]
  have left := a.serial_result.1
  have right := b.serial_result.1
  rw [← FrPow.RISCV64.serial_events_public pub] at right
  rw [ea] at left
  rw [ea,eb] at right
  exact ⟨_,left,right,FrPow.RISCV64.serial_events_bound _⟩

theorem linked_power_pair (h : Launch c .power s u) (g : Launch d .power t v)
    (hv : PowerInput c.req c.frame (view u) x) (gv : PowerInput d.req d.frame (view v) y)
    (same : Public c d) :
    ∃ es, c.Path u es (serial u) ∧ d.Path v es (serial v) ∧
      (ChildReturn u (serial u) ∧ FieldCall c.frame (temp c.frame) (view u) (view (serial u)) (Fr.powNat x 4096)) ∧
      (ChildReturn v (serial v) ∧ FieldCall d.frame (temp d.frame) (view v) (view (serial v)) (Fr.powNat y 4096)) ∧
      es.length ≤ powerCost := by
  obtain ⟨a,ea⟩ := h.powInvocation hv
  obtain ⟨b,eb⟩ := g.powInvocation gv
  have base : c.powBase = d.powBase := by rw [← c.power_target,← d.power_target,same.base]
  obtain ⟨es,p,q,n⟩ := raw_power_pair base a b h g hv gv ea eb same
  exact ⟨es,embed_batch (BatchInverse.RISCV64.embed_power p),embed_batch (BatchInverse.RISCV64.embed_power q),
    h.powResult hv a ea,g.powResult gv b eb,n⟩

end Crypto.Kzg.Evaluate.RISCV64
