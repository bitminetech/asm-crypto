import Proofs.KzgEvaluate.ARMPowerResult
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


abbrev powerCost := FrPow.ARM64.stepBound

theorem embed_power {es} (run : LinkedExecution (FrPow.ARM64.imageAt c.powBase) s es t) :
    c.Path s es t := by
  induction run with
  | nil s h => exact .nil s h
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Part (imageAt c.base) before after op (.batch (.callee (.child image))) obs
      form live declared fetched ih

theorem raw_power_pair {l r : Address} (eq : l = r) (a : Invocation l) (b : Invocation r)
    (h : Launch c .power s u) (g : Launch d .power t v)
    (hv : PowerInput c.req c.frame (view u) x) (gv : PowerInput d.req d.frame (view v) y)
    (ea : a.cpu = u) (eb : b.cpu = v) (same : Public c d) :
    ∃ es, LinkedExecution (FrPow.ARM64.imageAt l) u es (powerResult u) ∧
      LinkedExecution (FrPow.ARM64.imageAt r) v es (powerResult v) ∧ es.length ≤ powerCost := by
  subst r
  have pub : FrPow.ARM64.PublicCall a.cpu b.cpu := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals rw [ea,eb]
    · rw [h.stack,g.stack,same.stack]
    · exact congrArg Region.base (h.powSrc.trans ((congrArg Request.point same.req).trans g.powSrc.symm))
    · exact congrArg Region.base (h.powExp.trans ((congrArg acc same.stack).trans g.powExp.symm))
    · exact congrArg Region.base (h.powOut.trans ((congrArg temp same.stack).trans g.powOut.symm))
    · rw [h.ret,g.ret,same.base]
    · rw [h.powExponent hv,g.powExponent gv]
  obtain ⟨es,count,left,right⟩ := FrPow.ARM64.paired a b pub
  rw [ea] at left
  rw [eb] at right
  exact ⟨es,left,right,count.le.trans (FrPow.ARM64.count_bound _)⟩

theorem linked_power_pair (h : Launch c .power s u) (g : Launch d .power t v)
    (hv : PowerInput c.req c.frame (view u) x) (gv : PowerInput d.req d.frame (view v) y)
    (same : Public c d) :
    ∃ es, c.Path u es (powerResult u) ∧ d.Path v es (powerResult v) ∧
      (ChildReturn u (powerResult u) ∧ FieldCall c.frame (temp c.frame) (view u) (view (powerResult u)) (Fr.powNat x 4096)) ∧
      (ChildReturn v (powerResult v) ∧ FieldCall d.frame (temp d.frame) (view v) (view (powerResult v)) (Fr.powNat y 4096)) ∧
      es.length ≤ powerCost := by
  obtain ⟨a,ea⟩ := h.powInvocation hv
  obtain ⟨b,eb⟩ := g.powInvocation gv
  have base : c.powBase = d.powBase := by rw [← c.power_target,← d.power_target,same.base]
  obtain ⟨es,p,q,n⟩ := raw_power_pair base a b h g hv gv ea eb same
  exact ⟨es,embed_power p,embed_power q,
    h.powResult hv a ea,g.powResult gv b eb,n⟩

end Crypto.Kzg.Evaluate.ARM64
