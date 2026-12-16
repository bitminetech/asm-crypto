import Proofs.KzgEvaluate.X86PowerResult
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


abbrev powerCost := FrPow.X86_64.stepBound

open Crypto.Kzg.FrPow.X86_64 (restrictAuthority widen_grant)
private theorem widen_power {base : Address} {a : Authority} {es} {own : BorrowScope}
    (path : Crypto.Kzg.FrPow.X86_64.LinkedReplay base (restrictAuthority own a) s es t) :
    Crypto.Kzg.FrPow.X86_64.LinkedReplay base a s es t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form grants _ ih => exact .step live fetched form (widen_grant grants) ih

theorem raw_power_pair {l r : Address} (eq : l = r) (a : Invocation l) (b : Invocation r)
    (h : Launch c .power s u) (g : Launch d .power t v)
    (hv : PowerInput c.req c.frame (view u) x) (gv : PowerInput d.req d.frame (view v) y)
    (ea : a.cpu = u) (eb : b.cpu = v) (same : Public c d) :
    ∃ es, FrPow.X86_64.LinkedReplay l a.authority u es (serial u) ∧
      FrPow.X86_64.LinkedReplay r b.authority v es (serial v) ∧ es.length ≤ powerCost := by
  subst r
  have pub : FrPow.X86_64.PublicCall a b := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals rw [ea,eb]
    · rw [h.stack,g.stack,same.stack]
    · exact congrArg Region.base (h.powSrc.trans ((congrArg Request.point same.req).trans g.powSrc.symm))
    · exact congrArg Region.base (h.powExp.trans ((congrArg acc same.stack).trans g.powExp.symm))
    · exact congrArg Region.base (h.powOut.trans ((congrArg temp same.stack).trans g.powOut.symm))
    · rw [h.powExponent hv,g.powExponent gv]
    · rw [h.ret,g.ret,same.base]
  have left := widen_power a.serial_trace
  have right := widen_power b.serial_trace
  rw [← FrPow.X86_64.trace_public pub] at right
  rw [ea] at left
  rw [ea,eb] at right
  exact ⟨_,left,right,FrPow.X86_64.serial_bound _⟩

theorem linked_power_pair (h : Launch c .power s u) (g : Launch d .power t v)
    (hv : PowerInput c.req c.frame (view u) x) (gv : PowerInput d.req d.frame (view v) y)
    (same : Public c d) :
    ∃ es, c.Path u es (serial u) ∧ d.Path v es (serial v) ∧
      (ChildReturn u (serial u) ∧ FieldCall c.frame (temp c.frame) (view u) (view (serial u)) (Fr.powNat x 4096)) ∧
      (ChildReturn v (serial v) ∧ FieldCall d.frame (temp d.frame) (view v) (view (serial v)) (Fr.powNat y 4096)) ∧
      es.length ≤ powerCost := by
  obtain ⟨a,ea,aa⟩ := h.powInvocation hv
  obtain ⟨b,eb,ab⟩ := g.powInvocation gv
  have base : c.powBase = d.powBase := by rw [← c.power_target,← d.power_target,same.base,same.adx]
  obtain ⟨es,p,q,n⟩ := raw_power_pair base a b h g hv gv ea eb same
  rw [aa] at p
  rw [ab] at q
  exact ⟨es,.child (.child p),.child (.child q),
    h.powResult hv a ea,g.powResult gv b eb,n⟩

end Crypto.Kzg.Evaluate.X86_64
