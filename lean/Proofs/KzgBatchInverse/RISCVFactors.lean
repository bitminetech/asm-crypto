import Proofs.KzgBatchInverse.RISCVLaunch
import Proofs.KzgBatchInverse.Plan

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

structure Pointers (c : Context) (i : Nat) (k : ProductSite) (s : CPU) : Prop where
  input : s.reg 21#5 = (slot c.req.source i).base
  output : k ≠ .forward → s.reg 22#5 = (slot c.req.dest i).base

structure Multiplied (c : Context) (i : Nat) (k : ProductSite) (x y : Fr) (s u : CPU) : Prop where
  regs : Cursor c i (site k.site + 4) u
  slots : Pointers c i k u
  effect : FieldCall c.frame (k.dest c.frame) (view s) (view u) (x*y)

namespace Multiply
open Crypto.Kzg.FrMul.RISCV64

structure Factors (c : Context) (i : Nat) (k : ProductSite) (x y : Fr) (s t : CPU) : Prop where
  enter : Launch c k.site i s t
  slots : Pointers c i k s
  values : k.Inputs c.req c.frame i (view s) x y

variable {c : Context} {s t : CPU} {i : Nat} {es : List (List Access)} {x y : Fr} {k : ProductSite}

namespace Factors

theorem left (p : Factors c i k x y s t) : leftRegion t = k.left c.req c.frame i := by
  change Region.mk (t.reg 10#5) 32 = _
  rw [p.enter.entry.first,p.enter.cursor.stack]
  cases k with
  | forward | suffix => rfl
  | output =>
    change Region.mk (s.reg 22#5) 32 = _
    rw [p.slots.output (by decide)]
    rfl

theorem right (p : Factors c i k x y s t) : rightRegion t = k.right c.req c.frame i := by
  change Region.mk (t.reg 11#5) 32 = _
  rw [p.enter.entry.second,p.enter.cursor.stack,p.slots.input]
  cases k <;> rfl

theorem dest (p : Factors c i k x y s t) : resultRegion t = k.dest c.frame := by
  change Region.mk (t.reg 12#5) 32 = _
  rw [p.enter.entry.third,p.enter.cursor.stack]
  cases k <;> rfl

theorem args (p : Factors c i k x y s t) : ArgsAt c.req c.frame t := by
  unfold ArgsAt
  rw [p.left,p.right,p.dest]
  exact k.blocks p.enter.cursor.layout p.values.bound

theorem first (p : Factors c i k x y s t) :
    residue (view t) (leftRegion t).base = encodeValue x :=
  (p.args.x.transfer p.enter.local_store).trans (by rw [p.left];exact p.values.first)

theorem second (p : Factors c i k x y s t) :
    residue (view t) (rightRegion t).base = encodeValue y :=
  (p.args.y.transfer p.enter.local_store).trans (by rw [p.right];exact p.values.second)

theorem support (p : Factors c i k x y s t) : Support c.req c.frame c.mul t :=
  p.enter.multiply k.mul

def invocation (p : Factors c i k x y s t) := call p.support p.args y p.second

theorem finish (p : Factors c i k x y s t) (path : c.Path t es (Crypto.Poly1305.RISCV64.execute program t)) :
    Multiplied c i k x y s (Crypto.Poly1305.RISCV64.execute program t) := by
  have effect := writes p.support p.args x y p.first p.second
  have active := p.enter.active.field path effect p.args.inside p.args.saved
  have done := returned p.invocation
  refine ⟨p.enter.resume done active,
    ⟨done.input.trans (p.enter.entry.input.trans p.slots.input),
      fun h => done.output.trans (p.enter.entry.output.trans (p.slots.output h))⟩,?_⟩
  rw [← p.dest]
  exact p.enter.field effect

end Factors
end Multiply
end Crypto.Kzg.BatchInverse.RISCV64
