import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Secp256k1.ModPow.X86_64 (ProductSite examineBit latch prepare cycleTrace productTrace loopTrace cycle Invocation)
open Crypto.X25519.Mul.X86_64 (publicEvents)

set_option maxHeartbeats 7000000
set_option maxRecDepth 17000

private theorem events_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [publicEvents, List.length_cons, ih]

private theorem product_events_length (ops : List Instr) (s : Cpu) :
    (Crypto.X86_64.LocalReplay.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]

private def cycleBound := 2 * (5 + Crypto.Ed25519.ScalarMul.X86_64.code.length) + examineBit.length + latch.length + Crypto.Secp256k1.ModPow.X86_64.saveSquare.length

private theorem site_bound (op : ProductSite) (s : Cpu) : (op.trace s).length = 5 + Crypto.Ed25519.ScalarMul.X86_64.code.length := by
  have four : (Crypto.Secp256k1.ModPow.X86_64.prepare op.squares).length = 4 := by cases op <;> rfl
  simp only [ProductSite.trace, Crypto.P256.ModMul.X86_64.observe, List.length_append, events_length, product_events_length, List.length_singleton, four]

private theorem cycle_bound (s : Cpu) : (cycleTrace s).length ≤ cycleBound := by
  unfold cycleTrace productTrace cycleBound
  simp only [List.length_append, site_bound, events_length]
  split
  · simp only [site_bound]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycleTrace cycle in
private theorem loop_bound (n : Nat) (s : Cpu) : (loopTrace n s).length ≤ n * cycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have front := cycle_bound s
    have tail := ih (cycle s)
    omega

def powerBound : Nat := Crypto.Secp256k1.ModPow.X86_64.enter.length + 256 * cycleBound + Crypto.Secp256k1.ModPow.X86_64.leave.length

private theorem power_bound {base : Val} (c : Crypto.Secp256k1.ModPow.X86_64.Invocation base) : c.trace.length ≤ powerBound := by
  simp only [Crypto.Secp256k1.ModPow.X86_64.Invocation.trace, powerBound, List.length_append, events_length]
  have steps := loop_bound 256 c.loopStart
  omega

def stepBound : Nat := powerBound + 21 + 3 * (5 + Crypto.Ed25519.ScalarMul.X86_64.code.length)

theorem transcript_bound (s t : Cpu) {base : Val} (c : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base)) :
    (transcript s t c.trace).length ≤ stepBound := by
  have each (i : ProductIndex) (q : Cpu) :
      (productEvents i q).length = 5 + Crypto.Ed25519.ScalarMul.X86_64.code.length := by
    have four : (arguments (product i)).length = 4 :=
      (by decide +kernel : ∀ j : ProductIndex, (arguments (product j)).length = 4) i
    simp only [productEvents, List.length_append, List.length_singleton, parent_trace_length, product_events_length, four]
  have start : (entryEvents s).length = 16 := by
    simp only [entryEvents, powerEntryEvents, List.length_append, List.length_singleton, parent_trace_length]
    rfl
  have finish : leave.length = 5 := rfl
  simp only [transcript, allProductEvents, List.length_append, parent_trace_length, start, each, finish, stepBound]
  have allowed := power_bound c
  omega

end Crypto.Secp256k1.PointAffine.X86_64
