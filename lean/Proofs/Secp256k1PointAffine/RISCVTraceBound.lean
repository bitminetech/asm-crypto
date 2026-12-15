import Proofs.Secp256k1PointAffine.RISCVWrapperTrace

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Secp256k1.ModPow.RISCV64 (ProductSite examineBit skip latch prepare cycleTrace productTrace loopTrace cycle Invocation)
open Crypto.X25519.Invert.RISCV64 (Op observations)

set_option maxHeartbeats 7000000
set_option maxRecDepth 17000

private theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

private theorem child_observations_length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.Poly1305.RISCV64.observations, List.length_cons, ih]

private def cycleBound := 2 * (5 + Crypto.Ed25519.ScalarMul.RISCV64.program.length) + (examineBit ++ [skip]).length + latch.length + Crypto.Secp256k1.ModPow.RISCV64.saveSquare.length

private theorem site_bound (site : ProductSite) (s : CPU) :
    (site.trace s).length = 5 + Crypto.Ed25519.ScalarMul.RISCV64.program.length := by
  have top : (Crypto.Secp256k1.ModPow.RISCV64.prepare site.isSquare ++ [site.instruction]).length = 5 := by cases site <;> rfl
  simp only [ProductSite.trace, List.length_append, observations_length, child_observations_length, top]

private theorem cycle_bound (s : CPU) : (cycleTrace s).length ≤ cycleBound := by
  unfold cycleTrace productTrace cycleBound
  simp only [List.length_append, site_bound, observations_length]
  split
  · simp only [site_bound]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycle cycleTrace in
private theorem loop_bound (n : Nat) (s : CPU) : (loopTrace n s).length ≤ n * cycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have first := cycle_bound s
    have rest := ih (cycle s)
    omega

def powerBound : Nat := Crypto.Secp256k1.ModPow.RISCV64.enter.length + 256 * cycleBound + Crypto.Secp256k1.ModPow.RISCV64.leave.length

private theorem power_bound {base : Addr} (c : Crypto.Secp256k1.ModPow.RISCV64.Invocation base) : c.trace.length ≤ powerBound := by
  simp only [Crypto.Secp256k1.ModPow.RISCV64.Invocation.trace, powerBound, List.length_append, observations_length]
  have h := loop_bound 256 c.loopStart
  omega

def stepBound : Nat := powerBound + 32 + 3 * (5 + Crypto.Ed25519.ScalarMul.RISCV64.program.length)

theorem transcript_bound (s t : CPU) {base : Addr} (c : Crypto.Secp256k1.ModPow.RISCV64.Invocation (powerBase base)) :
    (transcript s t c.trace).length ≤ stepBound := by
  have each (i : ProductIndex) (q : CPU) :
      (productEvents i q).length = 5 + Crypto.Ed25519.ScalarMul.RISCV64.program.length := by
    have four : (arguments (product i)).length = 4 :=
      (by decide +kernel : ∀ j : ProductIndex, (arguments (product j)).length = 4) i
    simp only [productEvents, enteredEvents, List.length_append, List.length_map, List.length_singleton,
      observations_length, child_observations_length, four]
  have start : (entryEvents s).length = 23 := by
    simp only [entryEvents, powerEntryEvents, observations_length, List.length_append, List.length_map]
    rfl
  have finish : (callerLeave 96).length = 9 := rfl
  simp only [transcript, allProductEvents, List.length_append, List.length_map, observations_length, start, each, finish, stepBound]
  have allowed := power_bound c
  omega

end Crypto.Secp256k1.PointAffine.RISCV64
