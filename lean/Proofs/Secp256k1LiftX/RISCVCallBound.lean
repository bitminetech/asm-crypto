import Proofs.Secp256k1LiftX.RISCVCallTrace

namespace Crypto.Secp256k1.LiftX.RISCV64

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

open Crypto.Secp256k1.PointAdd.RISCV64 (fieldCode)
def callBound (i : CallIndex) : Nat :=
  (callArguments i).length + 1 + match (plan i).op with
    | .field op => (fieldCode op).length
    | .power => powerBound

def rootBound := ([0,1,2,3,4,5].map callBound).sum

theorem CallEvents.bound {base : BitVec 64} {s : CPU} {i events}
    (h : CallEvents base s i events) : events.length ≤ callBound i := by
  obtain ⟨u,v,_,_,_,_,_,_,body,rfl⟩ := h
  cases body with
  | field op kind _ =>
    simp [callBound,kind,entryTrace,fieldTrace,setupOps,observations_length,List.length_map]
  | power c index _ _ =>
    subst i
    have kind : (plan 4).op = .power := rfl
    have child := power_bound c
    simp only [callBound,kind,entryTrace,setupOps,observations_length,List.length_map,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    exact Nat.add_le_add_left child _

theorem CallList.bound {base : BitVec 64} {s : CPU} {indices events}
    (h : CallList base s indices events) : events.length ≤ (indices.map callBound).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    rw [List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add head.bound ih

end Crypto.Secp256k1.LiftX.RISCV64
