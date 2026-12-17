import Proofs.KzgBlobToKzgCommitment.ARMInvocation
import Proofs.KzgBlobToKzgCommitment.Storage
import Proofs.KzgG1Lincomb.ARMInstalled

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

open Crypto.Baseline (Address Region Authority)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Arm64 (State)

def nested (u : State) : G1Lincomb.ARM64.Context := ⟨u,4096,168232⟩

structure LincombArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = lincombBase base
  request : G1Lincomb.ARM64.request u 4096 168232 = (buffers s n).combination

variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat}
    {c : Invocation rom base s n}

namespace AtCall
variable (h : AtCall c u)
include h

theorem combination_inside :
    ∀ p, (G1Lincomb.ARM64.layoutAt u).area.Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 1520).Contains p → _
  rw [h.stack]
  exact stack_child (used := 96) h.parent.enough (by decide)

theorem combination_separate :
    (G1Lincomb.ARM64.layoutAt u).area.Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 1520).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 96) h.parent.enough (by decide)

theorem enough :
    G1Lincomb.Enough (buffers s n).combination (G1Lincomb.ARM64.layoutAt u) := by
  refine c.mapping.lincomb h.ready ⟨?_,by change 96 ≤ 96; decide⟩ ?_ h.combination_inside
  · change 1520 ≤ (u.sp).toNat
    have room := h.room
    omega
  · have align := h.align
    have room := h.room
    change (u.sp - 96#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ (u.sp).toNat; omega)]
    change ((u.sp).toNat - 96) % 16 = 0
    omega

theorem immutable (a : Region) (ha : rom a) :
    G1Lincomb.Immutable (buffers s n).combination (G1Lincomb.ARM64.layoutAt u) a :=
  c.mapping.lincomb_fixed h.ready h.combination_inside (.inr (.inr ha))

theorem combination_read (p : Address)
    (hp : G1Lincomb.available (buffers s n).combination (G1Lincomb.ARM64.layoutAt u) p) :
    (scope rom base s n).protected p := by
  rcases hp with data | stack
  · rcases h.ready.combination_live p data with setup | scratch
    · exact .inl (.inr (.inl setup))
    · exact .inr (.inr (.inl scratch))
  · exact .inr (.inl (h.combination_inside p stack))

theorem combination_write (p : Address)
    (hp : (buffers s n).combination.writable p ∨ (G1Lincomb.ARM64.layoutAt u).area.Contains p) :
    (scope rom base s n).exclusive p := by
  rcases hp with data | stack
  · exact .inr (.inl (h.ready.combination_writes p data))
  · exact .inl (h.combination_inside p stack)


end AtCall
end Crypto.Kzg.BlobToKzgCommitment.ARM64
