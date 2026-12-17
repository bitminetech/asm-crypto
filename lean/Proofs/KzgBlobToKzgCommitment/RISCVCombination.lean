import Proofs.KzgBlobToKzgCommitment.RISCVInvocation
import Proofs.KzgBlobToKzgCommitment.Storage
import Proofs.KzgG1Lincomb.RISCVInstalled

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

open Crypto.Baseline (Address Region Authority)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64 (CPU Addr)

def nested (u : CPU) : G1Lincomb.RISCV64.Context := ⟨u,4096,168232⟩

structure LincombArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = lincombBase base
  request : G1Lincomb.RISCV64.request u 4096 168232 = (buffers s n).combination

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n}

namespace AtCall
variable (h : AtCall c u)
include h

theorem combination_inside :
    ∀ p, (G1Lincomb.RISCV64.layoutAt u).area.Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 1616).Contains p → _
  rw [h.stack]
  exact stack_child (used := 112) h.parent.enough (by decide)

theorem combination_separate :
    (G1Lincomb.RISCV64.layoutAt u).area.Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 1616).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 112) h.parent.enough (by decide)

theorem enough :
    G1Lincomb.Enough (buffers s n).combination (G1Lincomb.RISCV64.layoutAt u) := by
  refine c.mapping.lincomb h.ready ⟨?_,by change 112 ≤ 112; decide⟩ ?_ h.combination_inside
  · change 1616 ≤ (u.reg 2#5).toNat
    have room := h.room
    omega
  · have align := h.align
    have room := h.room
    change (u.reg 2#5 - 112#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (u.reg 2#5).toNat; omega)]
    change ((u.reg 2#5).toNat - 112) % 16 = 0
    omega

theorem immutable (a : Region) (ha : rom a) :
    G1Lincomb.Immutable (buffers s n).combination (G1Lincomb.RISCV64.layoutAt u) a :=
  c.mapping.lincomb_fixed h.ready h.combination_inside (.inr (.inr (.inr (.inr (.inr ha)))))

theorem combination_read (p : Address)
    (hp : G1Lincomb.available (buffers s n).combination (G1Lincomb.RISCV64.layoutAt u) p) :
    (scope rom base s n).protected p := by
  rcases hp with data | stack
  · rcases h.ready.combination_live p data with setup | scratch
    · exact .inl (.inr (.inl setup))
    · exact .inr (.inr (.inl scratch))
  · exact .inr (.inl (h.combination_inside p stack))

theorem combination_write (p : Address)
    (hp : (buffers s n).combination.writable p ∨ (G1Lincomb.RISCV64.layoutAt u).area.Contains p) :
    (scope rom base s n).exclusive p := by
  rcases hp with data | stack
  · exact .inr (.inl (h.ready.combination_writes p data))
  · exact .inl (h.combination_inside p stack)


end AtCall
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
