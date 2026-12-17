import Proofs.KzgBlobToKzgCommitment.X86Invocation
import Proofs.KzgBlobToKzgCommitment.Storage
import Proofs.KzgG1Lincomb.X86Installed

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

open Crypto.Baseline (Address Region Authority)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open X86

def Profile.adx : Profile → Bool
  | .baseline => false
  | .sha => true

def callerStack (u : Cpu) : Region := ⟨u.regs.get .rsp,64⟩

def freezeReturn (a : Authority) (u : Cpu) : Authority where
  readable := a.readable
  writable p := a.writable p ∧ ¬(callerStack u).Contains p
  executable := a.executable

def nested (profile : Profile) (a : Authority) (u : Cpu) : G1Lincomb.X86_64.Context :=
  ⟨u,4096,168232,profile.adx,freezeReturn a u⟩

structure LincombArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = lincombBase base
  request : G1Lincomb.X86_64.request u 4096 168232 = (buffers s n).combination

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n}

namespace AtCall
variable (h : AtCall c u)
include h

theorem combination_inside :
    ∀ p, (G1Lincomb.X86_64.layoutAt u).area.Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 1480).Contains p → _
  rw [h.stack]
  exact stack_child (used := 64) h.parent.enough (by decide)

theorem combination_separate :
    (G1Lincomb.X86_64.layoutAt u).area.Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 1480).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 64) h.parent.enough (by decide)

theorem enough :
    G1Lincomb.Enough (buffers s n).combination (G1Lincomb.X86_64.layoutAt u) := by
  refine c.mapping.lincomb h.ready ⟨?_,by change 48 ≤ 88; decide⟩ ?_ h.combination_inside
  · change 1480 ≤ (u.regs.get .rsp).toNat
    have room := h.room
    omega
  · have align := h.align
    have room := h.room
    change (u.regs.get .rsp - 88#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (by change 88 ≤ (u.regs.get .rsp).toNat; omega)]
    change ((u.regs.get .rsp).toNat - 88) % 16 = 0
    omega

theorem immutable (a : Region) (ha : rom a) :
    G1Lincomb.Immutable (buffers s n).combination (G1Lincomb.X86_64.layoutAt u) a :=
  c.mapping.lincomb_fixed h.ready h.combination_inside (.inr (.inr (.inl ha)))

theorem combination_read (p : Address)
    (hp : G1Lincomb.available (buffers s n).combination (G1Lincomb.X86_64.layoutAt u) p) :
    (scope rom profile base s n).protected p := by
  rcases hp with data | stack
  · rcases h.ready.combination_live p data with setup | scratch
    · exact .inl (.inr (.inl setup))
    · exact .inr (.inr (.inl scratch))
  · exact .inr (.inl (h.combination_inside p stack))

theorem combination_write (p : Address)
    (hp : (buffers s n).combination.writable p ∨ (G1Lincomb.X86_64.layoutAt u).area.Contains p) :
    (scope rom profile base s n).exclusive p := by
  rcases hp with data | stack
  · exact .inr (.inl (h.ready.combination_writes p data))
  · exact .inl (h.combination_inside p stack)


theorem protect : callerStack u = localFrame s := by
  unfold callerStack
  rw [h.stack]
  rfl

theorem away_return (p : Address)
    (hp : (buffers s n).combination.writable p ∨ (G1Lincomb.X86_64.layoutAt u).area.Contains p) :
    ¬(callerStack u).Contains p := by
  rw [h.protect]
  intro hit
  rcases hp with data | stack
  · exact c.mapping.stackStorage p ⟨h.parent.local_inside p hit,h.ready.combination_writes p data⟩
  · exact h.combination_separate p ⟨stack,hit⟩

theorem link_safe : G1Lincomb.X86_64.Link (nested profile c.authority u) := by
  refine ⟨h.link,?_,?_⟩
  · intro j hj
    exact c.readable _ (.inr (.inl (h.parent.link_inside h.stack _
      (caller_region_contains_offset _ h.incoming_valid j hj))))
  · intro j hj write
    apply write.2
    rw [h.protect]
    exact h.incoming_inside _ (caller_region_contains_offset _ h.incoming_valid j hj)

end AtCall
end Crypto.Kzg.BlobToKzgCommitment.X86_64
