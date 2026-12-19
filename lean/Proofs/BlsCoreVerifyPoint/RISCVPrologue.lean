import Proofs.BlsCoreVerifyPoint.RISCVLinked
import Proofs.AES128CTR.RISCV64CallerData
import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment public_final_fetch data_grants_append)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

private def save (locals : Nat) (slot : FrameSlot) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar (.store .double slot.register 2#5 (savedOffset locals slot)) 2)

private theorem save_data (s : CPU) (locals : Nat) (slots : List FrameSlot)
    (grant : ∀ slot ∈ slots, (Access.write (s.reg 2#5 + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants (slots.map (save locals)) s := by
  apply DataGrants.of_fixed_operands _ _ [2#5]
  · constructor
    · intro op hit a found
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self
    · intro op hit r member
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      rintro h
      cases h
  · intro op hit a found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
    obtain rfl := Option.some.inj found
    exact grant slot here

private theorem enter_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots, (Access.write (reservedStack s 16 + savedOffset 16 slot) .double).permitted s.mem = true) :
    DataGrants ((saveFrame).map Op.core) s := by
  let reserve : Op := .core (Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (16 + 112))) 2)
  let ready := reserve.step s
  have stack : ready.reg 2#5 = reservedStack s 16 := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-BitVec.ofNat 64 (16 + 112)))).reg 2#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, reservedStack, BitVec.sub_eq_add_neg]
  change DataGrants (reserve :: frameSlots.map (save 16)) s
  refine ⟨rfl, save_data ready 16 frameSlots ?_⟩
  intro slot inFrame
  rw [stack]
  exact grant slot inFrame

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 16 + savedOffset 16 slot) .double).permitted s.mem = true) :
    DataGrants entryCode s := by
  rw [entryCode, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨enter_data s grant, ?_⟩
  apply DataGrants.no_memory
  decide +kernel

theorem capture_linked {base : Addr} (s : CPU)
    (pc : s.pc = base) (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 16 + savedOffset 16 slot) .double).permitted s.mem = true) :
    Replay base s (observations entryCode s) (execute entryCode s) := by
  apply fragment_replay capture_checked _ image entry (capture_data s grant)
  simpa using pc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_observations (s t : CPU) (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations entryCode s = observations entryCode t := by
  have same : PublicFlow [2#5] s t := ⟨pc, by
    intro r member
    have : r = 2#5 := by simpa using member
    subst r
    exact stack⟩
  exact (public_fragment (ops := entryCode) (selected := []) (by decide +kernel) same).1

theorem capture_paired {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (grantS : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 16 + savedOffset 16 slot) .double).permitted s.mem = true)
    (grantT : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack t 16 + savedOffset 16 slot) .double).permitted t.mem = true) :
    ∃ events, events.length = 19 ∧ Replay base s events (execute entryCode s) ∧ Replay base t events (execute entryCode t) := by
  refine ⟨observations entryCode s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), capture_linked s pcS imageS entryS grantS, ?_⟩
  rw [capture_observations s t (pcS.trans pcT.symm) stack]
  exact capture_linked t pcT imageT entryT grantT

#print axioms capture_data
#print axioms capture_linked
#print axioms capture_observations
#print axioms capture_paired

end Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper
