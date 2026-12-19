import Proofs.BlsEthFastAggregateVerify.Route
import Proofs.BlsEthFastAggregateVerify.RISCVHeaderReplay
import Proofs.BlsEthFastAggregateVerify.RISCVRestore
import Proofs.AES128CTR.RISCV64CallerData
import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Wrapper

open Crypto.BlsEthFastAggregateVerify.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment public_final_fetch data_grants_append)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

private def leave := Crypto.Poly1305.RISCV64.callerLeave 0

private def restore (locals : Nat) (slot : FrameSlot) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2)

private theorem restore_data (s : CPU) (locals : Nat) (slots : List FrameSlot)
    (keep : ∀ slot ∈ slots, slot.register ≠ 2#5)
    (grant : ∀ slot ∈ slots, (Access.read (s.reg 2#5 + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants (slots.map (restore locals)) s := by
  apply DataGrants.of_fixed_operands _ _ [2#5]
  · constructor
    · intro op hit a found
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self
    · intro op hit r member
      obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
      obtain rfl := List.mem_singleton.mp member
      exact fun eq => keep slot here (Option.some.inj eq)
  · intro op hit a found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
    obtain rfl := Option.some.inj found
    exact grant slot here

private theorem leave_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 0 slot) .double).permitted s.mem = true) :
    DataGrants ((leave).map Op.core) s := by
  have split : (leave).map Op.core = (frameSlots.map (restore 0)) ++
      [.core (Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (0 + 112))) 2), .core (Crypto.Poly1305.RISCV64.scalar .ret 2)] := by
    rfl
  have kept : frameSlots.all (fun slot => decide (slot.register ≠ 2#5)) = true := by decide +kernel
  rw [split, data_grants_append]
  exact ⟨restore_data s 0 frameSlots (fun slot h => of_decide_eq_true (List.all_eq_true.mp kept slot h)) grant,
    ⟨rfl, rfl, True.intro⟩⟩

def epilogue (short : Route) : Nat := match short with
  | .insufficient => 252
  | .worker => 60
  | .empty => 220

set_option maxHeartbeats 16000000 in
theorem finish_checked (short : Route) : checkFragment (epilogue short) finish = true := by cases short <;> decide +kernel

theorem finish_linked (short : Route) {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (epilogue short)) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 0 slot) .double).permitted s.mem = true) :
    Replay base s (observations (finish) s) (returned s) :=
  fragment_replay (finish_checked short) pc image entry (leave_data s reads)


def finishRet : Op := .core (Crypto.Poly1305.RISCV64.scalar .ret 2)
def finishPrefix : List Op := (finish).dropLast

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finish_split : finish = finishPrefix ++ [finishRet] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finish_observations (s t : CPU) (same : PublicFlow [0#5, 2#5] s t) :
    observations (finish) s = observations (finish) t := by
  rw [finish_split]
  exact public_final_fetch (ops := finishPrefix) (last := finishRet) (known := [0#5, 2#5])
    (by decide +kernel) same (by intro u; rfl)

theorem finish_paired (short : Route) {base : Addr} (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 (epilogue short))
    (pcT : t.pc = base + BitVec.ofNat 64 (epilogue short))
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 0 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 0 slot) .double).permitted t.mem = true) :
    ∃ events, events.length = 15 ∧ Replay base s events (returned s) ∧ Replay base t events (returned t) := by
  have same : PublicFlow [0#5, 2#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact stack
  refine ⟨observations (finish) s, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), finish_linked short s pcS imageS entryS readsS, ?_⟩
  rw [finish_observations s t same]
  exact finish_linked short t pcT imageT entryT readsT

#print axioms finish_checked
#print axioms finish_linked
#print axioms finish_split
#print axioms finish_observations
#print axioms finish_paired

end Crypto.BlsEthFastAggregateVerify.RISCV64.Wrapper
