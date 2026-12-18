import Proofs.BlsHashToG2.RISCVChecked
import Proofs.AES128CTR.RISCV64CallerData
import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment public_final_fetch data_grants_append)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

private def leave := Crypto.Poly1305.RISCV64.callerLeave 192

private def save (locals : Nat) (slot : FrameSlot) : Op :=
  .core (scalar (.store .double slot.register 2#5 (savedOffset locals slot)) 2)

private def restore (locals : Nat) (slot : FrameSlot) : Op :=
  .core (scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2)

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

private theorem enter_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots, (Access.write (reservedStack s 192 + savedOffset 192 slot) .double).permitted s.mem = true) :
    DataGrants ((enter).map Op.core) s := by
  let reserve : Op := .core (scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (192 + 112))) 2)
  let ready := reserve.step s
  have stack : ready.reg 2#5 = reservedStack s 192 := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-BitVec.ofNat 64 (192 + 112)))).reg 2#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, reservedStack, BitVec.sub_eq_add_neg]
  change DataGrants (reserve :: frameSlots.map (save 192)) s
  refine ⟨rfl, save_data ready 192 frameSlots ?_⟩
  intro slot inFrame
  rw [stack]
  exact grant slot inFrame

private theorem leave_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 192 slot) .double).permitted s.mem = true) :
    DataGrants ((leave).map Op.core) s := by
  have split : (leave).map Op.core = (frameSlots.map (restore 192)) ++
      [.core (scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (192 + 112))) 2), .core (scalar .ret 2)] := by
    rfl
  have kept : frameSlots.all (fun slot => decide (slot.register ≠ 2#5)) = true := by decide +kernel
  rw [split, data_grants_append]
  exact ⟨restore_data s 192 frameSlots (fun slot h => of_decide_eq_true (List.all_eq_true.mp kept slot h)) grant,
    ⟨rfl, rfl, True.intro⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 192 + savedOffset 192 slot) .double).permitted s.mem = true) :
    DataGrants capture s := by
  rw [capture, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨enter_data s grant, ?_⟩
  apply DataGrants.no_memory
  decide +kernel

theorem capture_linked {base : Addr} (s : CPU)
    (pc : s.pc = base) (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 192 + savedOffset 192 slot) .double).permitted s.mem = true) :
    Replay base s (observations capture s) (execute capture s) := by
  apply fragment_replay Wrapper.capture_checked _ image entry (capture_data s grant)
  simpa using pc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_observations (s t : CPU) (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations capture s = observations capture t := by
  have same : PublicFlow [2#5] s t := ⟨pc, by
    intro r member
    have : r = 2#5 := by simpa using member
    subst r
    exact stack⟩
  exact (public_fragment (ops := capture) (selected := []) (by decide +kernel) same).1

theorem capture_paired {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (grantS : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 192 + savedOffset 192 slot) .double).permitted s.mem = true)
    (grantT : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack t 192 + savedOffset 192 slot) .double).permitted t.mem = true) :
    ∃ events, events.length = 18 ∧ Replay base s events (execute capture s) ∧ Replay base t events (execute capture t) := by
  refine ⟨observations capture s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), capture_linked s pcS imageS entryS grantS, ?_⟩
  rw [capture_observations s t (pcS.trans pcT.symm) stack]
  exact capture_linked t pcT imageT entryT grantT

theorem finish_linked (r : Report) {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset r)) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 192 slot) .double).permitted s.mem = true) :
    Replay base s (observations (finish) s) (returned s) :=
  fragment_replay (Wrapper.finish_checked r) pc image entry (leave_data s reads)


def finishRet : Op := .core (scalar .ret 2)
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

theorem finish_paired (r : Report) {base : Addr} (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset r))
    (pcT : t.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset r))
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 192 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 192 slot) .double).permitted t.mem = true) :
    ∃ events, events.length = 15 ∧ Replay base s events (returned s) ∧ Replay base t events (returned t) := by
  have same : PublicFlow [0#5, 2#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact stack
  refine ⟨observations (finish) s, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), finish_linked r s pcS imageS entryS readsS, ?_⟩
  rw [finish_observations s t same]
  exact finish_linked r t pcT imageT entryT readsT

#print axioms capture_data
#print axioms capture_linked
#print axioms capture_observations
#print axioms capture_paired
#print axioms finish_linked
#print axioms finish_split
#print axioms finish_observations
#print axioms finish_paired

end Crypto.BlsHashToG2.RISCV64.Wrapper
