import Proofs.AES128GCMAD.X86Captured

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations DataGrants data_grants_append encrypt4_pushes_outside)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack wrapperInputCount wrapperOutputCapacity)

def exitOffset : Nat := 0x21b

theorem exit_canonical {base : Val} (call : Invocation base) : canonical (wrapperPC base exitOffset) = true :=
  (call.imagesAllowed Image.wrapper).code exitOffset (by decide +kernel) |>.1

def checkedSealed (s : Cpu) : Cpu := execute [subtractTag, checkSealed] s

def checkedCapacity (s : Cpu) : Cpu := execute (outputHeader ++ [subtractHeader, checkCapacity]) s

def checkedOutputLength (s : Cpu) : Cpu := execute [compareLength, checkLength] s

private theorem arithmetic_grants (a : Authority) (s : Cpu) :
    DataGrants a [subtractTag, checkSealed] s ∧ DataGrants a [subtractHeader, checkCapacity] s ∧
      DataGrants a [compareLength, checkLength] s := by
  have empty : ∀ (code : List Instr), code = [subtractTag, checkSealed] ∨ code = [subtractHeader, checkCapacity] ∨
      code = [compareLength, checkLength] → DataGrants a code s := by
    intro code shape
    rcases shape with rfl | rfl | rfl <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  exact ⟨empty _ (.inl rfl), empty _ (.inr (.inl rfl)), empty _ (.inr (.inr rfl))⟩

structure SealedChecked {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = wrapperPC base (if call.sealed.bytes.size < 16 then exitOffset else 0x34)
  live : out.ms = none
  stack : out.regs.get .rsp = wrapperStack call.cpu
  memory : out.mem = pushedMemory call.cpu 6
  status : out.regs.get .rax = 3#64
  count : out.regs.get .r15 = wrapperInputCount call.cpu - 16#64
  arguments : WrapperArguments call.cpu out

set_option maxRecDepth 10000 in
theorem check_sealed_linked {base : Val} (call : Invocation base) {s : Cpu} {history : List Event}
    (ran : LinkedReplay (family base) call.authority call.cpu history s) (ready : HeaderRead call s) :
    LinkedReplay (family base) call.authority s (observations [subtractTag, checkSealed] s) (checkedSealed s) ∧
      SealedChecked call (checkedSealed s) := by
  have dest : canonical (s.rip + 0x1f1#64) = true := by rw [ready.pc, wrapper_pc_plus]; exact exit_canonical call
  have effect : checkedSealed s = _ := input_length_effect s ready.live dest
  have live : (checkedSealed s).ms = none := by rw [effect]; exact ready.live
  have code := (call.images.kept call.imagesAllowed ran) .wrapper
  refine ⟨wrapper_fragment checked_fragments.2.1 ready.pc code (call.imagesAllowed .wrapper)
    (arithmetic_grants call.authority s).1 live, ⟨?_, live, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [effect, ready.count, input_count call, ready.pc]
    by_cases short : call.sealed.bytes.size < 16 <;> simp only [short, if_true, if_false, wrapper_pc_plus] <;> rfl
  · rw [effect]; exact (Regs.get_set_ne _ _ _ _ (by decide)).trans ready.stack
  · rw [effect]; exact ready.memory
  · rw [effect]; exact (Regs.get_set_ne _ _ _ _ (by decide)).trans ready.status
  · rw [effect, Regs.get_set_same, ready.count]
  · apply ready.arguments.kept
    intro r known
    rw [effect]
    apply Regs.get_set_ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl <;> decide

structure CapacityChecked {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = wrapperPC base (if (wrapperOutputCapacity call.cpu).toNat < 24 then exitOffset else 0x46)
  live : out.ms = none
  stack : out.regs.get .rsp = wrapperStack call.cpu
  memory : out.mem = pushedMemory call.cpu 6
  status : out.regs.get .rax = 1#64
  count : out.regs.get .r15 = wrapperInputCount call.cpu - 16#64
  capacity : out.regs.get .rcx = wrapperOutputCapacity call.cpu - 24#64
  arguments : WrapperArguments call.cpu out

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4100000 in
theorem check_capacity_linked {base : Val} (call : Invocation base) {s : Cpu} {history : List Event}
    (ran : LinkedReplay (family base) call.authority call.cpu history s) (ready : SealedChecked call s)
    (hasTag : 16 ≤ call.sealed.bytes.size) :
    LinkedReplay (family base) call.authority s (observations (outputHeader ++ [subtractHeader, checkCapacity]) s) (checkedCapacity s) ∧
      CapacityChecked call (checkedCapacity s) := by
  let loaded := execute outputHeader s
  have entryPC : s.rip = wrapperPC base 0x34 := by simpa only [if_neg (Nat.not_lt.mpr hasTag)] using ready.pc
  obtain ⟨regs, mem, live, cursor⟩ := output_header_fields s ready.live
  have atCapacity : loaded.rip = wrapperPC base 0x3c := by rw [cursor, entryPC, wrapper_pc_plus]
  have target : canonical (loaded.rip + 0x1df#64) = true := by rw [atCapacity, wrapper_pc_plus]; exact exit_canonical call
  have permitted : DataGrants call.authority (outputHeader ++ [subtractHeader, checkCapacity]) s := by
    rw [data_grants_append]
    exact ⟨capacity_grants call s ready.live ready.arguments.output, (arithmetic_grants call.authority loaded).2.1⟩
  have cap : loaded.regs.get .rcx = wrapperOutputCapacity call.cpu := by
    rw [regs, Regs.get_set_same, ready.arguments.output, ready.memory]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    exact encrypt4_pushes_outside call.cpu _ ((wrapper_header_read call).capacity ⟨j, hj⟩)
  have effect : checkedCapacity s = step checkCapacity (step subtractHeader loaded) := by
    simp only [checkedCapacity, Crypto.Poly1305.X86_64.execute_append]
    rfl
  rw [output_capacity_effect loaded live target] at effect
  have active : (checkedCapacity s).ms = none := by rw [effect]; exact live
  have code := (call.images.kept call.imagesAllowed ran) .wrapper
  refine ⟨wrapper_fragment checked_fragments.2.2.1 entryPC code (call.imagesAllowed .wrapper) permitted active,
    ⟨?_, active, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [effect, cap, atCapacity]
    by_cases small : (wrapperOutputCapacity call.cpu).toNat < 24 <;> simp only [small, if_true, if_false, wrapper_pc_plus] <;> rfl
  · rw [effect, regs]; simpa (config := {decide := true}) only [Regs.get_set_ne] using ready.stack
  · rw [effect]; exact mem.trans ready.memory
  · rw [effect, regs]; simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same]
  · rw [effect, regs]; simpa (config := {decide := true}) only [Regs.get_set_ne] using ready.count
  · rw [effect, Regs.get_set_same, cap]
  · apply ready.arguments.kept
    intro r known
    rw [effect, regs]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl <;> rfl

structure OutputLengthChecked {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = wrapperPC base
    (if (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16) then exitOffset else 0x4f)
  live : out.ms = none
  stack : out.regs.get .rsp = wrapperStack call.cpu
  memory : out.mem = pushedMemory call.cpu 6
  status : out.regs.get .rax = 1#64
  count : (out.regs.get .r15).toNat = call.sealed.bytes.size - 16
  arguments : WrapperArguments call.cpu out

set_option maxRecDepth 10000 in
theorem check_output_length_linked {base : Val} (call : Invocation base) {s : Cpu} {history : List Event}
    (ran : LinkedReplay (family base) call.authority call.cpu history s) (ready : CapacityChecked call s)
    (hasTag : 16 ≤ call.sealed.bytes.size) (hasHeader : 24 ≤ (wrapperOutputCapacity call.cpu).toNat) :
    LinkedReplay (family base) call.authority s (observations [compareLength, checkLength] s) (checkedOutputLength s) ∧
      OutputLengthChecked call (checkedOutputLength s) := by
  have entryPC : s.rip = wrapperPC base 0x46 := by simpa only [if_neg (Nat.not_lt.mpr hasHeader)] using ready.pc
  have dest : canonical (s.rip + 0x1d5#64) = true := by rw [entryPC, wrapper_pc_plus]; exact exit_canonical call
  have effect : checkedOutputLength s = _ := output_length_effect s ready.live dest
  have active : (checkedOutputLength s).ms = none := by rw [effect]; exact ready.live
  have countFit : 16 ≤ (wrapperInputCount call.cpu).toNat := by rwa [input_count call]
  have count : (s.regs.get .r15).toNat = call.sealed.bytes.size - 16 := by
    rw [ready.count, BitVec.toNat_sub_of_le countFit, input_count call]
    rfl
  have capacity : (s.regs.get .rcx).toNat = (wrapperOutputCapacity call.cpu).toNat - 24 := by
    rw [ready.capacity, BitVec.toNat_sub_of_le hasHeader]
    rfl
  have short : (s.regs.get .rcx).toNat < (s.regs.get .r15).toNat ↔
      (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16) := by
    rw [capacity, count]
    omega
  have code := (call.images.kept call.imagesAllowed ran) .wrapper
  refine ⟨wrapper_fragment checked_fragments.2.2.2.1 entryPC code (call.imagesAllowed .wrapper)
    (arithmetic_grants call.authority s).2.2 active, ⟨?_, active, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [effect, entryPC]
    by_cases small : (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)
    · rw [if_pos small, if_pos (short.mpr small), wrapper_pc_plus]; rfl
    · rw [if_neg small, if_neg (fun h => small (short.mp h)), wrapper_pc_plus]
  · rw [effect]; exact ready.stack
  · rw [effect]; exact ready.memory
  · rw [effect]; exact ready.status
  · rw [effect]; exact count
  · apply ready.arguments.kept
    intro r _
    rw [effect]

end Crypto.AES128GCMAD.X86_64
