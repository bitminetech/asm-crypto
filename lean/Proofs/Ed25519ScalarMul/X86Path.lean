import Proofs.Ed25519ScalarMul.X86Frame

namespace Crypto.Ed25519.ScalarMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Ed25519.ScalarMulImage.X86_64 (instructions)
open Crypto.HMACSHA256.X86_64 (savedBase saveSlots saveRegister returnSlots run_save_registers)
open Crypto.Kzg.FrMul.X86_64 (DataGrants data_grants_append push_grants push_observe restore_grants restore_observe)
open Crypto.P256.ModMul.X86_64 (CallGrants InputValues PublicPointers pushCode restore writtenState
  computed_output call_grants written_pc)
open Crypto.Poly1305.X86_64 (move_effect move)
open Crypto.X86_64.LocalReplay (observe observe_append checkFragment)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem image_checked : checkFragment instructions 0 code = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oldShape : Crypto.P256.ModMul.X86_64.code = (pushCode ++ core) ++ restore := by decide +kernel

theorem savedLiveAndPC (s : Cpu) (live : s.ms = none) :
    (execute pushCode s).ms = none ∧ (execute pushCode s).rip = s.rip + 10#64 := by
  rw [show execute pushCode s = saveSlots.foldl saveRegister s from run_save_registers saveSlots s live]
  simp [saveSlots, saveRegister, live, BitVec.add_assoc]

private theorem moveData (a : Authority) (s : Cpu) : DataGrants a reorder s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem successData (a : Authority) (s : Cpu) : DataGrants a [returnCode] s := by
  exact ⟨⟨[], rfl, by simp⟩, trivial⟩

theorem noStackPop : ∀ slot ∈ returnSlots, slot.1 ≠ .rsp := by decide +kernel

attribute [local irreducible] execute core writtenState

variable [layout : ModulusLayout]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2800000 in
theorem reorderedGrants (cpu : Cpu) (a : Authority) (running : cpu.ms = none)
    (inputs : InputValues (reordered cpu)) (rights : CallGrants a (reordered cpu)) :
    DataGrants a code cpu := by
  let norm := reordered cpu
  let written := writtenState norm
  let cleared := X86.step returnCode written
  have original := call_grants (base := norm.rip) rfl inputs rights
  change DataGrants a Crypto.P256.ModMul.X86_64.code norm at original
  rw [oldShape, data_grants_append, data_grants_append] at original
  have saves : DataGrants a pushCode cpu :=
    push_grants saveSlots (savedBase cpu) cpu running (by simp [savedBase, saveSlots, BitVec.sub_add_cancel])
      rights.scratchWrite
  have arranged : execute reorder (execute pushCode cpu) = execute pushCode norm := by
    rw [reorder_effect _ (savedLiveAndPC cpu running).1, reorder_push cpu running]
  obtain ⟨_, _, sp, live, _⟩ := computed_output norm inputs
  obtain ⟨_, clearedStack, active, _⟩ := successFrame written live
  have stack : cleared.regs.get .rsp = savedBase norm + BitVec.ofNat 64 0 := by
    rw [clearedStack]
    simpa [savedBase] using sp
  have back : DataGrants a restore cleared := by
    apply restore_grants returnSlots (savedBase norm) 0 cleared active stack noStackPop (by decide)
    intro off _ alignment extent
    by_cases privateSlot : off + 8 ≤ 48
    · exact rights.scratchRead off privateSlot
    · have layout : off = 48 := by change off + 8 ≤ 56 at extent; omega
      rw [layout, show savedBase norm + BitVec.ofNat 64 48 = norm.regs.get .rsp from BitVec.sub_add_cancel ..]
      exact rights.link
  have put : execute [returnCode] (execute writeResult cpu) = cleared := by
    rw [write_eq _ running, executeReturnCode]
  simp only [code, data_grants_append]
  rw [run_append, put]
  refine ⟨⟨?_, successData _ _⟩, back⟩
  simp only [writeResult, data_grants_append, run_append, arranged]
  exact ⟨⟨saves, moveData _ _⟩, original.1.2⟩

theorem nativeGrants {base : Val} (c : Invocation base) : DataGrants c.authority code c.cpu := by
  exact reorderedGrants c.cpu c.authority c.live c.inputs c.dataRights

end Crypto.Ed25519.ScalarMul.X86_64
