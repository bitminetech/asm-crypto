import Proofs.BlsG2Add.X86Resources
import Proofs.BlsG2Add.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (saveRegister returnSlots returnCode popInstruction pop_step restoreSlot
  releaseFrame release_step)
open Crypto.X86_64.Linked (LinkedReplay)

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

theorem prepare_grants {base : Val} (c : Invocation base) : DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (2448 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stackRegion, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 2456; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem capture_path {base : Val} (c : Invocation base) :
    ∃ trace, LinkedReplay (family base) c.authority c.cpu trace (execute capture c.cpu) ∧
      trace.length = capture.length ∧ trace = wrapperEvents capture c.cpu := by
  have start : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have map : Crypto.X86_64.FieldReplay.loaded selectedInstructions base c.cpu := by simpa only [Image.addr, c.pc] using c.code .wrapper
  have code : Crypto.X86_64.Linked.CodeAuthority selectedInstructions base c.authority := by
    simpa only [Image.addr, c.pc] using c.codeRights .wrapper
  exact wrapper_replay capture_fragment start map code (prepare_grants c)
    ((capture_effect c.cpu c.live).live.trans c.live)

end Crypto.BlsG2Add.X86_64
