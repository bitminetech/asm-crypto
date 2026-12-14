import Proofs.KzgCellChallenge.X86Resources
import Proofs.KzgChallenge.X86Ready

set_option autoImplicit false

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (callInstruction one_access)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

def callOffset (hash : Bool) : Nat := if hash then 268 else 279

def displacement (image : Image) (hash : Bool) : Int :=
  (if hash then image.linked.shaOffset else image.linked.digestOffset) - (if hash then 273 else 284)

def callTarget (image : Image) (base : Val) (hash : Bool) : Val :=
  if hash then shaBase image base else digestBase image base

theorem call_effect (image : Image) (base : Val) (hash : Bool) (s : Cpu)
    (pc : s.rip = base + (if hash then 268#64 else 279#64))
    (live : s.ms = none) (valid : canonical (callTarget image base hash) = true) :
    step (callInstruction (displacement image hash)) s =
      (s.push .q (s.rip + 5#64)).setRip (callTarget image base hash) := by
  have destination : s.rip + 5#64 + BitVec.ofInt 64 (displacement image hash) = callTarget image base hash := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases hash <;> cases image <;> rfl
  have can : canonical (s.rip + 5#64 + BitVec.ofInt 64 (displacement image hash)) = true := destination ▸ valid
  rw [callInstruction, Crypto.HMACSHA256.X86_64.direct_call _ _ live can, destination]

def called (image : Image) (base : Val) (hash : Bool) (s : Cpu) : Cpu :=
  (s.push .q (s.rip + 5#64)).setRip (callTarget image base hash)

def callEvents (image : Image) (hash : Bool) (s : Cpu) : List Event :=
  [(s.rip, callInstruction (displacement image hash), [⟨true, s.regs.get .rsp - 8#64, 8⟩])]

set_option maxHeartbeats 2000000 in
theorem call_site (image : Image) (hash : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks image) (callOffset hash) =
      some (callInstruction (displacement image hash)) := by
  cases hash <;> cases image <;> decide +kernel

theorem call_registers (image : Image) (base : Val) (hash : Bool) (s : Cpu) :
    (called image base hash s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (∀ r, r ≠ .rsp → (called image base hash s).regs.get r = s.regs.get r) ∧
      (called image base hash s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) ∧
      (called image base hash s).rip = callTarget image base hash ∧ (called image base hash s).ms = s.ms := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp only [called, Cpu.push, Cpu.setRip, Size.bytes, Cpu.setReg, Cpu.writeMem,
      Value.writeView_q, Regs.get_set_same]
    rfl
  · intro r diff
    simp only [called, Cpu.push, Cpu.setRip, Size.bytes, Cpu.setReg, Cpu.writeMem, Value.writeView_q]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm diff)

theorem return_slot (image : Image) (base : Val) (hash : Bool) (s : Cpu) :
    (called image base hash s).mem.readSize .q ((called image base hash s).regs.get .rsp) = s.rip + 5#64 := by
  rw [(call_registers image base hash s).1, (call_registers image base hash s).2.2.1]
  exact read64_write64 _ _ _

theorem call_target_canonical {image : Image} {base : Val} (c : Invocation image base) (hash : Bool) :
    canonical (callTarget image base hash) = true := by
  let region := if hash then hashRegion image base
    else Crypto.Kzg.FrFromDigest.X86_64.codeRegion (callTarget image base false)
  have mem : region ∈ shared c.request (codeRegions image base c.cpu) := by
    cases hash <;> simp [region, shared, codeRegions, executableRegions, callTarget]
  have valid := c.geometry.valid _ (List.mem_append_left _ mem)
  have p : region.base = callTarget image base hash := by cases hash <;> rfl
  have someByte : 0 < region.bytes := by
    cases hash
    · change 0 < Crypto.Keccak256.byteLength Crypto.Kzg.FrFromDigest.x86Instructions
      decide +kernel
    · change 0 < (hashBytes image).size
      unfold hashBytes; split <;> decide +kernel
  have seen := caller_region_contains_offset region valid 0 someByte
  have inTarget : region.Contains (callTarget image base hash) := by
    simpa only [BitVec.add_zero, p] using seen
  exact c.canonicalData _ (.inl ⟨_, mem, inTarget⟩)

theorem edge_path {image : Image} {base : Val} (c : Invocation image base) (hash : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset hash))
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) (live : s.ms = none)
    (code : loaded (chunks image) base s) :
    LinkedReplay (family image base) c.authority s (callEvents image hash s) (called image base hash s) := by
  have disp := call_site image hash
  have target := call_target_canonical c hash
  have addr : s.regs.get .rsp - 8#64 = (frame c.cpu).base + BitVec.ofNat 64 504 := by
    change s.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
    rw [sp]
    bv_omega
  have small : callOffset hash < 2 ^ 64 := by cases hash <;> decide
  have fits : callOffset hash + 5 ≤ Crypto.Keccak256.byteLength (chunks image) := by
    cases hash <;> cases image <;> decide +kernel
  have access := one_access (s := s) (i := callInstruction (displacement image hash)) (code_byte c pc (len := 5) fits) (d := ⟨true, s.regs.get .rsp - 8#64, 8⟩) (by
    intro p hit
    rw [addr] at hit
    exact writable_word c (r := frame c.cpu) (by simp [exclusive]) 504 (by change _ ≤ 568; decide) p hit)
  have known : Form (callInstruction (displacement image hash)) := .direct _
  have stepRun := fetched_step disp pc small code live known rfl access
  have pc' : s.rip = base + (if hash then 268#64 else 279#64) := by cases hash <;> exact pc
  rw [show step (callInstruction (displacement image hash)) s = called image base hash s from
    call_effect image base hash s pc' live target] at stepRun
  exact stepRun

end Crypto.Kzg.CellChallenge.X86_64
