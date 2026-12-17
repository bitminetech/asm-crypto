import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Fragments

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointMul.X86_64 (observes)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect observes_eq parentTrace)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

set_option maxRecDepth 21000
set_option maxHeartbeats 2500000

open Crypto.X86_64 (platformState MemoryEffect)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.Poly1305.X86_64 (LocalForm)

theorem observation {s : Cpu} {i : Instr} {ev : List DataAccess}
    (h : localAccesses s i = some ev) : (observes s i).getD [] = ev := by
  rw [observes_eq,h]
  rfl

def Grants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, localAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ Grants access tail (step i s)

def mainFamily (base : Val) : Family Unit where
  bytes _ := x86Instructions
  address _ := base
  decoder _ := decodeChunk
  form _ := LinkedForm
  observes _ := localAccesses
  observes_overlay _ := Crypto.Poly1305.X86_64.localAccesses_overlay
  memory_effect := by intro r i; exact LinkedForm.memory_effect
  platform := by intro r i; exact linked_platform

theorem supported_form {i : Instr} (check : supported i = true) :
    LinkedForm i ∧ ∀ s : Cpu, s.ms = none → (step i s).ms = none → Crypto.X86_64.linear i = true →
      (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  have basic (instr : Instr) (h : LocalForm instr) : LinkedForm instr ∧
      ∀ s : Cpu, s.ms = none → (step instr s).ms = none → Crypto.X86_64.linear instr = true →
        (step instr s).rip = s.rip + BitVec.ofNat 64 instr.len :=
    ⟨(.localInstruction h),fun _ => h.next_pc⟩
  simp only [supported,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with (reg | rfl) | rfl
  · exact basic _ (operation_checked reg)
  · exact basic _ (.scalar ⟨.shr .q (.reg .rcx) 13,rfl⟩)
  · exact basic _ (.scalar ⟨.shl .q (.reg .rdi) 11,rfl⟩)

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority x86Instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength x86Instructions) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded x86Instructions base s)
    (rights : CodeAuthority x86Instructions base a) (data : Grants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (mainFamily base) a s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨⟨parsed, fits, bound⟩, shape⟩, sequential⟩, rest⟩ := verified
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have access : PermittedAccesses a s i events := ⟨fetch_rights rights pc fits, grants⟩
    have prior := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound parsed
    have seen := observation observed
    have form : LinkedForm i := (supported_form shape).1
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (mainFamily base) a (X86.step i s) ev out) :
        LinkedReplay (mainFamily base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := mainFamily base) (r := ())
        prior fetched form observed access later
    cases tail with
    | nil => simpa only [parentTrace, seen, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := (supported_form shape).2 s prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, seen, Option.getD_some] using attach later


theorem child_call_replay {base : Val} {auth : Authority} (s : Cpu) (off : Nat) (delta : Int)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 delta) = true)
    (code : Crypto.X86_64.FieldReplay.loaded x86Instructions base s)
    (authority : CodeAuthority x86Instructions base auth)
    (decode : decodeAt off = some (callAt off delta))
    (fit : off + 5 ≤ byteLength x86Instructions) (small : off < 2^64)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (mainFamily base) auth s
      [(s.rip,callAt off delta,[⟨true,s.regs.get .rsp-8#64,8⟩])]
      (called base off delta s) := by
  let data : List DataAccess := [⟨true,s.regs.get .rsp-8#64,8⟩]
  have permission : PermittedAccesses auth s (callAt off delta) data := by
    constructor
    · intro p inside
      obtain ⟨j,range,rfl⟩ := inside
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      apply authority.code
      change j < 5 at range
      omega
    · intro a belongs p hit
      obtain rfl := List.mem_singleton.mp belongs
      exact write p hit
  have fetched := fetch_loaded code pc small decode
  have followed := call_effect base off delta s pc live target
  rw [← followed]
  exact LinkedReplay.step (family := mainFamily base) (r := ()) live fetched
    (.directCall _ rfl) rfl permission (.nil _)

#print axioms fragment_replay
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
