import Proofs.KzgFk20.X86Fragments
namespace Crypto.Kzg.Fk20.X86_64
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
open Crypto.Kzg.Fk20.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

open Crypto.X86_64 (platformState MemoryEffect)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.Poly1305.X86_64 (LocalForm)

def accessList (s : Cpu) (i : Instr) :=
  if i = negateCount then some [] else localAccesses s i

theorem observation {s : Cpu} {i : Instr} {ev : List DataAccess}
    (h : accessList s i = some ev) : (observes s i).getD [] = ev := by
  rw [observes_eq]
  unfold accessList at h
  split at h
  · subst i
    cases Option.some.inj h
    rfl
  · rw [h];rfl

def Grants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, accessList s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ Grants access tail (step i s)

def Form (i : Instr) : Prop := LinkedForm i ∨ i = negateCount

def mainFamily (adx : Bool) (base : Val) : Family Unit where
  bytes _ := instructions adx
  address _ := base
  decoder _ := decodeChunk
  form _ := Form
  observes _ := accessList
  observes_overlay := by
    intro r s m i
    unfold accessList
    rw [Crypto.Poly1305.X86_64.localAccesses_overlay]
  memory_effect := by
    intro r i form s other data live observed reads
    unfold accessList at observed
    split at observed
    · subst i
      refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp (config := {decide := true}) [negateCount, step_neg_reg, Live, live, Operand.locked, Cpu.readOperand,
          Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
          MemoryEffect.apply]
    · exact LinkedForm.memory_effect (Or.resolve_right form (by assumption)) s other data live observed reads
  platform := by
    intro r i form s live
    rcases form with reg|rfl
    · exact linked_platform reg s live
    · simp (config := {decide := true}) [negateCount, step_neg_reg, Live, live, Operand.locked, Cpu.getReg,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
        platformState, Flags.neg, Flags.fromResult]

theorem supported_form {i : Instr} (check : supported i = true) :
    Form i ∧ ∀ s : Cpu, s.ms = none → (step i s).ms = none → Crypto.X86_64.linear i = true →
      (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  have basic (instr : Instr) (h : LocalForm instr) : Form instr ∧
      ∀ s : Cpu, s.ms = none → (step instr s).ms = none → Crypto.X86_64.linear instr = true →
        (step instr s).rip = s.rip + BitVec.ofNat 64 instr.len :=
    ⟨.inl (.localInstruction h),fun _ => h.next_pc⟩
  simp only [supported,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with (((reg | rfl) | rfl) | rfl) | rfl
  · exact basic _ (operation_checked reg)
  · exact basic _ (.scalar ⟨.shl .q (.reg .rdx) 11,rfl⟩)
  · exact basic _ (.scalar ⟨.shl .q (.reg .rcx) 6,rfl⟩)
  · exact basic _ (.scalar ⟨.shl .q (.reg .rcx) 5,rfl⟩)
  · refine ⟨.inr rfl,?_⟩
    intro s live after lin
    simp (config := {decide := true}) [negateCount, step_neg_reg, Live, live, Operand.locked, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

variable {adx : Bool}

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority (instructions adx) base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength (instructions adx)) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment adx off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded (instructions adx) base s)
    (rights : CodeAuthority (instructions adx) base a) (data : Grants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (mainFamily adx base) a s (parentTrace ops s) (execute ops s) := by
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
    have form : Form i := (supported_form shape).1
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (mainFamily adx base) a (X86.step i s) ev out) :
        LinkedReplay (mainFamily adx base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := mainFamily adx base) (r := ())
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
    (code : Crypto.X86_64.FieldReplay.loaded (instructions adx) base s)
    (authority : CodeAuthority (instructions adx) base auth)
    (decode : decodeAt adx off = some (callAt off delta))
    (fit : off + 5 ≤ byteLength (instructions adx)) (small : off < 2^64)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (mainFamily adx base) auth s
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
  exact LinkedReplay.step (family := mainFamily adx base) (r := ()) live fetched
    (.inl (.directCall _ rfl)) rfl permission (.nil _)

#print axioms fragment_replay
end Crypto.Kzg.Fk20.X86_64
