import Proofs.BlsAggregate.X86Fragments
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.BlsAggregate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)
open Crypto.BlsAggregate.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

theorem swap_effect (s : Cpu) (live : s.ms = none) :
    X86.step swap s =
      {s with regs := (s.regs.set .r14 (s.regs.get .r15)).set .r15 (s.regs.get .r14),
              rip := s.rip + 3#64} := by
  unfold X86.step
  rw [if_neg (by simp [Cpu.stopped,live])]
  change {s with regs := (s.regs.set .r14 (s.getReg .q .r15)).set .r15 (s.getReg .q .r14),
                 rip := s.rip + 3#64} = _
  simp [Cpu.getReg]

inductive ParentForm (i : Instr) : Prop
  | ordinary (known : LinkedForm i)
  | exchange (same : i = swap)

def observes (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = swap then some [] else localAccesses s i

def parentTrace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (observes s i).getD []) :: parentTrace rest (X86.step i s)

def mainFamily (base : Val) : Family Unit where
  bytes _ := instructions
  address _ := base
  decoder _ := decodeChunk
  form _ := ParentForm
  observes _ := observes
  observes_overlay := by
    intro _ s mem op
    simp only [observes, Crypto.Poly1305.X86_64.localAccesses_overlay]
  memory_effect := by
    intro _ op form s other data live observed reads
    by_cases same : op = swap
    · subst op
      refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
      · rw [swap_effect s live]; rfl
      · rw [swap_effect s live, swap_effect {s with mem := other} live]; rfl
    · cases form with
      | ordinary known =>
        rw [observes, if_neg same] at observed
        exact LinkedForm.memory_effect known s other data live observed reads
      | exchange eq => exact (same eq).elim
  platform := by
    intro _ op form s live
    cases form with
    | ordinary known => exact linked_platform known s live
    | exchange eq => rw [eq, swap_effect s live]; rfl

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength instructions) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (data : DataGrants a ops s)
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
    have seen : observes s i = some events := by
      have different : i ≠ swap := by
        intro e
        subst i
        exact (by decide +kernel : operationChecked swap.op ≠ true) shape
      rw [observes, if_neg different]
      exact observed
    have form : ParentForm i := .ordinary (.localInstruction (operation_checked shape))
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (mainFamily base) a (X86.step i s) ev out) :
        LinkedReplay (mainFamily base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := mainFamily base) (r := ())
        prior fetched form seen access later
    cases tail with
    | nil => simpa only [parentTrace, seen, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := (operation_checked shape).next_pc prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, seen, Option.getD_some] using attach later


theorem child_call_replay {base : Val} {auth : Authority} (s : Cpu) (off : Nat) (delta : Int)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 delta) = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (decode : decodeAt off = some (callAt off delta))
    (fit : off + 5 ≤ byteLength instructions) (small : off < 2^64)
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
    (.ordinary (.directCall _ rfl)) rfl permission (.nil _)


theorem exchange_replay {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 394#64) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base auth) :
    LinkedReplay (mainFamily base) auth s [(s.rip, swap, [])] (X86.step swap s) := by
  have parsed : decodeAt 394 = some swap := by decide +kernel
  have access : PermittedAccesses auth s swap [] :=
    ⟨fetch_rights (off := 394) (i := swap) rights pc (by decide +kernel), by simp⟩
  have fetched := fetch_loaded (off := 394) code pc (by decide) parsed
  exact LinkedReplay.step (family := mainFamily base) (r := ()) live fetched
    (.exchange rfl) rfl access (.nil _)

#print axioms swap_effect
#print axioms fragment_replay
#print axioms child_call_replay
#print axioms exchange_replay

end Crypto.BlsAggregate.X86_64
