import Proofs.BlsXmd.X86Code
import Proofs.KzgChallenge.X86Fetched
import Proofs.Poly1305.X86Fragments
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (ScalarLeaf MemoryEffect ObservedByte ReadsAgree scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (localAccesses_overlay)
open Crypto.Kzg.Challenge.X86_64 (repeat_platform repeat_memory_effect)
open Crypto.HMACSHA256 (Routine)

inductive Section where
  | worker (image : Image)
  | wrapper
  deriving DecidableEq

def Section.code : Section → Routine
  | .worker i => routine i
  | .wrapper => outer

def widths : Section → List Nat
  | .worker _ => [1, 1, 2, 2, 2, 2, 4, 3, 3, 4, 4, 8, 4, 4, 3, 4, 7, 2, 7, 7, 5, 2, 3, 3, 2, 4, 7, 4, 3, 8, 4, 4, 5, 6, 2, 4, 3, 3, 2, 5, 4, 3, 7, 2, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 2, 3, 3, 2, 4, 4, 4, 4, 3, 2, 7, 3, 3, 7, 4, 3, 8, 4, 4, 5, 4, 7, 3, 3, 4, 4, 3, 3, 4, 4, 3, 3, 4, 4, 3, 3, 4, 4, 8, 9, 7, 4, 2, 4, 4, 3, 2, 7, 3, 3, 7, 4, 3, 8, 4, 4, 5, 3, 5, 5, 3, 4, 5, 3, 4, 5, 2, 5, 2, 5, 4, 4, 7, 4, 4, 7, 4, 4, 7, 4, 4, 7, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1]
  | .wrapper => [1, 1, 2, 2, 2, 2, 4, 3, 7, 2, 4, 4, 2, 6, 2, 3, 2, 4, 3, 2, 5, 4, 2, 2, 2, 2, 1, 1, 1, 5, 4, 2, 2, 2, 2, 1, 1, 1, 5, 4, 2, 2, 2, 2, 1, 1, 1]

private def splitCode (m : Array UInt8) : Nat → List Nat → List (Array UInt8)
  | _, [] => []
  | off, width :: remaining => m.extract off (off + width) :: splitCode m (off + width) remaining

def chunks (part : Section) : List (Array UInt8) := splitCode part.code.image 0 (widths part)

private theorem split_bytes (m : Array UInt8) (n : Nat) (ws : List Nat) :
    (splitCode m n ws).flatMap Array.toList = (m.extract n (n + ws.sum)).toList := by
  induction ws generalizing n with
  | nil => simp [splitCode]
  | cons w rest ih =>
    simp only [splitCode, List.flatMap_cons, ih, ← Array.toList_append, Array.extract_append_extract,
      Nat.min_eq_left (Nat.le_add_right _ _), Nat.max_eq_right (show n + w ≤ n + (w + rest.sum) by omega),
      List.sum_cons, Nat.add_assoc]

theorem chunks_match (part : Section) :
    (chunks part).flatMap Array.toList = part.code.image.toList ∧
    byteLength (chunks part) = part.code.image.size := by
  have len : (widths part).sum = part.code.image.size := by
    cases part with
    | worker i => cases i <;> decide +kernel
    | wrapper => decide +kernel
  simp only [chunks, byteLength, split_bytes, len, Nat.zero_add, Array.extract_size,
    Array.length_toList, and_self]

def decodeChunk (bytes : Array UInt8) : Option Instr := decodeAt ⟨0, bytes⟩ 0

def selectCount : Instr := ⟨.cmov .a .q .rcx (.reg .rax), 4⟩

inductive Form : Instr → Prop
  | scalar {op : Instr} (legal : ScalarLeaf op) : Form op
  | direct (disp : Val) : Form ⟨.call (.rel disp), 5⟩
  | copy : Form copyByte
  | select : Form selectCount

private theorem Form.platform {i : Instr} (form : Form i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar legal => exact scalar_platform_frame _ s legal
  | direct d =>
    simp [X86.step, Cpu.stopped, live, platformState, Cpu.halt, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem]
    split <;> simp_all
  | select => simp [selectCount, X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, platformState]
  | copy => exact repeat_platform s live

private theorem Form.memory {i : Instr} (form : Form i) (s : Cpu) (other : Mem) (data : List DataAccess)
    (live : s.ms = none) (obs : localAccesses s i = some data) (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | scalar legal =>
    rw [Crypto.HMACSHA256.X86_64.scalar_accesses legal] at obs
    exact Crypto.X86_64.scalar_memory_effect _ s other data legal obs reads
  | direct d =>
    by_cases can : canonical (s.rip + 5#64 + d) = true
    · rw [Crypto.HMACSHA256.X86_64.direct_call _ _ live can,
        Crypto.HMACSHA256.X86_64.direct_call (s := {s with mem := other}) _ live can]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at obs
      obtain rfl := Option.some.inj obs
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, can, MemoryEffect.apply]
  | select =>
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [selectCount, X86.step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand,
        Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | copy => exact repeat_memory_effect s other data live obs reads

def family (part : Section) (base : Val) : Family Unit where
  bytes := fun _ => chunks part
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => Form
  observes := fun _ => localAccesses
  observes_overlay := fun _ => localAccesses_overlay
  memory_effect := Form.memory
  platform := Form.platform

theorem fetched_step {part : Section} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    {authority : Authority} {accesses : List DataAccess}
    (site : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks part) off = some i)
    (pc : s.rip = base + BitVec.ofNat 64 off) (small : off < 2 ^ 64) (code : loaded (chunks part) base s)
    (live : s.ms = none) (known : Form i) (data : localAccesses s i = some accesses)
    (allowed : PermittedAccesses authority s i accesses) :
    LinkedReplay (family part base) authority s [(s.rip, i, accesses)] (step i s) :=
  .step (r := ()) live (fetch_loaded code pc small site) known data allowed (.nil _)

#print axioms chunks_match
#print axioms fetched_step

end Crypto.BlsXmd.X86_64
