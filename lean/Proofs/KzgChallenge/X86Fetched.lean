import Proofs.KzgChallenge.X86Setup
import Proofs.X86_64.LinkedExecution

set_option autoImplicit false

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf MemoryEffect ObservedByte ReadsAgree platformState scalar_platform_frame)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses localAccesses_overlay PermittedAccesses copyByte)
open Crypto.Keccak256 (byteLength)

def chunkWidths : List Nat :=
  [1, 1, 2, 2, 2, 2, 4, 7, 6, 3, 3, 3, 4, 8, 8, 8, 7, 4, 7, 4, 8, 10, 4, 4, 3, 5,
    2, 3, 5, 2, 3, 7, 5, 3, 7, 5, 2, 5, 4, 2, 2, 2, 2, 1, 1, 1]

private def splitCode (m : Array UInt8) : Nat → List Nat → List (Array UInt8)
  | _, [] => []
  | off, width :: remaining => m.extract off (off + width) :: splitCode m (off + width) remaining

def chunks (image : Image) : List (Array UInt8) := splitCode image.linked.code.data 0 chunkWidths

theorem chunks_match (image : Image) :
    (chunks image).foldl (· ++ ·) #[] = image.linked.code.data := by
  cases image <;> decide +kernel

def decodeChunk (bytes : Array UInt8) : Option Instr := Crypto.HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ 0

inductive Form : Instr → Prop
  | scalar {op : Instr} (legal : ScalarLeaf op) : Form op
  | direct (disp : Val) : Form ⟨.call (.rel disp), 5⟩
  | copy : Form copyByte

private theorem Form.platform {i : Instr} (form : Form i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar legal => exact scalar_platform_frame _ s legal
  | direct d =>
    simp [X86.step, Cpu.stopped, live, platformState, Cpu.halt, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem]
    split <;> simp_all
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
  | copy => exact repeat_memory_effect s other data live obs reads

def family (image : Image) (base : Val) : Family Unit where
  bytes := fun _ => chunks image
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => Form
  observes := fun _ => localAccesses
  observes_overlay := fun _ => localAccesses_overlay
  memory_effect := Form.memory
  platform := Form.platform

theorem fetched_step {image : Image} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    {authority : Authority} {accesses : List DataAccess}
    (site : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks image) off = some i)
    (pc : s.rip = base + BitVec.ofNat 64 off) (small : off < 2 ^ 64) (code : loaded (chunks image) base s)
    (live : s.ms = none) (known : Form i) (data : localAccesses s i = some accesses)
    (allowed : PermittedAccesses authority s i accesses) :
    LinkedReplay (family image base) authority s [(s.rip, i, accesses)] (step i s) :=
  .step (r := ()) live (fetch_loaded code pc small site) known data allowed (.nil _)

end Crypto.Kzg.Challenge.X86_64
