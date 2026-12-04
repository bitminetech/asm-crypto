import Proofs.AES128GHASH.X86.Decoding
import X86.Theorems
import Proofs.HMACSHA256.X86Scheduling
import Proofs.Keccak256.InstructionBytes

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess address_delta)
open Crypto.HMACSHA256.X86_64 (LocalInstruction PermittedAccesses)
open Crypto.Keccak256 (CodeLoaded DecodedBytes fetchBytes byteLength decodeSequence decodedBytes instructionAt)
open Crypto.X86_64 (Event MemoryEffect ObservedByte ReadsAgree)

def imageBytes : List (Array UInt8) := x86_64.map Prod.snd

def loaded (base : Val) (s : Cpu) : Prop :=
  CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read p)) base imageBytes

def decodeAt (off : Nat) : Option Instr :=
  instructionAt (decodeSequence x86DecodeGhash Instr.len (byteLength imageBytes) 0 imageBytes) off

def fetch (base : Val) (s : Cpu) : Option Instr := do
  let i ← decodeAt (s.rip - base).toNat
  x86DecodeGhash (fetchBytes (fun p => UInt8.ofBitVec (s.mem.read p)) s.rip i.len)

theorem declared_site {off : Nat} {i : Instr} (parsed : decodeAt off = some i) :
    Nonempty (DecodedBytes x86DecodeGhash Instr.len imageBytes 0 off i) := by
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem fetch_loaded {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (code : loaded base s) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt off = some i) : fetch base s = some i := by
  have relative : (s.rip - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (decodeAt (s.rip - base).toNat).bind
    (fun op => x86DecodeGhash (fetchBytes (fun p => UInt8.ofBitVec (s.mem.read p)) s.rip op.len)) = _
  rw [relative, parsed, Option.bind_some, pc]
  obtain ⟨site⟩ := declared_site parsed
  exact site.fetch_code code

inductive LocalForm (i : Instr) : Prop where
  | common (form : LocalInstruction i)
  | sar (shape : i = ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩)
  | neg (shape : i = ⟨.un .neg .q (.reg .rax), 3⟩)
  | shld (shape : i = ⟨.dshift .shld .q (.reg .r8) .r9 (.imm8 1), 5⟩)
  | shrd (shape : i = ⟨.dshift .shrd .q (.reg .r15) .r14 (.imm8 1), 5⟩)

def accesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .dshift _ .q (.reg _ false) _ (.imm8 _) => some []
  | _ => Crypto.HMACSHA256.X86_64.localAccesses s i

theorem accesses_overlay (s : Cpu) (m : Mem) (i : Instr) :
    accesses {s with mem := m} i = accesses s i := by
  unfold accesses
  split <;> first | rfl | exact Crypto.HMACSHA256.X86_64.localAccesses_overlay s m i

theorem common_accesses {s : Cpu} {i : Instr} (form : LocalInstruction i) :
    accesses s i = Crypto.HMACSHA256.X86_64.localAccesses s i := by
  cases form with
  | scalar shape =>
    obtain ⟨f, same⟩ := shape
    rcases i with ⟨op, len⟩
    change op = f.op at same
    subst op
    cases f <;> rfl
  | call _ h | copy h | clear h | select h => subst i; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem LocalForm.memory_effect {i : Instr} (form : LocalForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (direction : s.flags.df = false)
    (seen : accesses s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | common form =>
    exact Crypto.HMACSHA256.X86_64.local_memory_effect i s m data form live direction
      (common_accesses form ▸ seen) reads
  | sar same | neg same | shld same | shrd same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined, Flags.shiftCount, Size.bits,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Cpu.undefBit, MemoryEffect.apply]

inductive Replay (base : Val) (authority : Authority) : Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {program : List Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (direction : s.flags.df = false)
      (fetched : fetch base s = some i) (form : LocalForm i)
      (seen : accesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : Replay base authority (X86.step i s) program events out) :
      Replay base authority s (i :: program) ((s.rip, i, data) :: events) out

theorem Replay.append {base : Val} {auth : Authority} {s mid out : Cpu}
    {a b : List Instr} {first last : List Event}
    (left : Replay base auth s a first mid) (right : Replay base auth mid b last out) :
    Replay base auth s (a ++ b) (first ++ last) out := by
  induction left with
  | nil => exact right
  | step live direction fetched form seen granted _ ih =>
    exact .step live direction fetched form seen granted (ih right)

#print axioms LocalForm.memory_effect
end AES128GHASH.X86_64
