import Proofs.BlsG1Neg.X86Prefix
import Proofs.BlsG1Neg.X86Fragments

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append)

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (localAccesses s i).getD []) :: observations tail (step i s)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change _ :: observations (tail ++ b) (step i s) = _
    rw [ih]
    rfl

theorem replay_observes {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base : Val} {authority : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder image base authority s ops events out) : events = observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ observed _ _ ih => rw [observations, observed, ih]; rfl

def copyEvents (pc src dst : Val) : List Event :=
  [(pc, loadWord .rax .rcx 0 3, [⟨false, src, 8⟩]),
   (pc + 3#64, saveWord .rdx 0 .rax 3, [⟨true, dst, 8⟩]),
   (pc + 6#64, address .rcx .rcx 8 4, []),
   (pc + 10#64, address .rdx .rdx 8 4, [])]

theorem copy_word_events (s : Cpu) (live : s.ms = none) :
    observations copyWord s = copyEvents s.rip (s.regs.get .rcx) (s.regs.get .rdx) := by
  simp only [copyWord, observations]
  rw [read_word _ live, store_word _ (by exact live), address_effect _ .rcx .rcx 8 4 (by exact live)]
  simp (config := {decide := true}) [copyEvents, Regs.get_set_ne, loadWord, saveWord, address,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, BitVec.add_assoc]

def copyEventsSeries (pc src dst : Val) : Nat → List Event
  | 0 => []
  | n + 1 => copyEvents pc src dst ++ copyEventsSeries (pc + 14#64) (src + 8#64) (dst + 8#64) n

theorem copy_sequence_events (n : Nat) (s : Cpu) (live : s.ms = none) :
    observations (copySequence n) s = copyEventsSeries s.rip (s.regs.get .rcx) (s.regs.get .rdx) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := copyWordState s
    obtain ⟨source, target, pc, still, _⟩ := copy_word_public s
    rw [show copySequence (n + 1) = copyWord ++ copySequence n by simp [copySequence, List.replicate_succ],
      observations_append, copy_word_events _ live, copy_word_effect _ live,
      ih next (still.trans live), source, target, pc]
    rfl

theorem coordinate_events (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    observations (copyCoordinate off width) s =
      [(s.rip, address .rcx .rbx off width, []),
       (s.rip + BitVec.ofNat 64 width, address .rdx .rbp off 4, [])] ++
        copyEventsSeries (s.rip + BitVec.ofNat 64 width + 4#64)
          (s.regs.get .rbx + off) (s.regs.get .rbp + off) 6 := by
  rw [copyCoordinate, observations_append, copy_start_effect _ _ _ live]
  change _ ++ observations (copySequence 6) (startCopy s off width) = _
  rw [copy_sequence_events _ _ (show (startCopy s off width).ms = none from live)]
  simp only [observations, address_effect _ .rcx .rbx off width live]
  simp (config := {decide := true}) [startCopy, Regs.get_set_ne, Regs.get_set_same,
    address, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses]

theorem grants_from_observations (ops : List Instr) (authority : Authority) (s : Cpu)
    (accesses : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
      (if a.write then authority.writable p else authority.readable p))
    (supported : ∀ i ∈ ops, ∀ state, (localAccesses state i).isSome = true) :
    DataGrants authority ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨as, observed⟩ := Option.isSome_iff_exists.mp (supported i List.mem_cons_self s)
    refine ⟨⟨as, observed, ?_⟩, ih _ ?_ ?_⟩
    · intro a seen p hit
      exact accesses _ List.mem_cons_self a (by simpa only [observed, Option.getD_some] using seen) p hit
    · intro e hit
      exact accesses e (List.mem_cons_of_mem _ hit)
    · exact fun op hit => supported op (List.mem_cons_of_mem _ hit)

end Crypto.BlsG1Neg.X86_64
