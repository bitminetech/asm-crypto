import Proofs.X25519.X86ArgumentEffect
import X86.Theorems

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.Keccak256 (DecodedBytes decodedBytes fetchBytes instructionAt)
open Crypto.ARM64.Imported (address_delta)
open Crypto.Poly1305.X86_64 (loaded)

def fetch (base : Val) (s : Cpu) : Option Instr := do
  let op ← decodeAt (s.rip - base).toNat
  decodeChunk (fetchBytes (fun address => UInt8.ofBitVec (s.mem.read address)) s.rip op.len)

theorem decoded_bytes {off : Nat} {i : Instr} (found : decodeAt off = some i) :
    Nonempty (DecodedBytes decodeChunk Instr.len instructions 0 off i) := by
  unfold decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have shape : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have member := List.mem_of_find?_eq_some picked
  rw [shape] at member
  exact decodedBytes scanned member

theorem fetch_loaded {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (code : loaded instructions base s) (parsed : decodeAt off = some i) : fetch base s = some i := by
  have relative : (s.rip - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch
  rw [relative, parsed]
  change decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip i.len) = _
  rw [pc]
  obtain ⟨range⟩ := decoded_bytes parsed
  exact range.fetch_code code

def calleeAddress (base : Val) (i : Fin 24) : Val :=
  base + BitVec.ofNat 64 (routineOffset (argumentsAt i).routine)

def entered (s : Cpu) (i : Fin 24) : Cpu := step (callOp i) s

theorem call_fetch {base : Val} {s : Cpu} (i : Fin 24)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset i)) (code : loaded instructions base s) :
    fetch base s = some (callOp i) := by
  have checked := exact_arguments i
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at checked
  have fit : ∀ i : Fin 24, callOffset i < 2 ^ 64 := by decide +kernel
  exact fetch_loaded pc (fit i) code checked.2

theorem call_step {base : Val} {s : Cpu} (i : Fin 24)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset i))
    (live : s.ms = none) (target : canonical (calleeAddress base i) = true) :
    entered s i = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := calleeAddress base i} := by
  have reached : s.rip + 5#64 + disp i = calleeAddress base i := by
    rw [pc]
    exact call_address base i
  rw [entered, callOp, step_call_rel _ live (reached.symm ▸ target), reached]
  rfl

theorem call_return_word {base : Val} {s : Cpu} (i : Fin 24)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset i))
    (live : s.ms = none) (target : canonical (calleeAddress base i) = true) :
    (entered s i).mem.readSize .q ((entered s i).regs.get .rsp) = s.rip + 5#64 := by
  rw [call_step i pc live target]
  simp only [Regs.get_set_same, readSize_writeSize_q]

end Crypto.X25519.Ladder.X86_64
