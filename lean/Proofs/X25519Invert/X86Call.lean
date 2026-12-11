import Proofs.X25519Invert.X86Program
import X86.Theorems

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (address_delta)
open Crypto.Keccak256 (DecodedBytes decodedBytes fetchBytes instructionAt)
open Crypto.Poly1305.X86_64 (CodeAuthority Replay loaded)
open Crypto.X25519.Mul.Standard.X86_64 (Grants SpanOutside SerialResult answer answer_reference inputA inputB
  native_trace serial_effect stackBase)

abbrev mulProgram := Crypto.X25519.Mul.Standard.X86_64.program
abbrev mulInstructions := Crypto.X25519.Mul.Standard.X86_64.instructions

inductive CallSite
  | square
  | multiply

def CallSite.offset : CallSite → Nat
  | .square => 0x4b
  | .multiply => 0x77

def CallSite.displacement : CallSite → Val
  | .square => 0x90
  | .multiply => 0x64

def CallSite.instruction (site : CallSite) : Instr := ⟨.call (.rel site.displacement), 5⟩

theorem CallSite.opcode (site : CallSite) :
    decodeAt site.offset = some site.instruction := by
  cases site
  · exact decoded_sites.1
  · exact decoded_sites.2.1

theorem CallSite.target (site : CallSite) :
    BitVec.ofNat 64 site.offset + (5#64 + site.displacement) = BitVec.ofNat 64 multiplyOffset := by
  cases site <;> rfl

theorem CallSite.bound (site : CallSite) : site.offset < 2 ^ 64 := by
  cases site <;> decide +kernel

def fetch (base : Val) (s : Cpu) : Option Instr := do
  let op ← decodeAt (s.rip - base).toNat
  decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip op.len)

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

theorem CallSite.fetched (site : CallSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (code : loaded instructions base s) : fetch base s = some site.instruction :=
  fetch_loaded pc site.bound code site.opcode

def CallSite.enter (site : CallSite) (s : Cpu) := step site.instruction s

theorem CallSite.enter_effect (site : CallSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (live : s.ms = none) (canonicalTarget : canonical (base + BitVec.ofNat 64 multiplyOffset) = true) :
    site.enter s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := base + BitVec.ofNat 64 multiplyOffset} := by
  have dest : s.rip + 5#64 + site.displacement = base + BitVec.ofNat 64 multiplyOffset := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, site.target]
  rw [CallSite.enter, CallSite.instruction, step_call_rel _ live (dest.symm ▸ canonicalTarget), dest]
  rfl

theorem CallSite.multiplyReplay (site : CallSite) {base : Val} {s : Cpu} {authority : Crypto.Baseline.Authority}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (code : loaded instructions base s)
    (targetCanonical : canonical (base + BitVec.ofNat 64 multiplyOffset) = true)
    (resumeCanonical : canonical (s.rip + 5#64) = true)
    (mulLoaded : loaded mulInstructions (base + BitVec.ofNat 64 multiplyOffset) (site.enter s))
    (calleeAuthority : CodeAuthority mulInstructions (base + BitVec.ofNat 64 multiplyOffset) authority)
    (grants : Grants authority (site.enter s))
    (leftOutside : SpanOutside ((site.enter s).regs.get .rsi) (stackBase (site.enter s)))
    (rightOutside : SpanOutside ((site.enter s).regs.get .rdi) (stackBase (site.enter s)))
    (linkOutside : ∀ i : Fin 8,
      32 ≤ ((site.enter s).regs.get .rsp + BitVec.ofNat 64 i.val - (site.enter s).regs.get .rdx).toNat) :
    let called := site.enter s
    let result := execute mulProgram called
    fetch base s = some site.instruction ∧
    (∃ events, Replay mulInstructions (base + BitVec.ofNat 64 multiplyOffset) authority
      called mulProgram events result) ∧
    SerialResult called result ∧
    Crypto.X25519.Mul.RepresentsProduct (inputA called).bytes (inputB called).bytes (answer called).bytes ∧
    result.rip = s.rip + 5#64 := by
  have entered := site.enter_effect pc live targetCanonical
  have ready : (site.enter s).ms = none := by rw [entered]; exact live
  have dest : (site.enter s).rip = base + BitVec.ofNat 64 multiplyOffset := by rw [entered]
  have link : (site.enter s).mem.readSize .q ((site.enter s).regs.get .rsp) = s.rip + 5#64 := by
    rw [entered]
    simp only [Regs.get_set_same, readSize_writeSize_q]
  have canonicalReturn := link.symm ▸ resumeCanonical
  have result := serial_effect (site.enter s) ready leftOutside rightOutside canonicalReturn linkOutside
  refine ⟨site.fetched pc code, ?_, result, answer_reference _, result.returns.trans link⟩
  exact native_trace _ dest ready mulLoaded calleeAuthority grants leftOutside rightOutside canonicalReturn linkOutside

open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Add (ofLE_words)
open Crypto.X25519.Mul

theorem product_exact (s : Cpu) :
    ofLE (answer s).bytes = Crypto.X25519.Mul.reduceProduct
      (ofLE (inputA s).bytes * ofLE (inputB s).bytes) := by
  unfold answer
  rw [ofLE_words, finish_scaled_value, product_words_value]
  simp only [ofLE_words]

end Crypto.X25519.Invert.X86_64
