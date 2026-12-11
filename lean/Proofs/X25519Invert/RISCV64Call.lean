import Proofs.X25519Invert.RISCV64Program
import Proofs.X25519MulStandard.RISCV64Native

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (aesCall)
open Crypto.Poly1305.RISCV64 (CodeGrants Replay loaded execute)
open Crypto.X25519.Mul.Standard.RISCV64 (Grants SerialResult answer answer_reference inputA inputB native_trace serial_effect)

abbrev mulProgram := Crypto.X25519.Mul.Standard.RISCV64.program
abbrev mulInstructions := Crypto.X25519.Mul.Standard.RISCV64.instructions

inductive CallSite
  | square
  | multiply

def CallSite.offset : CallSite → Nat
  | .square => 0x34
  | .multiply => 0x5e

def CallSite.displacement : CallSite → Addr
  | .square => 0x7c
  | .multiply => 0x52

def CallSite.op (site : CallSite) : Op := .core (aesCall site.displacement)

theorem CallSite.decoded (site : CallSite) : decodeAt site.offset = some site.op := by
  cases site
  · exact decoded_sites.1
  · exact decoded_sites.2.1

theorem CallSite.target (site : CallSite) :
    BitVec.ofNat 64 site.offset + site.displacement = BitVec.ofNat 64 multiplyOffset := by
  cases site <;> rfl

def CallSite.enter (site : CallSite) (cpu : CPU) : CPU := site.op.step cpu

theorem CallSite.effect (site : CallSite) (s : CPU) :
    site.enter s = {(s.put 1#5 (s.pc + 4#64)) with pc := s.pc + site.displacement} := rfl

theorem CallSite.multiplyReplay (site : CallSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (mulLoaded : loaded mulInstructions (base + BitVec.ofNat 64 multiplyOffset) (site.enter s))
    (codeGrants : CodeGrants mulInstructions (base + BitVec.ofNat 64 multiplyOffset) (site.enter s))
    (resources : Grants (site.enter s)) :
    let called := site.enter s
    let result := execute mulProgram called
    decodeAt site.offset = some site.op ∧
    (∃ events, Replay mulInstructions (base + BitVec.ofNat 64 multiplyOffset)
      called mulProgram events result) ∧
    SerialResult called result ∧
    Crypto.X25519.Mul.RepresentsProduct (inputA called).bytes (inputB called).bytes (answer called).bytes ∧
    result.pc = (s.pc + 4#64) &&& ~~~1#64 := by
  have dst : (site.enter s).pc = base + BitVec.ofNat 64 multiplyOffset := by
    rw [site.effect]
    change s.pc + site.displacement = _
    rw [pc, BitVec.add_assoc, site.target]
  have link : (site.enter s).reg 1#5 = s.pc + 4#64 := by
    rw [site.effect]
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have effect := serial_effect (site.enter s)
  exact ⟨site.decoded, native_trace _ dst mulLoaded codeGrants resources, effect,
    answer_reference _, effect.ret.trans (congrArg (· &&& ~~~1#64) link)⟩

open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Add (ofLE_words)
open Crypto.X25519.Mul

theorem product_exact (s : CPU) :
    ofLE (answer s).bytes = Crypto.X25519.Mul.reduceProduct
      (ofLE (inputA s).bytes * ofLE (inputB s).bytes) := by
  unfold answer
  rw [ofLE_words, finish_scaled_value, product_words_value]
  simp only [ofLE_words]

end Crypto.X25519.Invert.RISCV64
