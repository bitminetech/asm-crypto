import Proofs.X25519Invert.ARM64Program
import Proofs.Poly1305.ARM64Linked

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution call_state decodeAt routineImage
  checkStraightLine_permitted)
open Crypto.X25519.Mul.Standard.ARM64 (Operands)
open Crypto.X25519.Mul.Standard.ARM64 (StackRead StackWrite SerialResult scratch inputLeft inputRight
  resultWords result_reference native_trace serial_effect image_decodes)

abbrev image := routineImage instructions
abbrev mulImage := Crypto.X25519.Mul.Standard.ARM64.image
abbrev mulProgram := Crypto.X25519.Mul.Standard.ARM64.program

inductive CallSite
  | square
  | multiply

def CallSite.offset : CallSite → Nat
  | .square => 0x44
  | .multiply => 0x68

def CallSite.displacement : CallSite → BitVec 64
  | .square => 0x7c
  | .multiply => 0x58

def CallSite.instruction (site : CallSite) : Arm64.Instr := .bl site.displacement

theorem CallSite.opcode (site : CallSite) :
    decodeAt image site.offset = some site.instruction := by
  cases site <;> decide +kernel

theorem CallSite.target (site : CallSite) :
    BitVec.ofNat 64 site.offset + site.displacement = BitVec.ofNat 64 multiplyOffset := by
  cases site <;> rfl

theorem CallSite.bound (site : CallSite) : site.offset < 2 ^ 64 := by
  cases site <;> decide +kernel

def CallSite.enter (site : CallSite) (s : Arm64.State) := execute site.instruction s

theorem CallSite.entryPC (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    (site.enter s).pc = base + BitVec.ofNat 64 multiplyOffset := by
  rw [CallSite.enter, CallSite.instruction, call_state]
  change s.pc + site.displacement = _
  rw [pc, BitVec.add_assoc, site.target]

theorem CallSite.link (site : CallSite) (s : Arm64.State) :
    (site.enter s).readReg64 .lr = s.pc + 4 := by
  rw [CallSite.enter, CallSite.instruction, call_state]
  simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

theorem CallSite.memory (site : CallSite) (s : Arm64.State) :
    (site.enter s).mem = s.mem := by
  rw [CallSite.enter, CallSite.instruction, call_state]
  rfl

theorem CallSite.live (site : CallSite) (s : Arm64.State) :
    (site.enter s).status = s.status := by
  rw [CallSite.enter, CallSite.instruction, call_state]
  rfl

theorem CallSite.replay (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (image base) s [site.instruction] [instructionObservation site.instruction s] (site.enter s) := by
  have relative : (s.pc - base).toNat = site.offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt site.bound]
  have declared : (image base).fetch s.pc = some site.instruction := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact site.opcode
  exact .step live declared (loaded_fetch_of_fetch loaded declared) (.nil _ ((site.live s).trans live))

/-- A square or multiply entered by the caller's actual linked BL. The
multiplication replay, field result, and caller-preserved state come from
the existing checked multiplication proof. -/
theorem CallSite.multiplyReplay (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (mulLoaded : (mulImage (base + BitVec.ofNat 64 multiplyOffset)).CodeLoaded s.mem)
    (operands : Operands (site.enter s)) (aligned : (site.enter s).spAligned = true)
    (stack : StackRead (site.enter s).mem (scratch (site.enter s)) ∧
      StackWrite (site.enter s).mem (scratch (site.enter s))) :
    let called := site.enter s
    let result := runDecoded mulProgram called
    Replay (image base) s [site.instruction] [instructionObservation site.instruction s] called ∧
    (∃ events, Replay (mulImage (base + BitVec.ofNat 64 multiplyOffset)) called mulProgram events result) ∧
    SerialResult called result ∧
    Crypto.X25519.Mul.RepresentsProduct (inputLeft called).bytes (inputRight called).bytes
      (resultWords called).bytes ∧
    result.pc = s.pc + 4 := by
  have result := serial_effect (site.enter s) operands aligned stack
  refine ⟨site.replay pc loaded live, ?_, result, result_reference _, result.ret.trans (site.link s)⟩
  apply native_trace (site.entryPC pc) ((site.live s).trans live) _ operands aligned stack
  rwa [site.memory s]

/-- Replay the checked multiplication body under the inversion's enclosing
memory borrow. The actual interleaved CPU and borrowed bytes agree with the
serial multiply result, with no leaf-only restriction on the memory map. -/
theorem CallSite.multiplyScheduled (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (mulLoaded : (mulImage (base + BitVec.ofNat 64 multiplyOffset)).CodeLoaded s.mem)
    (operands : Operands (site.enter s)) (aligned : (site.enter s).spAligned = true)
    (stack : StackRead (site.enter s).mem (scratch (site.enter s)) ∧
      StackWrite (site.enter s).mem (scratch (site.enter s)))
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (permissions : ScopedPermissions scope s.mem) (tick : Nat) :
    let called := site.enter s
    let serial := runDecoded mulProgram called
    ∃ out events, ScheduledExecution (mulImage (base + BitVec.ofNat 64 multiplyOffset)) env tick called events out ∧
      CPUProjection serial = CPUProjection out ∧ SameCellsOn scope.protected serial.mem out.mem ∧
      SerialResult called serial ∧
      Crypto.X25519.Mul.RepresentsProduct (inputLeft called).bytes (inputRight called).bytes
        (resultWords called).bytes := by
  obtain ⟨_, ⟨events, replay⟩, serial, product, _⟩ :=
    site.multiplyReplay pc loaded live mulLoaded operands aligned stack
  have grants : ScopedPermissions scope (site.enter s).mem := by rw [site.memory]; exact permissions
  obtain ⟨out, scheduled, cpu, cells⟩ := replay.scheduled (checkStraightLine_permitted image_decodes)
    env grants tick (site.enter s) rfl (fun _ _ => rfl)
  exact ⟨out, events, scheduled, cpu, cells, serial, product⟩

open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Add (ofLE_words)
open Crypto.X25519.Mul

theorem product_exact (s : Arm64.State) :
    ofLE (resultWords s).bytes = Crypto.X25519.Mul.reduceProduct
      (ofLE (inputLeft s).bytes * ofLE (inputRight s).bytes) := by
  unfold resultWords
  rw [ofLE_words, finish_reduction_value, product_words_value]
  simp only [ofLE_words]

end Crypto.X25519.Invert.ARM64
