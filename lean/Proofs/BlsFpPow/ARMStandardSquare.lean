import Proofs.BlsFpPow.ARMStandardValues
import Proofs.BlsFpPow.ARMStandardMemory

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput stagedCode)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (sibling_disjoint)
open EthLib.Cryptography.Bls (Fp)

inductive SquareSite where
  | first | second | third | fourth

def SquareSite.call : SquareSite → MulSite
  | .first => .square1
  | .second => .square2
  | .third => .square3
  | .fourth => .square4

def SquareSite.offset (site : SquareSite) : Nat := site.call.offset - 12

def SquareSite.args : SquareSite → List Instr
  | .first | .third => squareToScratch
  | .second | .fourth => squareToAccumulator

def SquareSite.source : SquareSite → Slot
  | .first | .third => 0
  | .second | .fourth => 1

def SquareSite.destination : SquareSite → Slot
  | .first | .third => 1
  | .second | .fourth => 0

theorem SquareSite.fetched (site : SquareSite) : Checked site.offset site.args := by
  cases site <;> decide +kernel

theorem SquareSite.separate {base : Word} (c : Invocation base) (site : SquareSite) :
    (slot c.cpu site.destination).Disjoint (slot c.cpu site.source) := by
  cases site with
  | first | third => exact sibling_disjoint (slot_separated c (by decide : (0 : Slot).val < (1 : Slot).val))
  | second | fourth => exact slot_separated c (by decide : (0 : Slot).val < (1 : Slot).val)

theorem SquareSite.arguments (site : SquareSite) (s : State) :
    Args s (runDecoded site.args s)
      (s.sp + BitVec.ofNat 64 (48 * site.source.val))
      (s.sp + BitVec.ofNat 64 (48 * site.source.val))
      (s.sp + BitVec.ofNat 64 (48 * site.destination.val)) := by
  cases site with
  | first | third => simpa [SquareSite.args, SquareSite.source, SquareSite.destination] using square_to_scratch s
  | second | fourth => simpa [SquareSite.args, SquareSite.source, SquareSite.destination] using square_to_accumulator s


open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def keepSquare (r : Nat) : Bool := decide (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23)

theorem SquareSite.args_frame (site : SquareSite) (s : State) :
    RegisterFrame keepSquare s (runDecoded site.args s) := by
  cases site <;> exact decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem square_step_value {base : Word} (c : Invocation base) (site : SquareSite) {s : State}
    (work : WorkingMemory c s) (live : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (value : (readWords s.mem (slot c.cpu site.source).base).value = powerValue a n) :
    ∃ out events,
      LinkedExecution (imageAt base) s events out ∧
      (readWords out.mem (slot c.cpu site.destination).base).value = powerValue a (n + n) ∧
      (∀ j, (slot c.cpu site.destination).Disjoint (slot c.cpu j) →
        readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 16#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧
      WorkingMemory c out ∧ (imageAt base .wrapper).CodeLoaded out.mem ∧
      (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 := by
  let prepared := runDecoded site.args s
  have args := site.arguments s
  have livePrepared : prepared.status = .Running := args.live.trans live
  have memory : prepared.mem = s.mem := args.memory
  have stack : prepared.sp = s.sp := args.stack
  have prepWork : WorkingMemory c prepared := work.move memory stack
  have src : s.sp + BitVec.ofNat 64 (48 * site.source.val) = (slot c.cpu site.source).base := by
    rw [slot_base, work.stack]
  have dst : s.sp + BitVec.ofNat 64 (48 * site.destination.val) = (slot c.cpu site.destination).base := by
    rw [slot_base, work.stack]
  have reduced : (tableInput prepared.mem (slot c.cpu site.source).base).value < Crypto.BlsFpNeg.modulus := by
    rw [memory]
    change (readWords s.mem (slot c.cpu site.source).base).value < _
    rw [value]
    exact (Fp.powNat a n).lt
  have ready : SlotOperation c prepared site.destination site.source site.source :=
    ⟨prepWork, args.output.trans dst, args.first.trans src, args.second.trans src,
      reduced, site.separate c, site.separate c⟩
  have preparedPC : prepared.pc = base + BitVec.ofNat 64 site.call.offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  obtain ⟨_, _, prep⟩ := wrapper_fragment site.fetched pc wrapper livePrepared
  obtain ⟨result, events, resultFacts, walk⟩ :=
    execute_product c site.call ready preparedPC (prep.keeps_code wrapper) (prep.keeps_code product) livePrepared
  have resultValue := resultFacts.power a n n (by rw [memory]; exact value) (by rw [memory]; exact value)
  have whole := prep.append walk
  have saved := site.args_frame s
  refine ⟨_, _, whole, resultValue, ?_, ?_, ?_, resultFacts.active, ?_,
    whole.keeps_code wrapper, whole.keeps_code product, ?_, ?_, ?_, ?_, ?_⟩
  · intro j separate
    rw [resultFacts.other j separate, memory]
  · rw [resultFacts.returnPC, args.pc, BitVec.add_assoc]
    rfl
  · exact resultFacts.stack.trans stack
  · refine ⟨resultFacts.stack.trans (stack.trans work.stack), resultFacts.held, ?_, ?_, resultFacts.saved⟩
    · intro addr size readable
      exact linked_keeps_read whole addr size (work.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write whole addr size).trans (work.writable addr size)
  · exact resultFacts.destination.trans (saved.regs 19#5 (by decide))
  · exact resultFacts.exponent.trans (saved.regs 20#5 (by decide))
  · exact resultFacts.index.trans (saved.regs 21#5 (by decide))
  · exact resultFacts.digit.trans (saved.regs 22#5 (by decide))
  · exact resultFacts.cursor.trans (saved.regs 23#5 (by decide))

end Crypto.BlsFpPow.ARM64.Standard
