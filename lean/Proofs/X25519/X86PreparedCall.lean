import Proofs.X25519.X86Calls
import Proofs.X25519.X86FieldImage

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X86_64 (byteView)

def atCall (i : Fin 24) (s : Cpu) := execute (prepare (argumentsAt i)) s

def called (i : Fin 24) (s : Cpu) := entered (atCall i s) i

theorem prepare_geometry (i : Fin 24) :
    prepareOffset i + codeLength (prepare (argumentsAt i)) = callOffset i := by
  have all : ∀ i : Fin 24, prepareOffset i + codeLength (prepare (argumentsAt i)) = callOffset i := by
    decide +kernel
  exact all i

theorem at_call_pc {base : Val} {s : Cpu} (i : Fin 24) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i)) :
    (atCall i s).rip = base + BitVec.ofNat 64 (callOffset i) := by
  have moved := (site_argument_effect i s live).pc
  change (atCall i s).rip = _ at moved
  rw [moved, pc, BitVec.add_assoc, ← BitVec.ofNat_add, prepare_geometry]

structure CallEffect (base : Val) (i : Fin 24) (before : Cpu) : Prop where
  pointers : ∀ index slot, (argumentsAt i).localSlots[index]? = some slot →
    (called i before).regs.get (argumentRegister index) =
      before.regs.get .rsp + BitVec.ofNat 64 slot.offset
  mask : (argumentsAt i).swapMask = true → (called i before).regs.get .rdx = before.regs.get .rbx
  stack : (called i before).regs.get .rsp = before.regs.get .rsp - 8#64
  memory : (called i before).mem = before.mem.writeSize .q (before.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (callOffset i) + 5#64)
  link : (called i before).mem.readSize .q ((called i before).regs.get .rsp) =
    base + BitVec.ofNat 64 (callOffset i) + 5#64
  nativePC : (called i before).rip = calleeAddress base i
  live : (called i before).ms = none
  saved : ∀ r : GPR, r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15] →
    (called i before).regs.get r = before.regs.get r

theorem call_effect {base : Val} {s : Cpu} (i : Fin 24) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (canonicalTarget : canonical (calleeAddress base i) = true) : CallEffect base i s := by
  let a := atCall i s
  have atPC := at_call_pc i live pc
  have prep : ArgumentEffect (argumentsAt i) s a := site_argument_effect i s live
  have enter : called i s = _ := call_step i atPC prep.live canonicalTarget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro index slot well
    have pointer : argumentRegister index ≠ .rsp := by
      by_cases zero : index = 0 <;> by_cases one : index = 1 <;> simp [argumentRegister, zero, one]
    rw [enter, Regs.get_set_ne _ _ _ _ (Ne.symm pointer)]
    exact prep.pointers index slot well
  · intro swap
    rw [enter, Regs.get_set_ne _ _ _ _ (by decide)]
    exact prep.mask swap
  · rw [enter, Regs.get_set_same, prep.stack]
  · rw [enter, prep.memory, prep.stack, atPC]
  · exact (call_return_word i atPC prep.live canonicalTarget).trans (congrArg (· + 5#64) atPC)
  · rw [enter]
  · rw [enter]; exact prep.live
  · intro r hr
    have free : r ≠ .rsp ∧ r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx := by cases r <;> simp_all
    rw [enter, Regs.get_set_ne _ _ _ _ (Ne.symm free.1)]
    exact prepared_keeps (arguments_shape i) s live r free.2.1 free.2.2.1 free.2.2.2

theorem CallEffect.field_inputs {base : Val} {i : Fin 24} {s : Cpu} (effect : CallEffect base i s)
    (n : Nat) (slot : Slot) (atSlot : (argumentsAt i).localSlots[n]? = some slot) :
    (Crypto.X25519.Add.X86_64.memoryWords (called i s) ((called i s).regs.get (argumentRegister n))).bytes =
      fieldImage s slot := by
  rw [words_byteView, effect.pointers n slot atSlot, effect.memory]
  have fields := congrFun (call_word_outside s.mem (s.regs.get .rsp)
    (base + BitVec.ofNat 64 (callOffset i) + 5#64)) slot
  exact fields

end Crypto.X25519.Ladder.X86_64
