import Proofs.X25519.CallArguments
import Proofs.X25519.LinkedLayout

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)

def argumentRegister (index : Nat) : GPR :=
  if index = 0 then .rdi else if index = 1 then .rsi else .rdx

def loadAddress (index : Nat) (slot : Slot) : Instr :=
  ⟨.lea .q (argumentRegister index) {base := some .rsp, disp := BitVec.ofNat 64 slot.offset},
    if slot.offset < 128 then 5 else 8⟩

def setupMask : Instr := ⟨.mov .q (.reg .rdx) (.reg .rbx), 3⟩

def prepare (a : Arguments) : List Instr :=
  let addresses := a.localSlots.zipIdx.map (fun (slot, i) => loadAddress i slot)
  let ordered := if a.localSlots.length = 2 ∧ a.routine = .mulA24 then addresses.reverse else addresses
  ordered ++ if a.swapMask then [setupMask] else []

private theorem site_count : callSites.length = 24 := by decide +kernel

def callOffset (site : Fin 24) : Nat := (callSites[site.val]'(by simpa only [site_count] using site.isLt)).1

def codeLength (code : List Instr) : Nat := (code.map Instr.len).sum

def prepareOffset (site : Fin 24) : Nat := callOffset site - codeLength (prepare (argumentsAt site))

def disp (i : Fin 24) : Val :=
  BitVec.ofNat 64 (routineOffset (argumentsAt i).routine) - BitVec.ofNat 64 (callOffset i + 5)

def callOp (i : Fin 24) : Instr := ⟨.call (.rel (disp i)), 5⟩

def checkSetup : Nat → List Instr → Bool
  | _, [] => true
  | pos, op :: rest => decide (decodeAt pos = some op) && checkSetup (pos + op.len) rest

def validate (i : Fin 24) : Bool :=
  checkSetup (prepareOffset i) (prepare (argumentsAt i)) && decide (decodeAt (callOffset i) = some (callOp i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 26000000 in
theorem exact_arguments (i : Fin 24) : validate i = true := by
  have checked : ∀ i : Fin 24, validate i = true := by decide +kernel
  exact checked i

theorem call_address (base : Val) (i : Fin 24) :
    base + BitVec.ofNat 64 (callOffset i) + 5#64 + disp i =
      base + BitVec.ofNat 64 (routineOffset (argumentsAt i).routine) := by
  rw [BitVec.add_assoc base, ← BitVec.ofNat_add, BitVec.add_assoc, disp]
  set offset := BitVec.ofNat 64 (callOffset i + 5)
  set target := BitVec.ofNat 64 (routineOffset (argumentsAt i).routine)
  have adjust : offset + (target - offset) = target :=
    calc
      _ = target + offset - offset := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
        ac_rfl
      _ = target := BitVec.add_sub_cancel target offset
  rw [adjust]

end Crypto.X25519.Ladder.X86_64
