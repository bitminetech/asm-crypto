import Models.BlsKeyValidateImage
import Proofs.BlsKeyValidatePoint.X86Linked
import Proofs.BlsG1InSubgroup.NativeLayout
import Proofs.Poly1305.X86CallerFrame

set_option maxRecDepth 15000
set_option maxHeartbeats 5500000

namespace Crypto.BlsKeyValidate.X86_64

open X86
open Crypto.BlsKeyValidate.Image
open Crypto.Keccak256 (decodeSequence instructionAt)
open Crypto.X86_64.Linked (Family LinkedReplay sumFamily)
open Crypto.Poly1305.X86_64 (callerEnter move leaWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (BlsKeyValidatePoint.X86_64.decodeChunk bytes).orElse
    fun _ => BlsG1InSubgroup.X86_64.decodeChunk bytes

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

def wrapperInstruction (adx : Bool) (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len 66 0 (bytes adx)) offset

def wrapperFlow (adx : Bool) (offset : Nat) := do
  let i ← wrapperInstruction adx offset
  let flow ← Crypto.AES128CTR.X86_64.flow offset i
  pure (i.len, flow)

def capture : List Instr := callerEnter 152#64 7 ++ [move .rbp .rsi, leaWord .rsi .rsp 0 4]

def pointCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (-477))), 5⟩

def setStatus : Instr := ⟨.setcc .e (.reg .rax), 3⟩

def publish : List Instr :=
  [⟨.bin .cmp .q (.reg .rax) (.imm 0),4⟩, setStatus,
   ⟨.movx .zero .d .b .rax (.reg .rax),3⟩,
   ⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax),4⟩,
   ⟨.mov .d (.reg .rax) (.imm 0),5⟩]

def finish : List Instr := publish ++ returnCode 152#64 7

theorem wrapper_layout (adx : Bool) :
    BlsG1Decode.checkedLayout (wrapperFlow adx) 66 [(24, -448)] [65] = true := by
  cases adx <;> decide +kernel

theorem fragments (adx : Bool) :
    ([0, 1, 2, 4, 6, 8, 10, 17, 20].map (wrapperInstruction adx) = capture.map some) ∧
    wrapperInstruction adx 24 = some pointCall ∧
    ([29, 33, 36, 39, 43, 48, 55, 57, 59, 61, 63, 64, 65].map
      (wrapperInstruction adx) = finish.map some) := by
  cases adx <;> decide +kernel

def pointBase (base : Val) : Val := base + BitVec.ofInt 64 x86PointDelta

private def inner (base : Val) := BlsG1Uncompress.X86_64.wrapperFamily base

def wrapperObserve (s : Cpu) (i : Instr) :=
  if i = setStatus then some [] else BlsFpNeg.X86_64.localAccesses s i

theorem wrapper_observe_some {s : Cpu} {i : Instr} {data}
    (observed : BlsFpNeg.X86_64.localAccesses s i = some data) :
    wrapperObserve s i = some data := by
  by_cases same : i = setStatus
  · subst i
    have impossible : none = some data := observed
    cases impossible
  · simpa [wrapperObserve, same] using observed

def wrapperFamily (adx : Bool) (base : Val) : Family Unit :=
  { inner base with
    bytes := fun _ => bytes adx
    decoder := fun _ => decodeChunk
    form := fun r i => (inner base).form r i ∨ i = setStatus
    observes := fun _ => wrapperObserve
    observes_overlay := fun _ s m i => by
      unfold wrapperObserve
      split
      · rfl
      · exact BlsFpNeg.X86_64.localAccesses_overlay s m i
    memory_effect := by
      intro r i form s m data live observed reads
      rcases form with known | rfl
      · by_cases same : i = setStatus
        · subst i
          exact ⟨.none, fun _ h => False.elim h, by rw [setStatus, step_setcc_reg .e .rax live]; rfl,
            by
              have overlay : ({s with mem := m} : Cpu).ms = none := live
              rw [setStatus, step_setcc_reg .e .rax live, step_setcc_reg .e .rax overlay]
              rfl⟩
        · exact (inner base).memory_effect known s m data live (by simpa [wrapperObserve, same] using observed) reads
      · refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩
        · rw [setStatus, step_setcc_reg .e .rax live]
          rfl
        · have overlay : ({s with mem := m} : Cpu).ms = none := live
          rw [setStatus, step_setcc_reg .e .rax live, step_setcc_reg .e .rax overlay]
          rfl
    platform := by
      intro r i form s live
      rcases form with known | rfl
      · exact (inner base).platform known s live
      · rw [setStatus, step_setcc_reg .e .rax live]
        rfl }

abbrev Image (adx : Bool) := Unit ⊕ BlsKeyValidatePoint.X86_64.LinkedImage adx

def family (adx : Bool) (base : Val) : Family (Image adx) :=
  sumFamily (wrapperFamily adx base) (BlsKeyValidatePoint.X86_64.family adx (pointBase base))

end Crypto.BlsKeyValidate.X86_64
