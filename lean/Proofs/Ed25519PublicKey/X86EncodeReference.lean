import Proofs.Ed25519PublicKey.X86EncodeFinish
import Proofs.Ed25519PublicKey.X86EncodeExecution
import Proofs.Ed25519PublicKey.X86CopyReturn
import Proofs.Ed25519PublicKey.X86FreezeResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (EncodingCalls residue encode)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Invert (ProductChain exponent)
open Crypto.ChaCha20.X86_64 (execute)

def encodingPoint (s : Cpu) := pointAt s (s.regs.get .rsi)
def encPowerEntry (s : Cpu) := encodeCallEntry .power (encodeSaved s)
def encXEntry (base : Val) (s : Cpu) := encodeCallEntry .affineX (encodePowered base s)
def encYEntry (base : Val) (s : Cpu) := encodeCallEntry .affineY (encodeX base s)
def encFreezeXEntry (base : Val) (s : Cpu) := encodeCallEntry .freezeX (encodeY base s)
def encFreezeYEntry (base : Val) (s : Cpu) := encodeCallEntry .freezeY (encodeFrozenX base s)
def encodingInverse (base : Val) (s : Cpu) := fieldAt (encodePowered base s) ((encPowerEntry s).regs.get .rdx)
def encodingXProduct (base : Val) (s : Cpu) := fieldAt (encodeX base s) ((encXEntry base s).regs.get .rdi)
def encodingYProduct (base : Val) (s : Cpu) := fieldAt (encodeY base s) ((encYEntry base s).regs.get .rdi)

attribute [local irreducible] run execute powerReturned powerPrefix

set_option maxHeartbeats 3500000 in
structure EncodeReferencePlacement (base : Val) (s : Cpu) : Prop where
  power : PowerReturnMath (base + 1296#64) (encPowerEntry s)
  z : fieldAt (encPowerEntry s) ((encPowerEntry s).regs.get .rdi) = (encodingPoint s).z
  x : fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rsi) = (encodingPoint s).x
  y : fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rsi) = (encodingPoint s).y
  inverseX : fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rdx) = encodingInverse base s
  inverseY : fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rdx) = encodingInverse base s
  rawX : fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).regs.get .rsi) = encodingXProduct base s
  rawY : fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).regs.get .rsi) = encodingYProduct base s
  savedX : encodeXLimb (encodeFrozenY base s) = memoryWords (encodeFrozenX base s) ((encFreezeXEntry base s).regs.get .rdi)
  savedY : encodeYLimb (encodeFrozenY base s) = memoryWords (encodeFrozenY base s) ((encFreezeYEntry base s).regs.get .rdi)
  freezeX : FieldReturn (encFreezeXEntry base s)
  freezeY : FieldReturn (encFreezeYEntry base s)
  finish : EncodeFinishAccess (encodeFrozenY base s)
  target : (encodeFrozenY base s).regs.get .rbx = s.regs.get .rdi
  live : (encodeStored base s).ms = none
  returnCanonical : canonical ((encodeStored base s).mem.readSize .q
    ((encodeStored base s).regs.get .rsp + 104#64 + 48#64)) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
def nativeEncodingCalls {base authority s} (path : EncodePlacement base authority s)
    (input : EncodeReferencePlacement base s) : EncodingCalls (encodingPoint s) := by
  have powerPlace : PowerPlacement (base + 1296#64) authority (encPowerEntry s) := path.power.callee
  have power := powerReturned_reference powerPlace input.power
  have inverse : ProductChain (encodingPoint s).z 255 exponent (encodingInverse base s) := by
    rw [input.z] at power
    exact power
  have xPlace : FieldPlacement .mul (base + 1664#64) authority (encXEntry base s) := path.affineX.callee
  have yPlace : FieldPlacement .mul (base + 1664#64) authority (encYEntry base s) := path.affineY.callee
  have x := (fieldMul_result xPlace).reference
  have y := (fieldMul_result yPlace).reference
  change RepresentsProduct (fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rsi))
    (fieldAt (encXEntry base s) ((encXEntry base s).regs.get .rdx)) (encodingXProduct base s) at x
  change RepresentsProduct (fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rsi))
    (fieldAt (encYEntry base s) ((encYEntry base s).regs.get .rdx)) (encodingYProduct base s) at y
  rw [input.x, input.inverseX] at x
  rw [input.y, input.inverseY] at y
  have fX : FreezePlacement (base + 1520#64) authority (encFreezeXEntry base s) := path.freezeX.callee
  have fY : FreezePlacement (base + 1520#64) authority (encFreezeYEntry base s) := path.freezeY.callee
  have canonX := freezeResult (encFreezeXEntry base s) fX.running input.freezeX
  have canonY := freezeResult (encFreezeYEntry base s) fY.running input.freezeY
  rw [input.rawX] at canonX
  rw [input.rawY] at canonY
  refine ⟨encodingInverse base s, encodingXProduct base s, encodingYProduct base s,
    encodeXLimb (encodeFrozenY base s), encodeYLimb (encodeFrozenY base s), inverse, x, y, ?_, ?_⟩
  · rw [input.savedX]
    exact canonX
  · rw [input.savedY]
    exact canonY

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encodeReturned_reference {base authority s} (path : EncodePlacement base authority s)
    (input : EncodeReferencePlacement base s) :
    fieldAt (encodeReturned base s) (s.regs.get .rdi) = encode (encodingPoint s).point := by
  have final := encodeFinish_words (encodeFrozenY base s) input.finish
  rw [input.target] at final
  have shell : (encodeReturned base s).mem = (encodeStored base s).mem :=
    return_preserves_memory (encodeStored base s) 104#64 4 input.live input.returnCanonical
  have stored : memoryWords (encodeStored base s) (s.regs.get .rdi) = _ := final
  have same : fieldAt (encodeReturned base s) (s.regs.get .rdi) = fieldAt (encodeStored base s) (s.regs.get .rdi) := by
    unfold fieldAt memoryWords
    rw [shell]
  rw [same, fieldAt, stored]
  exact (nativeEncodingCalls path input).result

end Crypto.Ed25519.PublicKey.X86_64
