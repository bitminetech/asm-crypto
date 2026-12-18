import Proofs.BlsXmd.ARMHashResources

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.ARM64.SHA (callMemory)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice regionSlice_valid regionSlice_inside)

namespace Accelerated

def authority (scope : BorrowScope) (base : Address) : Authority where
  readable := scope.protected
  writable := scope.exclusive
  executable := (⟨base,960⟩ : Region).Contains

variable {sc : BorrowScope} {base : Address} {s : CPU} {a : ByteArray}

theorem stack_slice (s : CPU) (base : Address) (extent : Nat) :
    (callMemory base s extent).frame = regionSlice (callerStack s) 288 128 :=
  (stackRegion_slice s.sp 416 288 128 (by decide)).symm

theorem establish (r : HashReady sc true base s a) :
    let m := callMemory base s (packet a).size
    Crypto.ARM64.SHA.CallerEntry base s (packet a) (packet a).size (authority sc base) ∧
    (∀ p, m.scope.protected p → sc.protected p) ∧
    (∀ p, m.scope.exclusive p → sc.exclusive p) := by
  let m := callMemory base s (packet a).size
  have frame : m.frame = regionSlice (callerStack s) 288 128 := stack_slice _ _ _
  have sub (p : Address) (h : m.frame.Contains p) : (callerStack s).Contains p := by
    rw [frame] at h
    exact regionSlice_inside _ _ _ r.stack (by change _ ≤ 416;decide) p h
  have stores : ∀ p, m.scope.exclusive p → sc.exclusive p := by
    rintro p (dest | saved)
    · exact r.outHeld p dest
    · exact r.stackHeld p (sub p saved)
  have held : ∀ p, m.scope.protected p → sc.protected p := by
    rintro p ((src | text) | owned)
    · exact .inr (r.inHeld p src)
    · exact .inl (r.textHeld p text)
    · exact .inr (stores p owned)
  have memory : m.Valid (packet a) (authority sc base) := {
    layout := packet_valid a
    sizeFits := r.size
    extent := Nat.le_refl _
    inputValid := r.input
    digestValid := r.output
    frameValid := by rw [frame];exact regionSlice_valid _ _ _ r.stack (by change _ ≤ 416;decide)
    imageValid := r.code
    inputAligned := r.msgAligned
    digestAligned := r.outAligned
    digestInput := r.oi
    digestFrame := fun p h => r.os p ⟨h.1,sub p h.2⟩
    digestImage := r.oc
    frameInput := fun p h => r.si p ⟨sub p h.1,h.2⟩
    frameImage := fun p h => r.st p ⟨sub p h.1,h.2⟩
    inputRead := fun p h => held p (.inl (.inl h))
    frameRead := fun p h => held p (.inr (.inr h))
    imageRead := fun p h => held p (.inl (.inr h))
    frameWrite := fun p h => stores p (.inr h)
    digestWrite := fun p h => stores p (.inl h) }
  have room := r.available
  refine ⟨{
    memory := memory
    encoded := r.encoded
    length := r.length
    stackAligned := r.aligned
    stackAvailable := by omega
    loaded := r.loaded
    entry := r.pc
    running := r.live
    readValid := fun p _ granted => r.read p granted
    writeValid := fun p _ granted => r.write p granted
    execute := fun _ h => h },held,stores⟩

end Accelerated

#print axioms Accelerated.stack_slice
#print axioms Accelerated.establish

end Crypto.BlsXmd.ARM64
