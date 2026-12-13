import Proofs.HMACSHA256.ARM64FinishSHA

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.Baseline (Authority Region)
open Crypto.Keccak256 (CallMemory)

def finishSHAProgram (fast : Bool) (base : Addr) : Arm64.Program :=
  if fast then Crypto.ARM64.SHA.program base else program base

def finishSHAImage (fast : Bool) (base : Addr) : Region :=
  if fast then ⟨base, 960⟩ else callerImage base

def finishSHAMemory (fast : Bool) (base : Addr) (s : Arm64.State) (extent : Nat) : CallMemory where
  input := callerInput s extent
  digest := callerOutput s
  frame := ⟨finishSHAStart fast s, finishSHALower fast⟩
  image := finishSHAImage fast base

structure FinishSHAResources (fast : Bool) (base : Addr) (s : Arm64.State) (extent : Nat)
    (authority : Authority) : Prop where
  loaded : (finishSHAProgram fast base).CodeLoaded s.mem
  messageAligned : (callerInput s extent).base.toNat % 8 = 0
  digestAligned : (callerOutput s).base.toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  stackAvailable : finishSHALower fast ≤ s.sp.toNat
  inputValid : (finishSHAMemory fast base s extent).input.Valid
  outputValid : (finishSHAMemory fast base s extent).digest.Valid
  stackValid : (finishSHAMemory fast base s extent).frame.Valid
  imageValid : (finishSHAImage fast base).Valid
  outputInput : (callerOutput s).Disjoint (callerInput s extent)
  outputStack : (callerOutput s).Disjoint (finishSHAMemory fast base s extent).frame
  outputImage : (callerOutput s).Disjoint (finishSHAImage fast base)
  stackInput : (finishSHAMemory fast base s extent).frame.Disjoint (callerInput s extent)
  stackImage : (finishSHAMemory fast base s extent).frame.Disjoint (finishSHAImage fast base)
  inputRead : ∀ p, (callerInput s extent).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  stackRead : ∀ p, (finishSHAMemory fast base s extent).frame.Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  imageRead : ∀ p, (finishSHAImage fast base).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  stackWrite : ∀ p, (finishSHAMemory fast base s extent).frame.Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (callerOutput s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  execute : ∀ p, (finishSHAImage fast base).Contains p → authority.executable p

theorem finish_sha_entry {fast : Bool} {base : Addr} {s : Arm64.State} {message : ByteList}
    {extent : Nat} {authority : Authority} (resources : FinishSHAResources fast base s extent authority)
    (layout : message.WellFormed) (accessible : message.size ≤ extent)
    (sizeBound : message.size < 2^64) (count : message.bytes.size < 2^61)
    (encoded : EncodedByteList s.mem (s.readReg64 .x0) message) (entry : s.pc = base)
    (running : s.status = .Running) : FinishSHAEntry fast base s message extent authority := by
  cases fast
  · exact establish_sha_entry layout accessible sizeBound count encoded
      ⟨resources.loaded, resources.messageAligned, resources.digestAligned, resources.stackAligned,
       resources.stackAvailable, resources.inputValid, resources.outputValid, resources.stackValid,
       resources.imageValid, resources.outputInput, resources.outputStack, resources.outputImage,
       resources.stackInput, resources.stackImage, fun p h => (resources.inputRead p h).2,
       fun p h => (resources.stackRead p h).2, fun p h => (resources.stackWrite p h).2,
       fun p h => (resources.outputWrite p h).2⟩ entry running
  · let memory := Crypto.ARM64.SHA.callMemory base s extent
    have valid : memory.Valid message authority := {
      layout := layout
      sizeFits := sizeBound
      extent := accessible
      inputValid := resources.inputValid
      digestValid := resources.outputValid
      frameValid := resources.stackValid
      imageValid := resources.imageValid
      inputAligned := resources.messageAligned
      digestAligned := resources.digestAligned
      digestInput := resources.outputInput
      digestFrame := resources.outputStack
      digestImage := resources.outputImage
      frameInput := resources.stackInput
      frameImage := resources.stackImage
      inputRead := fun p h => (resources.inputRead p h).1
      frameRead := fun p h => (resources.stackRead p h).1
      imageRead := fun p h => (resources.imageRead p h).1
      frameWrite := fun p h => (resources.stackWrite p h).1
      digestWrite := fun p h => (resources.outputWrite p h).1 }
    refine ⟨valid, encoded, count, resources.stackAligned, resources.stackAvailable,
      resources.loaded, entry, running, ?_, ?_, resources.execute⟩
    · intro p allowed _
      rcases allowed with header | payload | stack | image
      · exact (resources.inputRead p (valid.header_inside header)).2
      · exact (resources.inputRead p (valid.payload_inside payload)).2
      · exact (resources.stackRead p stack).2
      · exact (resources.imageRead p image).2
    · intro p allowed _
      exact allowed.elim (fun h => (resources.outputWrite p h).2) (fun h => (resources.stackWrite p h).2)

end Crypto.HMACSHA256.ARM64
