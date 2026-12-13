import Proofs.HMACSHA256.X86FinishSHA
import Proofs.HMACSHA256.X86FinishCallState

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference
open Crypto.Baseline (Authority Region)
open Crypto.Keccak256 (CallMemory)

set_option maxRecDepth 8192

def finishSHAImage (fast : Bool) (base : Val) : Region :=
  if fast then ⟨base, Crypto.X86_64.SHA.image.size⟩ else imageRegion base

def finishSHALoaded (fast : Bool) (base : Val) (s : Cpu) : Prop :=
  if fast then Crypto.X86_64.SHA.ImageLoaded base s else ImageLoaded base s.mem

def finishSHACodeBytes (fast : Bool) : Nat :=
  if fast then Crypto.X86_64.SHA.functionBytes else codeEnd

def finishSHAMemory (fast : Bool) (base : Val) (s : Cpu) (extent : Nat) : CallMemory where
  input := inputRegion s extent
  digest := outputRegion s
  frame := finishSHAFrame fast s
  image := finishSHAImage fast base

structure FinishSHAResources (fast : Bool) (base : Val) (s : Cpu) (extent : Nat)
    (authority : Authority) : Prop where
  loaded : finishSHALoaded fast base s
  imageAligned : base.toNat % 16 = 0
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  stackAvailable : finishSHAFrameBytes fast ≤ (s.regs.get .rsp).toNat
  slotValid : (Crypto.X86_64.SHA.returnSlot s).Valid
  slotOutput : (Crypto.X86_64.SHA.returnSlot s).Disjoint (outputRegion s)
  slotRead : ∀ p, (Crypto.X86_64.SHA.returnSlot s).Contains p → authority.readable p ∧ canonical p = true
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  outputAligned : (s.regs.get .rsi).toNat % 8 = 0
  inputValid : (inputRegion s extent).Valid
  outputValid : (outputRegion s).Valid
  stackValid : (finishSHAFrame fast s).Valid
  imageValid : (finishSHAImage fast base).Valid
  inputStack : (inputRegion s extent).Disjoint (finishSHAFrame fast s)
  imageStack : (finishSHAImage fast base).Disjoint (finishSHAFrame fast s)
  stackOutput : (finishSHAFrame fast s).Disjoint (outputRegion s)
  imageOutput : (finishSHAImage fast base).Disjoint (outputRegion s)
  inputOutput : (inputRegion s extent).Disjoint (outputRegion s)
  inputCanonical : ∀ p, (inputRegion s extent).Contains p → canonical p = true
  stackCanonical : ∀ p, (finishSHAFrame fast s).Contains p → canonical p = true
  imageCanonical : ∀ p, (finishSHAImage fast base).Contains p → canonical p = true
  outputCanonical : ∀ p, (outputRegion s).Contains p → canonical p = true
  inputRead : ∀ p, (inputRegion s extent).Contains p → authority.readable p
  stackRead : ∀ p, (finishSHAFrame fast s).Contains p → authority.readable p
  imageRead : ∀ p, (finishSHAImage fast base).Contains p → authority.readable p
  stackWrite : ∀ p, (finishSHAFrame fast s).Contains p → authority.writable p
  outputWrite : ∀ p, (outputRegion s).Contains p → authority.writable p
  execute : ∀ j < finishSHACodeBytes fast, authority.executable (base + BitVec.ofNat 64 j)

theorem finish_sha_entry {fast : Bool} {base : Val} {s : Cpu} {message : ByteList}
    {extent : Nat} {authority : Authority} (resources : FinishSHAResources fast base s extent authority)
    (layout : message.WellFormed) (accessible : message.size ≤ extent)
    (sizeBound : message.size < 2^64) (count : message.bytes.size < 2^61)
    (encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdi) message) (entry : s.rip = base)
    (live : s.ms = none) (canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    FinishSHAEntry fast base s message extent authority := by
  let memory := finishSHAMemory fast base s extent
  have valid : memory.Valid message authority := {
    layout := layout
    sizeFits := sizeBound
    extent := accessible
    inputValid := resources.inputValid
    digestValid := resources.outputValid
    frameValid := resources.stackValid
    imageValid := resources.imageValid
    inputAligned := resources.inputAligned
    digestAligned := resources.outputAligned
    digestInput := fun p h => resources.inputOutput p ⟨h.2, h.1⟩
    digestFrame := fun p h => resources.stackOutput p ⟨h.2, h.1⟩
    digestImage := fun p h => resources.imageOutput p ⟨h.2, h.1⟩
    frameInput := fun p h => resources.inputStack p ⟨h.2, h.1⟩
    frameImage := fun p h => resources.imageStack p ⟨h.2, h.1⟩
    inputRead := resources.inputRead
    frameRead := resources.stackRead
    imageRead := resources.imageRead
    frameWrite := resources.stackWrite
    digestWrite := resources.outputWrite }
  have canon (p : Val) (h : memory.scope.protected p) : canonical p = true := by
    rcases h with (input | image) | output | stack
    · exact resources.inputCanonical p input
    · exact resources.imageCanonical p image
    · exact resources.outputCanonical p output
    · exact resources.stackCanonical p stack
  cases fast
  · apply establish_sha_entry layout accessible sizeBound count encoded _ entry live canonicalReturn
    refine ⟨resources.loaded, resources.stackAligned, resources.inputAligned, resources.inputValid,
      resources.outputValid, resources.stackValid, resources.imageValid, resources.inputStack,
      resources.imageStack, resources.stackOutput, resources.imageOutput, resources.inputOutput,
      resources.imageCanonical, ?_, ?_, ?_, resources.execute⟩
    · intro p h
      rcases h with (input | image | slot) | output | stack
      · exact resources.inputCanonical p input
      · exact resources.imageCanonical p image
      · exact (resources.slotRead p slot).2
      · exact resources.outputCanonical p output
      · apply resources.stackCanonical p
        exact ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (Nat.add_le_add_left (by decide : 504 ≤ 512) _)⟩
    · intro p h
      rcases h with ⟨input, _⟩ | image | slot | stack
      · exact resources.inputRead p input
      · exact resources.imageRead p image
      · exact (resources.slotRead p slot).1
      · apply resources.stackRead p
        exact ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (Nat.add_le_add_left (by decide : 504 ≤ 512) _)⟩
    · intro p h
      rcases h with output | stack
      · exact resources.outputWrite p output
      · apply resources.stackWrite p
        exact ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (Nat.add_le_add_left (by decide : 504 ≤ 512) _)⟩
  · have countWord : (s.mem.readSize .q (s.regs.get .rdi + 16)).toNat = message.bytes.size := by
      change (s.mem.readSize .q (s.regs.get .rdi + 16#64)).toNat = _
      have word := (byteView_read64 _ _).trans encoded.count
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨valid, resources.imageAligned, resources.stackAligned, resources.stackAvailable, count,
      resources.loaded, by simp [Cpu.stopped, live], entry, canon, resources.execute, resources.slotValid,
      resources.slotOutput, resources.slotRead, canonicalReturn, (byteView_read64 _ _).trans encoded.size,
      (byteView_read64 _ _).trans encoded.offset, countWord, ?_⟩
    intro i
    have arrayBytes (a : ByteArray) (n : Nat) : a.get! n = a.data[n]! := by cases a; rfl
    rw [arrayBytes, getElem!_pos message.bytes.data i.val i.isLt]
    have value := encoded.bytes i
    rw [byteView_read, getElem!_pos message.bytes i.val i.isLt] at value
    exact value

end Crypto.HMACSHA256.X86_64
