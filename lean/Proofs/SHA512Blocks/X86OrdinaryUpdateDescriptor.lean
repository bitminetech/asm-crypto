import Proofs.SHA512Blocks.X86OrdinaryUpdateData

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.X86_64 (byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants fragmentDataGrants_fromObservations)

structure OrdinaryUpdateDescriptor (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  admission : RepairedUpdateAccess (base + 176#64) rights (updateSaved (updateEntry s)) updateDescriptorCode
  text : Crypto.X86_64.FieldReplay.loaded update (base + 176#64) (updateDescriptor (updateEntry s))
  pc : (updateDescriptor (updateEntry s)).rip = base + 223#64
  live : (updateDescriptor (updateEntry s)).ms = none
  stack : (updateDescriptor (updateEntry s)).regs.get .rsp = s.regs.get .rsp - 328#64
  context : (updateDescriptor (updateEntry s)).regs.get .rbx = s.regs.get .rsp - 264#64
  source : (updateDescriptor (updateEntry s)).regs.get .rbp = s.regs.get .rdi + BitVec.ofNat 64 m.offset
  length : (updateDescriptor (updateEntry s)).regs.get .r12 = BitVec.ofNat 64 m.bytes.size

set_option maxRecDepth 8192 in
theorem ordinaryUpdateDescriptor {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (c : CallerEntry base s m extent auth) : OrdinaryUpdateDescriptor base (logicalAuthority base s m extent) s m := by
  let rights := logicalAuthority base s m extent
  let saved := updateSaved (updateEntry s)
  let memory := callMemory base s extent
  have stage := ordinaryUpdateSave c
  have description (j : Nat) (fit : j < 16) :
      canonical (saved.regs.get .rsi + 8#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (saved.regs.get .rsi + 8#64 + BitVec.ofNat 64 j) := by
    rw [stage.descriptor]
    have inside : memory.header.Contains (s.regs.get .rdi + 8#64 + BitVec.ofNat 64 j) :=
      caller_region_contains_offset memory.header c.memory.header_valid j fit
    exact ⟨c.canonical _ (.inl (.inl (.inl (c.memory.header_inside inside)))), .inl (.inl inside)⟩
  have count (j : Nat) (fit : j < 8) :
      canonical (saved.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (saved.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) ∧
        rights.writable (saved.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) := by
    rw [stage.context, callerFrameAddress s 264 (by decide), BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 768 = 768#64 from rfl, ← show BitVec.ofNat 64 64 = 64#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have inside : memory.frame.Contains (memory.frame.base + BitVec.ofNat 64 (768 + (64 + j))) :=
      caller_region_contains_offset _ c.memory.frameValid _ (by change 768 + (64 + j) < 1032; omega)
    exact ⟨c.canonical _ (.inr (.inr inside)), .inl (.inr (.inr (.inl inside))), .inr inside⟩
  have accesses : observedDataGrants rights updateDescriptorCode saved := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [updateDescriptorCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e present a access p byte
      have listed : a ∈ (blockObservation updateDescriptorCode saved).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨e, present, access⟩
      rw [updateDescriptor_dataEvents saved stage.live] at listed
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
      rcases byte with ⟨j, hj, addr⟩
      subst p
      rcases listed with rfl | rfl | rfl | rfl
      · exact description j (by change j < 8 at hj; omega)
      · have pos : saved.regs.get .rsi + 16#64 + BitVec.ofNat 64 j =
            saved.regs.get .rsi + 8#64 + BitVec.ofNat 64 (8 + j) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (saved.regs.get .rsi) 8#64 8#64]
          rfl
        change canonical (saved.regs.get .rsi + 16#64 + BitVec.ofNat 64 j) = true ∧ rights.readable _
        rw [pos]
        exact description (8 + j) (by change j < 8 at hj; omega)
      · exact ⟨(count j hj).1, (count j hj).2.1⟩
      · exact ⟨(count j hj).1, (count j hj).2.2⟩
  have d := updateDescriptor_effect saved stage.live
  have text := codeAuthority c update 176 (by decide +kernel)
  have pc : saved.rip = base + 176#64 + 14#64 := by rw [stage.pc, BitVec.add_assoc]; rfl
  have placed : RepairedUpdateAccess (base + 176#64) rights saved updateDescriptorCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 14 updateDescriptorCode = true by decide +kernel)
      pc stage.code text accesses d.live
  have known := ordinaryUpdateEncoding c
  have offset : updateOffsetWord saved = BitVec.ofNat 64 m.offset := by rw [updateOffsetWord, byteView_read64]; exact known.offset
  have len : updateLengthWord saved = BitVec.ofNat 64 m.bytes.size := by rw [updateLengthWord, byteView_read64]; exact known.count
  refine ⟨placed, fragment_keepsOtherText placed text stage.code, ?_, d.live, d.stack.trans stage.stack,
    d.state.trans stage.context, ?_, d.length.trans len⟩
  · rw [show (updateDescriptor (updateEntry s)).rip = _ from d.pc, stage.pc, BitVec.add_assoc]
    rfl
  · exact d.source.trans (congrArg₂ (· + ·) stage.descriptor offset)

end Crypto.SHA512Blocks.X86_64.Caller
