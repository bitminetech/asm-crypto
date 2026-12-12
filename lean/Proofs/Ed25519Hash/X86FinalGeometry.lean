import Proofs.Ed25519Hash.X86Streaming
import Proofs.SHA512Final.X86Equal

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.SHA512Final.X86_64 (context stack saved returnSlot digest blockImage scope)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word)
open Crypto.SHA512CallerRebindImage.X86_64 (final)

def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 64⟩

abbrev finalBase (profile : LinkProfile) (base : Val) := shaBase profile base + 496#64

structure FinalMemory (profile : LinkProfile) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  outputValid : (outputRegion s).Valid
  outputFrame : (outputRegion s).Disjoint (openingFrame s)
  outputCode : (outputRegion s).Disjoint (shaRegion profile base)
  outputRead : ∀ p, (outputRegion s).Contains p → canonical p = true ∧ rights.readable p
  outputWrite : ∀ p, (outputRegion s).Contains p → canonical p = true ∧ rights.writable p
  target : canonical (finalBase profile base) = true
  finalText : loaded final (finalBase profile base) s
  finalExec : ∀ i < Crypto.Keccak256.byteLength final,
    rights.executable (finalBase profile base + BitVec.ofNat 64 i)

structure FinalGeometry (profile : LinkProfile) (base : Val) (s child : Cpu) : Prop where
  ctx : context child = regionSlice (openingFrame s) 776 200
  stack : stack child = regionSlice (openingFrame s) 8 760
  saved : saved child = regionSlice (openingFrame s) 720 48
  link : returnSlot child = regionSlice (openingFrame s) 768 8
  digest : digest child = outputRegion s
  image : blockImage (finalBase profile base) = regionSlice (shaRegion profile base) 496 2064

theorem finalReady {profile base rights s stage value words}
    (c : StreamingMemory profile base rights s words)
    (m : FinalMemory profile base rights s)
    (h : StreamStage profile base s .final stage value) :
    CallSiteReady profile base rights s stage .final := by
  have bytes : loaded (image profile).toList base stage :=
    loaded_kept c.wrapperValid (offset := 0) (BitVec.add_zero _).symm
      (by simp [wrapperRegion]) c.text (fun p hit => h.outside p (fun inside => c.stackWrapper p ⟨inside, hit⟩))
  exact ⟨h.pc, h.live, h.stack, bytes, c.code,
    Crypto.HMACSHA256.stackRegion_valid _ _ c.stackSpace, c.stackWrite, m.target⟩

theorem final_geometry {profile base rights s stage value}
    (h : StreamStage profile base s .final stage value)
    (ready : CallSiteReady profile base rights s stage .final)
    (called : Called profile base .final stage (HashCall.final.entry profile stage)) :
    FinalGeometry profile base s (HashCall.final.entry profile stage) := by
  have args := HashCall.final.child_effect stage ready.live ready.edge
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · apply congrArg (fun p => (⟨p, 200⟩ : Region))
    rw [args.2.1, h.stack]
    change s.regs.get .rsp - 328#64 = s.regs.get .rsp - 1104#64 + 776#64
    bv_omega
  · apply congrArg (fun p => (⟨p, 760⟩ : Region))
    rw [called.stack, h.stack]
    change s.regs.get .rsp - 328#64 - 8#64 - 760#64 = s.regs.get .rsp - 1104#64 + 8#64
    bv_omega
  · apply congrArg (fun p => (⟨p, 48⟩ : Region))
    rw [called.stack, h.stack]
    change s.regs.get .rsp - 328#64 - 8#64 - 48#64 = s.regs.get .rsp - 1104#64 + 720#64
    bv_omega
  · apply congrArg (fun p => (⟨p, 8⟩ : Region))
    rw [called.stack, h.stack]
    rw [BitVec.sub_sub]
    exact (callSlotAddress s).symm
  · apply congrArg (fun p => (⟨p, 64⟩ : Region))
    exact args.2.2.1.trans h.outputPtr

theorem finalTail (s : Cpu) : Crypto.SHA512Final.X86_64.TailLoaded s (readInput (byteView s.mem) (s.regs.get .rdi)) := by
  intro i
  change _ = ((Crypto.ChaCha20.readBytes (byteView s.mem) (s.regs.get .rdi + 72#64) _)[i.val]).toBitVec
  simp [Crypto.ChaCha20.readBytes, Vector.getElem_ofFn]

theorem finalChain (s : Cpu) : Crypto.SHA512Final.X86_64.ChainLoaded s (readInput (byteView s.mem) (s.regs.get .rdi)) := by
  intro i
  rw [read_chain_word, byteView_read64]

end Crypto.Ed25519.Hash.X86_64
